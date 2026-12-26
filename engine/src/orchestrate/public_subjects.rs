//! Query selection for exact source compilation; never alters the ontology.
use std::collections::{BTreeMap,BTreeSet};
fn iri(s:&str)->&str { s.strip_prefix('<').and_then(|s|s.strip_suffix('>')).unwrap_or(s) }
pub(crate) fn select(named:&[String],map:&BTreeMap<String,String>,private:&BTreeSet<String>)
    -> Result<Vec<String>,String> {
    let private:BTreeSet<_>=private.iter().map(|s|iri(s)).collect();
    let mut found=BTreeSet::new();let mut result=BTreeSet::new();
    for name in named {
        let full=map.get(name).map(|s|iri(s)).unwrap_or(name);
        if private.contains(full) { found.insert(full); } else { result.insert(name.clone()); }
    }
    if found!=private {return Err("private source classes missing from named frontend signature".into());}
    Ok(result.into_iter().collect())
}
/// Frontend names whose full IRI is in `wanted` (the retained session's
/// reclassified subjects). Absent IRIs select nothing; never alters the input.
pub(crate) fn select_iris(named:&[String],map:&BTreeMap<String,String>,wanted:&BTreeSet<String>)
    -> Vec<String> {
    let wanted:BTreeSet<_>=wanted.iter().map(|s|iri(s)).collect();
    let mut result=BTreeSet::new();
    for name in named {
        let full=map.get(name).map(|s|iri(s)).unwrap_or(name);
        if wanted.contains(full) { result.insert(name.clone()); }
    }
    result.into_iter().collect()
}
/// Compose source-private exclusion with an optional retained-session request.
/// Both filters use full IRIs; the returned values remain frontend names.
pub(crate) fn select_restricted(named:&[String],map:&BTreeMap<String,String>,
    private:&BTreeSet<String>,wanted:Option<&BTreeSet<String>>)->Result<Vec<String>,String> {
    let public=select(named,map,private)?;
    Ok(match wanted {
        Some(wanted)=>select_iris(&public,map,wanted),
        None=>public,
    })
}
/// Append any names in `extra` not already present in `names`, preserving order.
/// Used to keep every asserted class (internal inert-role ABox probes included)
/// in a restricted bridge subject list, because an unsatisfiable asserted class
/// is what makes the answer inconsistent, also when the public subjects
/// are narrowed (for example by `km incremental-source` or `KM_PUBLIC_SUBJECT_IRIS_FILE`).
pub(crate) fn append_unique(names: &mut Vec<String>, extra: &[String]) {
    let mut seen: BTreeSet<String> = names.iter().cloned().collect();
    for name in extra {
        if seen.insert(name.clone()) {
            names.push(name.clone());
        }
    }
}

/// `eligible` is the frontend's named signature, which also contains roles
/// and individuals. Intersect it with the converter's actual class subjects.
/// Do not require every registry symbol to be a class concept.
pub(crate) fn resolve(concepts:&[String],queries:&[usize],eligible:&[String])->Option<Vec<usize>> {
    let eligible:BTreeSet<_>=eligible.iter().map(String::as_str).collect();
    let candidates:Vec<_>=if queries.is_empty() {(0..concepts.len()).collect()} else {queries.to_vec()};
    let mut selected=BTreeSet::new();
    for id in candidates {
        let name=concepts.get(id)?;
        if eligible.contains(name.as_str()) {selected.insert(id);}
    }
    Some(selected.into_iter().collect())
}

#[cfg(test)] mod tests {
    use super::*;
    #[test] fn exact_iris_preserve_colliding_public_names() {
        let _test_env = crate::test_env::read();
        let named=vec!["private".into(),"public".into(),"__ground_like_user_class".into()];
        let map=BTreeMap::from([("private".into(),"<urn:generated#same>".into()),
            ("public".into(),"urn:user#same".into())]);
        let private=BTreeSet::from(["urn:generated#same".into()]);
        assert_eq!(select(&named,&map,&private).unwrap(),vec!["__ground_like_user_class","public"]);
        assert!(select(&named,&map,&BTreeSet::from(["urn:missing".into()])).is_err());
    }
    #[test] fn iri_selection_ignores_absent_subjects() {
        let _test_env = crate::test_env::read();
        let named=vec!["a".into(),"b".into(),"c".into()];
        let map=BTreeMap::from([("a".into(),"<urn:x#A>".into()),("b".into(),"urn:x#B".into())]);
        let wanted=BTreeSet::from(["urn:x#A".into(),"<urn:x#B>".into(),"urn:x#Missing".into()]);
        assert_eq!(select_iris(&named,&map,&wanted),vec!["a","b"]);
    }
    #[test] fn retained_request_composes_with_empty_and_nonempty_private_classes() {
        let _test_env = crate::test_env::read();
        // These sets are the decoded empty/nonempty private-class files and
        // requested full-IRI file used by the ground-source wrapper.
        let named=vec![":A".into(),"raw_b".into(),"private".into(),"other".into()];
        let map=BTreeMap::from([ (":A".into(),"<urn:public#A>".into()),
            ("raw_b".into(),"urn:public#B".into()),
            ("private".into(),"<urn:generated#A>".into()) ]);
        let wanted=BTreeSet::from(["urn:public#A".into(),"<urn:public#B>".into(),
            "urn:generated#A".into(),"urn:absent".into()]);
        assert_eq!(select_restricted(&named,&map,&BTreeSet::new(),Some(&wanted)).unwrap(),
            vec![":A","private","raw_b"]);
        let private=BTreeSet::from(["urn:generated#A".into()]);
        assert_eq!(select_restricted(&named,&map,&private,Some(&wanted)).unwrap(),
            vec![":A","raw_b"]);
        // Requested IRIs must not be compared directly with frontend names.
        assert_eq!(select_restricted(&named,&map,&private,
            Some(&BTreeSet::from(["raw_b".into()]))).unwrap(),Vec::<String>::new());
        assert_eq!(select_restricted(&named,&map,&private,None).unwrap(),vec![":A","other","raw_b"]);
    }
    #[test] fn retained_request_preserves_missing_private_rejection() {
        let _test_env = crate::test_env::read();
        let named=vec!["A".into()];
        let map=BTreeMap::from([("A".into(),"urn:public#A".into())]);
        let private=BTreeSet::from(["urn:missing".into()]);
        // Even an empty requested set must not hide invalid private metadata.
        assert!(select_restricted(&named,&map,&private,Some(&BTreeSet::new())).is_err());
    }
    #[test] fn query_selection_is_exact_and_keeps_input_unchanged() {
        let _test_env = crate::test_env::read();
        let concepts=vec!["A".into(),"helper".into(),"B".into()];let queries=vec![0,1,2];
        assert_eq!(resolve(&concepts,&queries,&["B".into(),"A".into(),"B".into()]),Some(vec![0,2]));
        assert_eq!(resolve(&concepts,&queries,&[]),Some(vec![]));
        assert_eq!(resolve(&concepts,&queries,&["role_only".into(),"B".into()]),Some(vec![2]));
        assert_eq!(resolve(&concepts,&[99],&["B".into()]),None);
        assert_eq!(resolve(&concepts,&[0],&["B".into()]),Some(vec![]));
        assert_eq!(concepts,vec!["A","helper","B"]);assert_eq!(queries,vec![0,1,2]);
    }
    #[test] fn append_unique_preserves_order_and_keeps_inert_probes() {
        let _test_env = crate::test_env::read();
        let mut names = vec!["A".to_string(), "__km_abox_probe_0".to_string()];
        append_unique(
            &mut names,
            &[
                "__km_abox_probe_0".to_string(),
                "__km_abox_probe_1".to_string(),
                "__km_abox_probe_1".to_string(),
            ],
        );
        assert_eq!(names, vec!["A", "__km_abox_probe_0", "__km_abox_probe_1"]);
    }
}
