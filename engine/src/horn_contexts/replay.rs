//! `km finite-check`: the independent check of `orchestrate::finite_check` on
//! its own, for measurements and for structures written by hand.
//!
//! * `km finite-check SOURCE.ofn DUMP..`: each `DUMP` is a structure written by a
//!   run with `KM_HC_DUMP` (`export::dump`). Prints what the check finds and how long it takes.
//! * `km finite-check --cases FILE`: each line of `FILE` is
//!   `{"id":..,"ont":"functional syntax","structures":[{"id":..,"n":..,"labels":[[x,"iri"]..],
//!   "edges":[["iri",x,y]..],"individuals":[["iri",x]..],"assertions":true}]}` (the format of
//!   review r4, whose instrument this is). Prints for each structure the verdict of the check and
//!   of the plain check (`finite_check::check_explicit`).

use crate::orchestrate::{finite_check, model_check};

pub fn finite_check_command(args: &[String]) -> Result<(), String> {
    let text = |e: &dyn std::fmt::Display| e.to_string();
    match args {
        [flag, file] if flag == "--cases" => cases(&std::fs::read_to_string(file).map_err(|e| text(&e))?),
        [source, dumps @ ..] if !dumps.is_empty() => {
            let source = std::fs::read_to_string(source).map_err(|e| text(&e))?;
            let dumps = dumps.to_vec();
            crate::bigstack::run("finite-check", 1 << 30, move || {
                let source = model_check::parse_source(&source)?;
                let prepared = finite_check::prepare(&source)?;
                for dump in dumps {
                    let file = std::io::BufReader::new(std::fs::File::open(&dump).map_err(|e| text(&e))?);
                    let (assertions, structure): (bool, finite_check::Structure) =
                        serde_json::from_reader(file).map_err(|e| text(&e))?;
                    let (n, edges, start) = (structure.n, structure.edges.len(), std::time::Instant::now());
                    let found = finite_check::check(&prepared, structure, assertions)?;
                    let mut hash = 0xcbf2_9ce4_8422_2325u64;
                    for x in &found.failed {
                        hash = (hash ^ u64::from(*x)).wrapping_mul(0x0100_0000_01b3);
                    }
                    println!(
                        "{dump}: {n} elements, {edges} edges, {:.1} s, {} elements fail (hash {hash:016x}){} [{}]",
                        start.elapsed().as_secs_f64(),
                        found.failed.len(),
                        found.first.map_or(String::new(), |a| format!("; first: {a}")),
                        found.work
                    );
                }
                Ok(())
            })
            .map_err(|e| text(&e))?
        }
        _ => Err("usage: km finite-check SOURCE.ofn DUMP.. | km finite-check --cases FILE".into()),
    }
}

fn cases(text: &str) -> Result<(), String> {
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let v: serde_json::Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        let id = v["id"].as_str().unwrap_or("?").to_string();
        let source = match model_check::parse_source(v["ont"].as_str().unwrap_or("")) {
            Ok(s) => s,
            Err(e) => {
                println!("{id}\t*\tPARSE-DECLINE\t{e}");
                continue;
            }
        };
        let prepared = match finite_check::prepare(&source) {
            Ok(p) => p,
            Err(e) => {
                println!("{id}\t*\tPREPARE-DECLINE\t{e}");
                continue;
            }
        };
        for sv in v["structures"].as_array().map(|a| a.as_slice()).unwrap_or(&[]) {
            let sid = sv["id"].as_str().unwrap_or("?");
            let mut s = finite_check::Structure { n: sv["n"].as_u64().unwrap_or(0) as u32, ..Default::default() };
            for l in sv["labels"].as_array().map(|a| a.as_slice()).unwrap_or(&[]) {
                let (x, name) = (l[0].as_u64().unwrap_or(0) as u32, l[1].as_str().unwrap_or("").to_string());
                let i = s.classes.iter().position(|k| *k == name).unwrap_or_else(|| {
                    s.classes.push(name);
                    s.members.push(Vec::new());
                    s.classes.len() - 1
                });
                s.members[i].push(x);
            }
            for e in sv["edges"].as_array().map(|a| a.as_slice()).unwrap_or(&[]) {
                let name = e[0].as_str().unwrap_or("").to_string();
                let i = s.roles.iter().position(|k| *k == name).unwrap_or_else(|| {
                    s.roles.push(name);
                    s.roles.len() - 1
                });
                s.edges.push((i as u32, e[1].as_u64().unwrap_or(0) as u32, e[2].as_u64().unwrap_or(0) as u32));
            }
            for e in sv["individuals"].as_array().map(|a| a.as_slice()).unwrap_or(&[]) {
                s.individuals.push((e[0].as_str().unwrap_or("").to_string(), e[1].as_u64().unwrap_or(0) as u32));
            }
            let assertions = sv["assertions"].as_bool().unwrap_or(true);
            let fast = match finite_check::check(&prepared, s.clone(), assertions) {
                Ok(f) if f.failed.is_empty() => "MODEL".to_string(),
                Ok(f) => format!("NOT {:?} {}", f.failed, f.first.unwrap_or_default()),
                Err(e) => format!("DECLINE {e}"),
            };
            let plain = match finite_check::check_explicit(&source, &s, assertions) {
                Ok(true) => "MODEL".to_string(),
                Ok(false) => "NOT".to_string(),
                Err(e) => format!("DECLINE {e}"),
            };
            println!("{id}\t{sid}\tfast={fast}\tplain={plain}");
        }
    }
    Ok(())
}
