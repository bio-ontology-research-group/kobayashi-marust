use kobayashi_marust::{incremental,source_incremental,orchestrate::{Config,model_export}};
fn main() {
 let mode=std::env::args().nth(1).unwrap();
 std::env::set_var("KM_CLASSIFICATION_CHECK","1");
 std::env::set_var("KM_CLASSIFICATION_CHECKER","/does-not-exist");
 if mode=="normalized" {
  let input=b"{\"op\":\"init\",\"clauses\":[]}\n{\"op\":\"classify\"}\n";
  let mut output=Vec::new(); let result=incremental::run_jsonl_session(&input[..],&mut output);
  println!("result={result:?}\n{}",String::from_utf8_lossy(&output));
 } else if mode=="legacy" {
  let input=b"{\"op\":\"init\",\"functional_syntax\":\"Ontology()\"}\n{\"op\":\"classify\"}\n";
  let mut output=Vec::new(); let result=source_incremental::run_jsonl_session(&input[..],&mut output);
  println!("result={result:?}\n{}",String::from_utf8_lossy(&output));
 } else {
  std::env::set_var("KM_EXPORT_MODEL_ROUTE","el");
  let root=std::path::Path::new(".work/strict-surface-audit");
  let source=root.join("inconsistent.ofn"); let out=root.join("model.jsonl");
  std::fs::write(&source,"Ontology(SubClassOf(owl:Thing owl:Nothing))").unwrap();
  let result=model_export::export(&Config::from_env(),&source,&out);
  println!("result={result:?}\n{}",std::fs::read_to_string(out).unwrap_or_default());
 }
}
