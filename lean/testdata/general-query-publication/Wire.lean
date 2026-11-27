import KMOWLGeneralQueryPublication

/-! Exact flat JSON shape, decoded-key uniqueness and field-type controls. -/
namespace GeneralQueryWireTests
open KMOWLGeneralQueryPublication
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":true}").toOption.isSome
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":false}").toOption.isSome
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":true,\"answer\":true}").toOption.isNone
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":true,\"\\u0061nswer\":true}").toOption.isNone
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":true,\"extra\":0}").toOption.isNone
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"answer\":true}").toOption.isNone
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":\"true\"}").toOption.isNone
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":0,\"query\":\"Ontology()\",\"answer\":true}").toOption.isNone
#guard (decode "{\"format\":\"other\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":true}").toOption.isNone
#guard (decode "{}").toOption.isNone
#guard (decode "[]").toOption.isNone
#guard (decode "{\"format\":\"km-typed-query-answer-v1\",\"source\":\"Ontology()\",\"query\":\"Ontology()\",\"answer\":true} {}").toOption.isNone
end GeneralQueryWireTests
