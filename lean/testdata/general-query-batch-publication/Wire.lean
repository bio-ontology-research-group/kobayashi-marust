import KMOWLGeneralQueryBatchPublication

namespace GeneralQueryBatchWireTests
open KMOWLGeneralQueryBatchPublication
#guard (decodeRequest "{\"format\": \"km-typed-query-batch-request-v1\", \"source\": \"Ontology()\", \"queries\": []}").toOption.isSome
#guard (decodeCandidate "{\"format\": \"km-typed-query-batch-answer-v1\", \"source\": \"Ontology()\", \"queries\": [], \"answers\": []}").toOption.isSome
#guard (decodeRequest "{\"format\": \"km-typed-query-batch-request-v1\", \"source\": \"Ontology()\", \"queries\": [\"Ontology()\"]}").toOption.isSome
#guard (decodeCandidate "{\"format\": \"km-typed-query-batch-answer-v1\", \"source\": \"Ontology()\", \"queries\": [\"Ontology()\"], \"answers\": [false]}").toOption.isSome
#guard (decodeRequest "{\"format\": \"km-typed-query-batch-request-v1\", \"source\": \"Ontology()\", \"queries\": [],\"queries\":[]}").toOption.isNone
#guard (decodeCandidate "{\"format\": \"km-typed-query-batch-answer-v1\", \"source\": \"Ontology()\", \"queries\": [], \"answers\": [],\"\\u0061nswers\":[]}").toOption.isNone
#guard (decodeRequest "{\"format\": \"km-typed-query-batch-request-v1\", \"source\": \"Ontology()\", \"queries\": [], \"extra\": 0}").toOption.isNone
#guard (decodeCandidate "{\"format\": \"km-typed-query-batch-answer-v1\", \"source\": \"Ontology()\", \"queries\": [], \"answers\": [], \"extra\": 0}").toOption.isNone
#guard (decodeRequest "{\"format\": \"km-typed-query-batch-request-v1\", \"source\": \"Ontology()\"}").toOption.isNone
#guard (decodeCandidate "{\"format\": \"km-typed-query-batch-answer-v1\", \"source\": \"Ontology()\", \"queries\": []}").toOption.isNone
#guard (decodeRequest "{\"format\": \"km-typed-query-batch-request-v1\", \"source\": \"Ontology()\", \"queries\": \"text\"}").toOption.isNone
#guard (decodeRequest "{\"format\": \"km-typed-query-batch-request-v1\", \"source\": \"Ontology()\", \"queries\": [false]}").toOption.isNone
#guard (decodeCandidate "{\"format\": \"km-typed-query-batch-answer-v1\", \"source\": \"Ontology()\", \"queries\": [], \"answers\": [\"false\"]}").toOption.isNone
#guard (decodeRequest "{\"format\": \"wrong\", \"source\": \"Ontology()\", \"queries\": []}").toOption.isNone
#guard (decodeCandidate "{\"format\": \"wrong\", \"source\": \"Ontology()\", \"queries\": [], \"answers\": []}").toOption.isNone
#guard (decodeRequest "[]").toOption.isNone
#guard (decodeCandidate "{\"format\": \"km-typed-query-batch-answer-v1\", \"source\": \"Ontology()\", \"queries\": [], \"answers\": []} {}").toOption.isNone
end GeneralQueryBatchWireTests
