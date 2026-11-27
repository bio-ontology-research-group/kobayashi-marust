from pathlib import Path
import json
r=Path.cwd(); out=r/'lean/testdata/cfg-source'
c=lambda i:'<urn:cfg:class:'+i*'x'+'>'
p=lambda i:'<urn:cfg:role:'+i*'x'+'>'
def encode(t,k,rules,a,b):
 low=lambda A,color:t+2+4*A+color
 high=lambda A,color:low(A,color)+2
 rows=[f'Declaration(Class({c(i)}))' for i in range(4)]
 rows += [f'Declaration(ObjectProperty({p(i)}))' for i in range(t+2+4*k)]
 rows += [f'ReflexiveObjectProperty({p(t)})']
 def chain(body,head):
  lhs=p(body[0]) if len(body)==1 else 'ObjectPropertyChain('+' '.join(map(p,body))+')'
  return f'SubObjectPropertyOf({lhs} {p(head)})'
 rows += [chain([high(A,color)],low(A,color)) for A in range(k) for color in (0,1)]
 for A,body in rules:
  for color in (0,1):rows.append(chain([i if typ=='t' else low(i,1-color) for typ,i in body]+[t],high(A,color)))
 rows += [f'SubClassOf(owl:Thing {c(0)})',f'SubClassOf({c(0)} ObjectSomeValuesFrom({p(t+1)} {c(1)}))',f'SubClassOf({c(1)} ObjectAllValuesFrom({p(low(a,0))} {c(2)}))',f'SubClassOf({c(1)} ObjectAllValuesFrom({p(low(b,0))} {c(3)}))',f'SubClassOf(ObjectIntersectionOf({c(2)} {c(3)}) owl:Nothing)']
 rows += [f'SubClassOf({c(0)} ObjectSomeValuesFrom({p(i)} {c(0)}))' for i in range(t)]
 return 'Ontology(\n'+'\n'.join(rows)+'\n)\n'
cases=[('overlap',2,2,[(0,[('t',0)]),(1,[('t',0)])],0,1),('disjoint',2,2,[(0,[('t',0)]),(1,[('t',1)])],0,1),('epsilon-unit',1,3,[(0,[('n',1)]),(1,[('n',2)]),(2,[])],0,2),('nonlinear-recursion',2,1,[(0,[('t',0),('n',0),('n',0),('t',1)]),(0,[])],0,0),('empty-terminal-alphabet',0,2,[(0,[]),(1,[])],0,1),('mutual-recursion-empty',2,2,[(0,[('n',1),('n',0)]),(1,[('n',0),('n',1)])],0,1)]
lean=['import ContextCalculus.SROIQ.CFGReductionTests','set_option maxRecDepth 1000000','set_option maxHeartbeats 0','open ContextCalculus ContextCalculus.SROIQ.CFG','namespace CFGSourceTextControls']
manifest=[]
for name,t,k,rules,a,b in cases:
 text=encode(t,k,rules,a,b);(out/(name+'.ofn')).write_text(text)
 rid=name.replace('-','_')
 lr='['+','.join('⟨'+str(A)+',['+','.join(('.terminal ' if typ=='t' else '.nonterminal ')+str(i) for typ,i in body)+']⟩' for A,body in rules)+']'
 lean += [f'def {rid}_rules : List (Rule {t} {k}) := {lr}',f'def {rid}_text : String := {json.dumps(text)}',f'example : OWL.parse {rid}_text = .ok (Source.declaredOntology (reduction {rid}_rules {a} {b})) := by rfl',f'#guard match OWL.parse {rid}_text with | .ok O => Tests.normalizedRegular O | .error _ => false']
 manifest.append(dict(name=name,terminals=t,nonterminals=k,rules=rules,starts=[a,b]))
lean += ['end CFGSourceTextControls'];(out/'TextControls.lean').write_text('\n\n'.join(lean)+'\n');(out/'cases.json').write_text(json.dumps(manifest,indent=2)+'\n')
