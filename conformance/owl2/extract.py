#!/usr/bin/env python3
"""Unpack the W3C OWL 2 test cases (all.rdf, the 2009-11-18 archive of the OWL WG
test repository at https://www.w3.org/2009/11/owl-test/all.rdf) into one directory
per test: premise / conclusion / nonconclusion ontologies (functional syntax
.ofn or RDF/XML .rdf, as given), imported ontologies, and test.json.

  extract.py all.rdf OUTDIR
"""
import json, sys, xml.etree.ElementTree as ET
from pathlib import Path

RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#'
T = 'http://www.w3.org/2007/OWL/testOntology#'
src, out = Path(sys.argv[1]), Path(sys.argv[2])
root = ET.parse(src).getroot()
cases = []
for tc in root.findall(f'{{{T}}}TestCase'):
    about = tc.get(f'{{{RDF}}}about')
    meta = {'iri': about, 'types': [], 'status': None, 'semantics': [], 'species': [],
            'profile': [], 'files': {}, 'imports': []}
    pending_import = {}
    for el in tc:
        tag = el.tag.split('}')[1]
        res = el.get(f'{{{RDF}}}resource')
        val = res.split('#')[-1] if res else (el.text or '')
        if tag == 'type': meta['types'].append(val)
        elif tag in ('identifier', 'description', 'creator'): meta.setdefault(tag, val)
        elif tag == 'status': meta['status'] = val
        elif tag == 'semantics': meta['semantics'].append(val)
        elif tag == 'species': meta['species'].append(val)
        elif tag == 'profile': meta['profile'].append(val)
        elif tag == 'normativeSyntax': meta.setdefault('normativeSyntax', []).append(val)
        elif tag.endswith('Ontology') and tag not in ('importedOntology',):
            syn = 'ofn' if tag.startswith('fs') else 'rdf' if tag.startswith('rdfXml') else 'owx'
            role = tag[len('fs'):] if tag.startswith('fs') else tag[len('rdfXml'):] if tag.startswith('rdfXml') else tag[len('owlXml'):]
            role = role.replace('Ontology', '').lower()       # premise / conclusion / nonconclusion / input
            meta['files'].setdefault(role, {})[syn] = el.text or ''
        elif tag == 'importedOntology':
            meta['imports'].append({'ref': res or el.get(f'{{{RDF}}}nodeID')})
    cases.append((tc, meta))

# imported ontologies are separate nodes: rdf:Description with test:importedOntologyIRI + an ontology literal
imports = {}
for el in root:
    iri = el.find(f'{{{T}}}importedOntologyIRI')
    if iri is None:
        continue
    key = el.get(f'{{{RDF}}}about') or el.get(f'{{{RDF}}}nodeID')
    body = {}
    for c in el:
        tag = c.tag.split('}')[1]
        if tag.endswith('Ontology') and tag != 'importedOntologyIRI':
            body['ofn' if tag.startswith('fs') else 'rdf'] = c.text or ''
    imports[key] = {'iri': (iri.text or iri.get(f'{{{RDF}}}resource')), **body}

out.mkdir(parents=True, exist_ok=True)
index = []
for tc, meta in cases:
    ident = meta.get('identifier') or meta['iri'].rsplit('/', 1)[-1]
    safe = ''.join(c if c.isalnum() or c in '-_.' else '_' for c in ident)
    d = out / safe
    d.mkdir(exist_ok=True)
    for role, syns in meta['files'].items():
        for syn, text in syns.items():
            (d / f'{role}.{syn}').write_text(text)
    imps = []
    for i, ref in enumerate(meta['imports']):
        imp = imports.get(ref['ref'])
        if imp is None:
            imps.append({'missing': ref['ref']}); continue
        for syn in ('ofn', 'rdf'):
            if syn in imp:
                (d / f'import{i}.{syn}').write_text(imp[syn])
        imps.append({'iri': imp['iri'], 'file': f'import{i}'})
    meta['imports'] = imps
    meta['files'] = {r: sorted(s) for r, s in meta['files'].items()}
    meta['dir'] = safe
    (d / 'test.json').write_text(json.dumps(meta, indent=1, ensure_ascii=False) + '\n')
    index.append(meta)
(out / 'index.json').write_text(json.dumps(index, indent=1, ensure_ascii=False) + '\n')
# The same as a table for the Rust test (engine/tests/owl2_conformance.rs):
# dir, status, species, semantics, test types, premise syntaxes, imports ('+'-joined).
with open(out / 'index.tsv', 'w') as fh:
    for m in index:
        fh.write('\t'.join([m['dir'], m['status'] or 'none', '+'.join(m['species']), '+'.join(m['semantics']),
                            '+'.join(m['types']), '+'.join(m['files'].get('premise', [])),
                            str(len(m['imports']))]) + '\n')
print(len(index), 'tests')
