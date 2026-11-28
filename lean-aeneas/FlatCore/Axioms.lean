import FlatCore.Row
import FlatCore.SparseLink
import FlatCore.Link
import FlatCore.SparseTotal
import FlatCore.SparseType

/-! `#print axioms` for every theorem of `FlatCore` (expected: at most
`propext`, `Classical.choice`, `Quot.sound`). -/

#print axioms FlatCore.buf_put_spec
#print axioms FlatCore.push_succ_loop_spec
#print axioms FlatCore.push_succ_spec
#print axioms FlatCore.search_loop_spec
#print axioms FlatCore.search_spec
#print axioms FlatCore.next_gen_spec
#print axioms FlatCore.reach_row_spec
#print axioms FlatCore.common_reach_spec

-- sparse-Horn rounds (sparsecore.rs), joined to ELSparseHorn
#print axioms FlatCore.close_spec
#print axioms FlatCore.reach_to_spec
#print axioms FlatCore.seed_spec
#print axioms FlatCore.emit_spec
#print axioms FlatCore.has_target_spec
#print axioms FlatCore.reach_all_spec
#print axioms FlatCore.round_horn_loop_spec
#print axioms FlatCore.round_spec
#print axioms FlatCore.saturate_spec
#print axioms FlatCore.sparse_rows_exact
#print axioms FlatCore.sparse_consistent
#print axioms FlatCore.row_iff_reached
#print axioms FlatCore.saturate_total_spec

-- union rounds (sh_saturate on the reversed graph), joined to ELSparseHornUnion
#print axioms FlatCore.union_rows_exact

-- ABox typing (sh_type), joined to ELSparseHornABox
#print axioms FlatCore.all_marked_spec
#print axioms FlatCore.type_heads_spec
#print axioms FlatCore.type_clash_spec
#print axioms FlatCore.type_spec
#print axioms FlatCore.type_tyClosed
#print axioms FlatCore.sparse_abox_exact
