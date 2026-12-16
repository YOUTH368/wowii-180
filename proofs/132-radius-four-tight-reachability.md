<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §132. Tight support via matching dependencies

Let H be a fixed tight exchange with Hall's condition on all its subsets. Match each hole to a distinct hard parent. The matching covers the whole parent set of H, since H is tight. Give H a directed relation: draw an arc from a to b if a is adjacent to the parent matched to b.

For a subset T of H, its matched parents are always contained in its actual parents. Equality holds exactly when every parent of T is owned by some vertex of T; equivalently, T is closed under the outgoing arcs. Equality of the two parent sets is equivalent to tightness. The vertices reachable from the designated y are closed under outgoing arcs and lie in every closed subset containing y. They are therefore precisely the unique smallest tight support from §131, for any choice of the perfect matching.

This gives a way to locate the support within a known obstruction by matching and graph search rather than enumerating subsets. It does not find an obstructing exchange in the first place, and it does not yet repair one.

Lean: [RadiusFourTightReachability.lean](../lean/RadiusFourTightReachability.lean). The principal lemmas prove the existence of the matching, characterize tightness by closure, and identify the smallest support with reachability.
