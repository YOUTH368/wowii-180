<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §76. Forests with both external and internal anchors

Fix a radius-four instance. Match the pivots of the active part of the fourth layer injectively to their third-layer parents. Supply a depth-decreasing successor forest on the parent labels: every matched positive-depth pivot is adjacent to its own label and its label's successor. A matched depth-zero pivot may have either an external anchor as before, or an edge to a positive-depth pivot in the same active set.

Use the forest parity choice to retain one color and omit the other. A positive-depth pivot always sees a retained parent since its pair of labels has opposite colors. A root pivot whose own label is omitted attaches through an added external anchor, or, at zero cost, through its positive-depth neighbor. The omitted-root cardinality still suffices to pay for the external anchors; internal attachments require no added vertices.

The main theorem also permits an optional set of reserved parents disjoint from the active labels. These parents attach the remaining pivots and can directly cover hard holes. All pivots and reserved parents must satisfy the stated coverage and witness budgets. When no parent demand remains live, the proof either uses a small parent cover or spends the strict saving in the repair budget.

[Lean source](../lean/RadiusFourMixedRoots.lean): `parent_mixed_root_forest_repair` and `conjecture180_witnesses_of_dist_le_four_of_mixed_root_forest`, checked with Lean 4.33.1 and warnings as errors, using only the standard three axioms. This proves the implication from **supplied forest data**. It does not claim such a forest always exists.
