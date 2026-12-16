<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §135. External counterexample to the unrestricted statement

Jasper Luo constructed the counterexample and posted it on December 14, 2026: [Formal Conjectures issue #10504](https://github.com/google-deepmind/formal-conjectures/issues/10504) and [release v1.1.0](https://github.com/JasperLuo-creator/wowii-180-counterexample/releases/tag/v1.1.0). Credit for the construction and original certification belongs to Luo. The issue is a review request, not a statement of acceptance by the maintainers.

On the connected 81-vertex, 115-edge graph, the exact WOWII #180 inequality fails:
$$ L_s+b\le44+68=112<113\le1+\alpha+M. $$
The certificate uses the same maximum even-distance count (including the root), independence number, spanning-tree leaf number, and induced bipartite number as the original formal statement.

## Independent replay, December 16, 2026

- External certificate: commit [4289f38761b2014180c594642775b376e8c67788](https://github.com/JasperLuo-creator/wowii-180-counterexample/tree/4289f38761b2014180c594642775b376e8c67788/formal-conjectures).
- Dependencies: Formal Conjectures 1cb942dd555764d5e0f3e6c52f8fe9410107b3c8, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. We rebuilt the four upstream graph modules needed by the certificate from the pinned sources, then independently checked the seven Lean files using `-DwarningAsError=true`.
- The final theorem [WOWII180.refutes_original_statement](https://github.com/JasperLuo-creator/wowii-180-counterexample/blob/4289f38761b2014180c594642775b376e8c67788/formal-conjectures/local180/TreeBridge180.lean) reported only `propext`, `Classical.choice`, and `Quot.sound`. It uses neither the placeholder theorem nor `sorryAx`. The [author's reproduction instructions](https://github.com/JasperLuo-creator/wowii-180-counterexample/blob/4289f38761b2014180c594642775b376e8c67788/formal-conjectures/README.md) give the pinned setup.

An independent all-source breadth-first search on the [published edge list](https://github.com/JasperLuo-creator/wowii-180-counterexample/blob/4289f38761b2014180c594642775b376e8c67788/data/g81.edges) confirms diameter 8, radius 5 and $M=62$. Vertex 0 is the unique maximizing root and has eccentricity 6.

This does not invalidate the [Lean-verified diameter-at-most-three theorem](58-diameter-at-most-three.md) or decide the diameter-four case. The smallest diameter of a counterexample is therefore between 4 and 8 inclusive; neither the minimum diameter nor the minimum order is claimed. The external manuscript also presents an infinite family, which is not part of this Lean replay.
