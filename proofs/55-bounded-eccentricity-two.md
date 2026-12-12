# Bounded eccentricity two / 离心率至多二

The result applies to every finite connected simple graph of order at least two, every independent set (I), and any root (r) with eccentricity at most two. If (A_r) denotes the vertices at even distance from (r), then
```text
L_s(G) + b(G) ≥ 1 + |I| + |A_r|.
```
Taking a maximum independent set and a root of maximum even-side size gives WOWII #180 for all graphs of diameter at most two. More generally, it suffices that one even-side-maximizing root have eccentricity at most two.

## Proof
Write (O_r) for the odd-distance vertices and (S=I∩A_r). Given a bipartite witness (B) containing (S), it is enough to find a connected dominating set with at most (|B|-1-|S|) vertices in (A_r∪I). Adjoin all other (free) vertices to the dominating set, keeping it connected. The resulting set has size at most (|O_r|-|I∩O_r|+|B|-1-|S|). Attach every remaining vertex as a leaf of a spanning tree of the enlarged set to get the inequality.

The closed neighborhood of (r) is connected dominating and has at most (1+|I∩O_r|) paid vertices. It suffices if a bipartite witness containing (I) has at least (|I|+2) vertices.

Otherwise (V∖I) is a clique: two nonadjacent vertices outside (I) would form a second independent color class. Use (I) plus any one vertex outside it as the witness. If the root has no neighbor in (I), its nonempty open neighborhood lies in the clique and is connected dominating, at zero cost. If the root has a neighbor in (I), the root is outside (I) and (V∖I) is connected dominating (every vertex in (I) has a neighbor outside it). This costs only the root, since all other clique vertices are adjacent to it, and the root's neighbor in (I∩O_r) pays for that unit.

## Verification
[BoundedRadius.lean](../lean/BoundedRadius.lean) produces both the spanning tree and the induced bipartite set, without `sorry`. The scope is diameter at most two, not diameter three or the general conjecture. See [Lean reproduction instructions](../lean/README.md).

Proof text: [CC BY 4.0](../LICENSE-CC-BY-4.0.md). Lean source: [MIT](../LICENSE-MIT).
