<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §131. A smallest tight support inside a fixed obstructing exchange

Take a maximum independent set I and let H be an initially unanchored, independent set of hard fourth-layer holes. By §130, every subset K of H has at least |K| hard parents. Call K tight if equality holds.

Within this fixed H, tight subsets are closed under union and intersection. The parent set of a union is the union of the parent sets; the parent set of an intersection is contained in their intersection. If two subsets are tight, the cardinality identity for union and intersection and the parent lower bound for both force equality for both.

If H is tight and contains a designated hole y, choose a tight subset containing y of least cardinality. Intersecting it with any other tight subset containing y cannot reduce its size. Therefore it lies in every such tight subset and is unique. If H touches a marked x through y but its parent set avoids x, the smaller support still touches x and avoids all its parents. Any obstruction to the guard of §130 at maximum I can therefore be studied on such a smallest support inside its own exchange.

Uniqueness is only within the given H; two exchanges need not have an independent union. This reduction does not itself repair a tight obstruction or prove diameter four.

Lean: [RadiusFourTightSupport.lean](../lean/RadiusFourTightSupport.lean), `exchangeParents_exists_smallest_tight` and `radius4_tight_edge_support_of_maximum`.
