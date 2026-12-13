<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §73. Moving paid neighbors to the other color class

Take a fixed root $r$ of eccentricity at most four in a finite nontrivial connected simple graph and an independent set $I$. Suppose $I$ contains no third-layer vertices and every fourth-layer vertex has a neighbor in layer three. Let $Q$ be layer three. If $r$ is outside $I$, choose a second-layer vertex $a$ outside $I$ such that every neighbor of $a$ in $I$ has no neighbor in $Q$. Then the pinned inequality holds.

Let $R$ contain one representative per connected component of $Q$. Use at most $|R|$ predecessors in layer two to attach the components, and retain the root and layer one. The paid connected-domination cost is at most $1+|I\cap L_1|+|R|$.

Let $P$ consist of those vertices of $I$ adjacent to $r$ or $a$. The two color classes of the witness are $P\cup R$ and $(I\setminus P)\cup\{r,a\}$. A neighbor of $r$ is in layer one and has no edges to $R$; for other vertices of $P$ the required separation follows from the hypothesis on $a$. The second class is independent by the definition of $P$ and the fact that $a$ is at distance two from $r$. This witness retains all of $I$ and has order $|I|+|R|+2$.

As a corollary, suppose the whole first layer lies in $I$ and layer two is nonempty. Every layer-two vertex is then outside $I$ by its predecessor in layer one, and the only possible neighbors in $I$ of a layer-two vertex are in layer one. The same construction applies to any layer-two vertex. The existence of a layer-two vertex in the corollary also ensures that $r$ has a neighbor and is outside $I$.

Lean: [RadiusFourFreeCover.lean](../lean/RadiusFourFreeCover.lean), theorems `conjecture180_witnesses_of_dist_le_four_of_low_switch` and `conjecture180_witnesses_of_dist_le_four_of_paid_first_layer`. Strict Lean 4.33.1 checks report only `propext`, `Classical.choice`, and `Quot.sound`. These are new sufficient conditions, not the full diameter-four theorem.
