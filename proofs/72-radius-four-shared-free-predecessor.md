<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §72. A shared predecessor for two free third-layer components

Use the hypotheses on coverage from [§71](71-radius-four-free-cover.md): the root has eccentricity at most four, every layer-four vertex has a neighbor in the free third layer $Q$, and every vertex of the independent set $I$ in layer three has a neighbor in $Q$.

An additional sufficient condition is that some layer-two vertex is adjacent to vertices $x$ and $y$ in **distinct** connected components of the graph induced by $Q$. There is no requirement that this common predecessor itself be outside $I$.

Choose the independent set of component representatives $R$ to contain both $x$ and $y$. Each other representative can be assigned its own layer-two predecessor; $x$ and $y$ are assigned the same predecessor. There are therefore at most $|R|-1$ vertices needed in layer two to attach the whole of $Q$. All layer-three vertices of $I$ can be omitted from the dominating set because $Q$ dominates them. For a root outside $I$, use the bipartite witness with sides $I$ and $R$ together with the root. The saved predecessor supplies the one unit needed to obtain the pinned estimate. A root in $I$ falls under §63.

Lean theorem: `conjecture180_witnesses_of_dist_le_four_of_free_cover_or_shared` in [RadiusFourFreeCover.lean](../lean/RadiusFourFreeCover.lean). The §71 theorem remains available with its original signature. Strict Lean 4.33.1 compilation reports only `propext`, `Classical.choice`, and `Quot.sound`. This result neither settles the remaining no-hard-hole cases nor the full conjecture.
