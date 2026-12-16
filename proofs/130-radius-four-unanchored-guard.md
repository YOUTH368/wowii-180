<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §130. Only initially unanchored holes can enter the guarded exchange

At a root of eccentricity at most four, let W₀ be the original hard holes with no fourth-layer neighbor in the independent set I. Normalization never removes an original even-distance pin. In particular, any hole anchored by an original fourth-layer member of I remains anchored whenever it is still a hard hole. Since the exchanges used in normalization never select currently anchored holes, their entire selected set lies in W₀.

Thus §129 can run with W₀ in place of W in its local budget: test only unsupported directed edges with both ends in W₀, and take companion sets only from W₀. The replacement assumption for unmarked holes still applies to all original hard holes. The pinned conclusion and other scope assumptions are unchanged.

There is a further restriction if I is maximum. For any independent H contained in W₀, let P be its set of hard third-layer parents. Removing P and inserting H gives an independent set of size |I| + |H| − |P|. Maximal cardinality forces |H| ≤ |P|. Consequently a nonexpanding exchange in this setting must have exactly as many parents as selected holes. This does not prove that all such ties can be repaired.

Lean: [RadiusFourUnanchoredGuard.lean](../lean/RadiusFourUnanchoredGuard.lean), theorems `conjecture180_witnesses_of_unanchored_local_deficiency` and `radius4_unanchored_parent_hall_of_maximum`.
