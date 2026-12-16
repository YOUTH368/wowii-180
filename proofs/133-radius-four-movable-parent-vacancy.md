<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# §133. Moving the unmatched hole while keeping one parent unused

Fix a tight exchange H and a perfect hard-parent matching f. Prescribe a hole y whose matching parent f(y) is to remain unused, and a hole z to be left unmatched. The remaining holes H minus z admit a parent matching avoiding f(y) if and only if every tight subset of H containing y contains z.

Indeed, deleting one parent can spoil Hall's condition only on a tight set that used that parent. By the closure criterion of §132, every tight subset touching f(y) already contains its owner y. Conversely, any tight subset containing y touches f(y), so if it excludes z it cannot be matched after deletion of that parent. By §132 the possible unmatched holes are precisely those reachable from y via matching dependencies.

In the smallest tight support for y, fix a parent matched to y once and for all. Then any prescribed hole in the support can be left unmatched while this same parent stays unused. This supplies flexibility for attaching a selected fourth-layer hole through a different route. It does not yet supply such a route or complete the radius-four case.

Lean: [RadiusFourTightVacancy.lean](../lean/RadiusFourTightVacancy.lean), `parent_matching_with_vacancy_iff` and `smallest_tight_support_movable_vacancy`.
