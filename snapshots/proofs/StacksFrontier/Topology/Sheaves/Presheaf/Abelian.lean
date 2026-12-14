/-
SPDX-License-Identifier: Apache-2.0
AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/Topology/Sheaves/Presheaf/Abelian.lean
The upstream indexing attributes are omitted in the Lean 4.31 port.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Sheaves.Presheaf


/-!
# Stacks 006K — Presheaves of abelian groups

Stacks 006K defines (1) a presheaf of abelian groups on a topological space `X`, also called an
abelian presheaf, as a presheaf of sets `F` in which every `F(U)` is endowed with the structure
of an abelian group and every restriction map `ρ^U_V` is a homomorphism of abelian groups; (2) a
morphism of abelian presheaves, a morphism of presheaves of sets inducing a group homomorphism
`F(U) → G(U)` for every open `U`; and (3) the category $\mathit{PAb}(X)$.

All three clauses are Mathlib's `TopCat.Presheaf AddCommGrpCat X`, presheaves valued in the
category of abelian groups (`Ab` is notation for `AddCommGrpCat`). Taking values in
`AddCommGrpCat` builds the group structure on each `F(U)` and the homomorphism condition on each
restriction map into the functor, so clause (1) is that functor; natural transformations between
such functors have group homomorphisms as components, which is clause (2); and clause (3) is
`TopCat.instCategoryPresheaf` at this target category.
-/
