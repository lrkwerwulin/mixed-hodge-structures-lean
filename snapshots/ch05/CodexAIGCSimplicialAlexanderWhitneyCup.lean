import CodexAIGCSimplicialCochainLinearLift
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! Canonical front/back Alexander--Whitney evaluation on actual native
simplicial cochains. The common vertex is p. No cohomology multiplication
or Leibniz identity is assumed by this definition. -/
noncomputable section
open CategoryTheory Opposite
open scoped BigOperators Simplicial
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R] (S : SSet.{0})

def alexanderWhitneyFront (p q : ℕ) :
    SimplexCategory.mk p ⟶ SimplexCategory.mk (p+q) :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨i.val, by omega⟩
      monotone' := fun _ _ h => h }

def alexanderWhitneyBack (p q : ℕ) :
    SimplexCategory.mk q ⟶ SimplexCategory.mk (p+q) :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨p+i.val, by omega⟩
      monotone' := fun _ _ h => Nat.add_le_add_left h p }

def alexanderWhitneyCup (p q : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q)) :
    Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X (p+q)) :=
  assignmentCochain S (p+q) fun σ =>
    α (simplexGenerator S p (S.map (alexanderWhitneyFront p q).op σ)) *
      β (simplexGenerator S q (S.map (alexanderWhitneyBack p q).op σ))

lemma alexanderWhitneyCup_generator (p q : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q))
    (σ : S.obj (op (SimplexCategory.mk (p+q)))) :
    alexanderWhitneyCup S p q α β (simplexGenerator S (p+q) σ) =
      α (simplexGenerator S p (S.map (alexanderWhitneyFront p q).op σ)) *
        β (simplexGenerator S q (S.map (alexanderWhitneyBack p q).op σ)) :=
  assignmentCochain_generator S (p+q) _ σ

lemma alexanderWhitneyCup_add_left (p q : ℕ)
    (α α' : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q)) :
    alexanderWhitneyCup S p q (α+α') β =
      alexanderWhitneyCup S p q α β + alexanderWhitneyCup S p q α' β := by
  apply simplicialCochain_ext S (p+q)
  intro σ
  simp only [alexanderWhitneyCup_generator, LinearMap.add_apply, add_mul]

lemma alexanderWhitneyCup_add_right (p q : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β β' : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q)) :
    alexanderWhitneyCup S p q α (β+β') =
      alexanderWhitneyCup S p q α β + alexanderWhitneyCup S p q α β' := by
  apply simplicialCochain_ext S (p+q)
  intro σ
  simp only [alexanderWhitneyCup_generator, LinearMap.add_apply, mul_add]

lemma alexanderWhitneyCup_coboundary_generator (p q : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q))
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    (((S.chainComplex (ModuleCat.of R R)).d (p+q+1) (p+q)).hom.dualMap
      (alexanderWhitneyCup S p q α β)) (simplexGenerator S (p+q+1) σ) =
    ∑ i : Fin (p+q+2), (-1 : ℤ)^i.val •
      (α (simplexGenerator S p (S.map (alexanderWhitneyFront p q).op (S.δ i σ))) *
        β (simplexGenerator S q (S.map (alexanderWhitneyBack p q).op (S.δ i σ)))) :=
  assignmentCochain_coboundary S (p+q) _ σ
end CodexAIGC.MixedHodge.NativeSingularCochains
