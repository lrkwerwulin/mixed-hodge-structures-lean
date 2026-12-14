import CodexAIGCContinuousSingularCochainPresheaf
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Basic

/-! Actual continuous singular cochain homology on empty spaces and on
topological retracts.  Both statements concern the native cochain functor,
with the original commutative ring retained throughout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite

namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

def continuousCochainHomologyFunctor (n : ℕ) : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R :=
  continuousCochainFunctor R ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n

theorem empty_continuousChain_degree_isZero (M : Type) [TopologicalSpace M]
    [IsEmpty M] (n : ℕ) :
    IsZero (((continuousChainFunctor R).obj (TopCat.of M)).X n) := by
  let A : ModuleCat.{0} R := ∐ fun _ : M => ModuleCat.of R R
  have hA : IsZero A := by
    apply (IsZero.iff_id_eq_zero A).2
    apply Sigma.hom_ext
    intro i
    exact isEmptyElim i
  let e := AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
    (ModuleCat.{0} R) (ModuleCat.of R R) (TopCat.of M)
  let en : (((continuousChainFunctor R).obj (TopCat.of M)).X n) ≅ A :=
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n).mapIso e
  exact hA.of_iso en

theorem empty_continuousCochain_degree_isZero (M : Type) [TopologicalSpace M]
    [IsEmpty M] (n : ℕ) :
    IsZero (((continuousCochainFunctor R).obj (op (TopCat.of M))).X n) := by
  letI : Subsingleton (((continuousChainFunctor R).obj (TopCat.of M)).X n) :=
    ModuleCat.subsingleton_of_isZero (empty_continuousChain_degree_isZero R M n)
  change IsZero (ModuleCat.of R
    (Module.Dual R (((continuousChainFunctor R).obj (TopCat.of M)).X n)))
  letI : Subsingleton
      (Module.Dual R (((continuousChainFunctor R).obj (TopCat.of M)).X n)) :=
    ⟨fun f g => by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      simp only [hx, map_zero]⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem empty_continuousCochain_homology_isZero (M : Type) [TopologicalSpace M]
    [IsEmpty M] (n : ℕ) :
    IsZero (((continuousCochainFunctor R).obj (op (TopCat.of M))).homology n) :=
  (HomologicalComplex.ExactAt.of_isZero
    (empty_continuousCochain_degree_isZero R M n)).isZero_homology

theorem empty_continuousCochain_homology_finite (M : Type) [TopologicalSpace M]
    [IsEmpty M] (n : ℕ) :
    Module.Finite R (((continuousCochainFunctor R).obj (op (TopCat.of M))).homology n) := by
  letI := ModuleCat.subsingleton_of_isZero (empty_continuousCochain_homology_isZero R M n)
  infer_instance

theorem continuousCochainHomology_retract_surjective {K U : TopCat.{0}}
    (i : K ⟶ U) (r : U ⟶ K) (h : i ≫ r = 𝟙 K) (n : ℕ) :
    Function.Surjective ((continuousCochainHomologyFunctor R n).map i.op) := by
  let F := continuousCochainHomologyFunctor R n
  have hm : F.map r.op ≫ F.map i.op = 𝟙 (F.obj (op K)) := by
    rw [← F.map_comp]
    change F.map (i ≫ r).op = _
    rw [h, op_id, F.map_id]
  intro x
  refine ⟨(F.map r.op) x, ?_⟩
  exact ConcreteCategory.congr_hom hm x

theorem continuousCochainHomology_retract_finite {K U : TopCat.{0}}
    (i : K ⟶ U) (r : U ⟶ K) (h : i ≫ r = 𝟙 K) (n : ℕ)
    [Module.Finite R (((continuousCochainFunctor R).obj (op U)).homology n)] :
    Module.Finite R (((continuousCochainFunctor R).obj (op K)).homology n) := by
  change Module.Finite R ((continuousCochainHomologyFunctor R n).obj (op K))
  letI : Module.Finite R ((continuousCochainHomologyFunctor R n).obj (op U)) := by
    change Module.Finite R (((continuousCochainFunctor R).obj (op U)).homology n)
    infer_instance
  exact Module.Finite.of_surjective
    (((continuousCochainHomologyFunctor R n).map i.op).hom)
    (continuousCochainHomology_retract_surjective R i r h n)

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.empty_continuousChain_degree_isZero
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.empty_continuousCochain_degree_isZero
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.empty_continuousCochain_homology_isZero
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.empty_continuousCochain_homology_finite
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.continuousCochainHomology_retract_surjective
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.continuousCochainHomology_retract_finite
