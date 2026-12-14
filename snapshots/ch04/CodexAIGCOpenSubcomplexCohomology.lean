import CodexAIGCOpenSingularSubcomplex
import CodexAIGCFiniteSimplicialCohomologyCover
import CodexAIGCContinuousSingularCochainPresheaf

/-! Actual cochain homology comparison for an open-subspace singular
subcomplex, and the actual finite-intersection and cover-small identifications
needed by the raw finite-cover theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical

namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable (R : Type) [CommRing R]

theorem moduleFinite_simplicial_dual_homology_of_iso {K L : SSet.{0}} (e : K ≅ L) (n : ℕ)
    [Module.Finite R ((dualChainCochainComplex (K.chainComplex (ModuleCat.of R R))).homology n)] :
    Module.Finite R ((dualChainCochainComplex (L.chainComplex (ModuleCat.of R R))).homology n) := by
  let E := ((SSet.chainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).mapIso e
  letI : IsIso (dualChainMap E.hom) := by
    change IsIso ((dualChainFunctor R).map E.hom.op)
    infer_instance
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n
  letI : Module.Finite R
      (H.obj (dualChainCochainComplex (K.chainComplex (ModuleCat.of R R)))) := by
    change Module.Finite R
      ((dualChainCochainComplex (K.chainComplex (ModuleCat.of R R))).homology n)
    infer_instance
  change Module.Finite R
    (H.obj (dualChainCochainComplex (L.chainComplex (ModuleCat.of R R))))
  exact Module.Finite.equiv
    (H.mapIso (asIso (dualChainMap E.hom))).symm.toLinearEquiv

end CodexAIGC.MixedHodge.NativeSingularCochains

namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M : Type} [TopologicalSpace M]

theorem coverSmallSingularSubcomplex_eq_iSup {J : Type} (U : J → Opens M) :
    coverSmallSingularSubcomplex U = ⨆ j, openSingularSubcomplex (U j) := by
  ext a σ
  change IsCoverSmall U a σ ↔ σ ∈ (⨆ j, openSingularSubcomplex (U j)).obj a
  rw [Subfunctor.iSup_obj]
  simp only [Set.mem_iUnion, mem_openSingularSubcomplex_iff]
  rfl

def coverSmallSingularIso {J : Type} (U : J → Opens M) :
    smallContinuousSingularSet U ≅ (⨆ j, openSingularSubcomplex (U j)).toSSet :=
  coverSmallSingularSubcomplexIso _ ≪≫
    SSet.Subcomplex.eqToIso (coverSmallSingularSubcomplex_eq_iSup U)

theorem coverSmallSingularIso_hom_inclusion {J : Type} (U : J → Opens M) :
    (coverSmallSingularIso U).hom ≫ (⨆ j, openSingularSubcomplex (U j)).ι =
      smallContinuousSingularInclusion U := rfl

theorem openSingularSubcomplex_top :
    openSingularSubcomplex (⊤ : Opens M) = ⊤ := by
  ext a σ
  change (σ ∈ (openSingularSubcomplex (⊤ : Opens M)).obj a) ↔ True
  rw [mem_openSingularSubcomplex_iff]
  exact ⟨fun _ => True.intro, fun _ _ => Opens.mem_top _⟩

def finiteOpenInf {J : Type} (U : J → Opens M) (s : Finset J) : Opens M := ⨅ j ∈ s, U j

theorem finiteOpenInf_empty {J : Type} (U : J → Opens M) :
    finiteOpenInf U ∅ = ⊤ := by
  change (⨅ j ∈ (∅ : Finset J), U j) = ⊤
  exact le_antisymm le_top
    (le_iInf₂ fun j hj => (Finset.notMem_empty j hj).elim)

theorem finiteOpenInf_insert {J : Type} (U : J → Opens M) (s : Finset J) (j : J) :
    finiteOpenInf U (insert j s) = U j ⊓ finiteOpenInf U s :=
  Finset.iInf_insert j s U

theorem openSingularSubcomplex_finiteInf {J : Type} (U : J → Opens M) (s : Finset J) :
    NativeSingularCochains.FiniteCover.finiteInf (fun j => openSingularSubcomplex (U j)) s =
      openSingularSubcomplex (finiteOpenInf U s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he : NativeSingularCochains.FiniteCover.finiteInf
          (fun j => openSingularSubcomplex (U j)) ∅ = ⊤ := by
        change (⨅ j ∈ (∅ : Finset J), openSingularSubcomplex (U j)) = ⊤
        exact le_antisymm le_top
          (le_iInf₂ fun j hj => (Finset.notMem_empty j hj).elim)
      rw [he, finiteOpenInf_empty, openSingularSubcomplex_top]
  | @insert j s hj ih =>
      rw [NativeSingularCochains.FiniteCover.finiteInf_insert, finiteOpenInf_insert,
        ih, openSingularSubcomplex_inf]

theorem moduleFinite_openSingularSubcomplex_homology (R : Type) [CommRing R]
    (U : Opens M) (n : ℕ)
    [Module.Finite R (((continuousCochainFunctor R).obj (op (TopCat.of U))).homology n)] :
    Module.Finite R ((subcomplexDualCochain R (openSingularSubcomplex U)).homology n) := by
  letI : Module.Finite R
      ((dualChainCochainComplex
        ((TopCat.toSSet.obj (TopCat.of U)).chainComplex (ModuleCat.of R R))).homology n) := by
    change Module.Finite R (((continuousCochainFunctor R).obj (op (TopCat.of U))).homology n)
    infer_instance
  exact moduleFinite_simplicial_dual_homology_of_iso R (openSingularSubcomplexIso U) n

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleFinite_simplicial_dual_homology_of_iso
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.coverSmallSingularSubcomplex_eq_iSup
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.coverSmallSingularIso_hom_inclusion
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.openSingularSubcomplex_finiteInf
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.moduleFinite_openSingularSubcomplex_homology
