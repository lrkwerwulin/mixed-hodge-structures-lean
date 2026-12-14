import CodexAIGCOpenSubcomplexCohomology
import CodexAIGCRingSmallContinuousQuasiIso

/-! Actual continuous singular cochain finite generation from a finite open
cover. Local input concerns only nonempty finite intersections. The actual
union subcomplex is identified with the actual cover-small simplicial set,
then the sealed small-chain dual quasi-isomorphism compares to all cochains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical

namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {M J : Type} [TopologicalSpace M] [Finite J] [Nonempty J]

theorem finiteOpenCover_continuousCochain_homology_finite
    (U : J → Opens M) (hcover : ∀ x : M, ∃ j, x ∈ U j)
    (hlocal : ∀ t : Finset J, t.Nonempty → ∀ k : ℕ,
      Module.Finite R
        (((continuousCochainFunctor R).obj (op (TopCat.of (finiteOpenInf U t)))).homology k))
    (n : ℕ) :
    Module.Finite R (((continuousCochainFunctor R).obj (op (TopCat.of M))).homology n) := by
  classical
  letI := Fintype.ofFinite J
  let A : J → (TopCat.toSSet.obj (TopCat.of M)).Subcomplex :=
    fun j => openSingularSubcomplex (U j)
  have hinter : ∀ t : Finset J, t ⊆ Finset.univ → t.Nonempty → ∀ k : ℕ,
      Module.Finite R ((subcomplexDualCochain R (FiniteCover.finiteInf A t)).homology k) := by
    intro t _ ht k
    change Module.Finite R
      ((subcomplexDualCochain R
        (FiniteCover.finiteInf (fun j => openSingularSubcomplex (U j)) t)).homology k)
    rw [openSingularSubcomplex_finiteInf U t]
    letI := hlocal t ht k
    exact moduleFinite_openSingularSubcomplex_homology R (finiteOpenInf U t) k
  have hsup := FiniteCover.moduleFinite_finiteSup R Finset.univ A
    Finset.univ_nonempty hinter n
  have hsup_eq : FiniteCover.finiteSup A Finset.univ = ⨆ j, A j := by
    unfold FiniteCover.finiteSup
    simp only [Finset.mem_univ, iSup_true]
  letI : Module.Finite R ((subcomplexDualCochain R (⨆ j, A j)).homology n) := by
    rw [← hsup_eq]
    exact hsup
  letI : Module.Finite R
      ((dualChainCochainComplex
        ((⨆ j, openSingularSubcomplex (U j)).toSSet.chainComplex (ModuleCat.of R R))).homology n) := by
    change Module.Finite R ((subcomplexDualCochain R (⨆ j, A j)).homology n)
    infer_instance
  letI : Module.Finite R
      ((dualChainCochainComplex (coefficientSmallContinuousChain R U)).homology n) :=
    moduleFinite_simplicial_dual_homology_of_iso R (coverSmallSingularIso U).symm n
  let ρ := dualChainMap (coefficientSmallContinuousInclusion R U)
  letI : QuasiIso ρ :=
    RingContinuousSingular.coefficientSmallContinuousCochainRestriction_quasiIso R U hcover
  let E := asIso (HomologicalComplex.homologyMap ρ n)
  exact Module.Finite.equiv E.symm.toLinearEquiv

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.finiteOpenCover_continuousCochain_homology_finite
