import CodexAIGCRingContinuousEventuallySmall
import CodexAIGCChainCokernelHomotopyDescent
import CodexAIGCSmallSmoothSingularRelativeSubdivision
import CodexAIGCChainAndLinearIterates
import CodexAIGCChainLocalNilpotence
import CodexAIGCChainLocalNilpotenceContraction
import CodexAIGCRelativeAcyclicQuasiIso
import CodexAIGCProjectiveChainDualQuasiIso

/-! Actual cover-small continuous singular chains and cochains over the
original commutative ring. Subdivision and its homotopy descend to the
actual cokernel; geometric eventual smallness proves local nilpotence.
The final dual comparison uses actual free simplicial projectivity.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]
  {J : Type} (U : J → Opens M)

instance coefficientSmallContinuousInclusion_term_mono (n : ℕ) :
    Mono ((coefficientSmallContinuousInclusion R U).f n) :=
  mono_of_mono_fac (coefficientSmallDegreeRetraction_leftInverse R U n)

instance coefficientSmallContinuousInclusion_mono :
    Mono (coefficientSmallContinuousInclusion R U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  infer_instance

def smallContinuousSingularRelativeComplex : ChainComplex (ModuleCat.{0} R) ℕ :=
  cokernel (coefficientSmallContinuousInclusion R U)

def smallContinuousSingularRelativeProjection :
    continuousSingularChainComplex R (M := M) ⟶
      smallContinuousSingularRelativeComplex R U :=
  cokernel.π (coefficientSmallContinuousInclusion R U)

theorem smallContinuousSingularRelativeProjection_comp :
    coefficientSmallContinuousInclusion R U ≫
      smallContinuousSingularRelativeProjection R U = 0 :=
  cokernel.condition _

def smallContinuousSingularShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.cokernelSequence (coefficientSmallContinuousInclusion R U)

theorem smallContinuousSingularShortComplex_shortExact :
    (smallContinuousSingularShortComplex R U).ShortExact := by
  change (ShortComplex.cokernelSequence (coefficientSmallContinuousInclusion R U)).ShortExact
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (by change Mono (coefficientSmallContinuousInclusion R U); infer_instance)
    (by change Epi (cokernel.π (coefficientSmallContinuousInclusion R U)); infer_instance)

theorem smallContinuousSingularSubdivision_projection_zero :
    coefficientSmallContinuousInclusion R U ≫ continuousSingularSubdivision R ≫
      smallContinuousSingularRelativeProjection R U = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (coefficientSmallContinuousInclusion R U).f n ≫
    continuousSingularSubdivisionComponent R n ≫
      (smallContinuousSingularRelativeProjection R U).f n = 0
  apply SmoothSingular.module_range_preservation_annihilates
    ((coefficientSmallContinuousInclusion R U).f n)
    ((coefficientSmallContinuousInclusion R U).f n)
    (continuousSingularSubdivisionComponent R n)
    ((smallContinuousSingularRelativeProjection R U).f n)
  · exact congrArg (fun f => f.f n) (smallContinuousSingularRelativeProjection_comp R U)
  · exact continuousSingularSubdivision_preserves_smallRange R (U := U) n

theorem smallContinuousSingularHomotopy_projection_zero (p q : ℕ) :
    (coefficientSmallContinuousInclusion R U).f p ≫
      (continuousSingularSubdivisionHomotopy R).hom p q ≫
        (smallContinuousSingularRelativeProjection R U).f q = 0 := by
  by_cases hq : q = p+1
  · subst q
    simp only [continuousSingularSubdivisionHomotopy, Pi.single_eq_same]
    apply SmoothSingular.module_range_preservation_annihilates
      ((coefficientSmallContinuousInclusion R U).f p)
      ((coefficientSmallContinuousInclusion R U).f (p+1))
      (continuousSingularSubdivisionHomotopyComponent R p)
      ((smallContinuousSingularRelativeProjection R U).f (p+1))
    · exact congrArg (fun f => f.f (p+1)) (smallContinuousSingularRelativeProjection_comp R U)
    · exact continuousSingularSubdivisionHomotopy_preserves_smallRange R (U := U) p
  · have hh : (continuousSingularSubdivisionHomotopy R (M := M)).hom p q = 0 :=
      (continuousSingularSubdivisionHomotopy R).zero p q (by simpa using Ne.symm hq)
    rw [hh]
    simp only [zero_comp, comp_zero]

def smallContinuousSingularRelativeSubdivision :
    smallContinuousSingularRelativeComplex R U ⟶
      smallContinuousSingularRelativeComplex R U :=
  ChainCokernelDescent.endDesc (coefficientSmallContinuousInclusion R U)
    (continuousSingularSubdivision R) (smallContinuousSingularSubdivision_projection_zero R U)

theorem smallContinuousSingularRelativeSubdivision_fac :
    smallContinuousSingularRelativeProjection R U ≫
      smallContinuousSingularRelativeSubdivision R U =
        continuousSingularSubdivision R ≫ smallContinuousSingularRelativeProjection R U :=
  ChainCokernelDescent.endDesc_fac _ _ _

theorem smallContinuousSingularRelative_identity_desc :
    ChainCokernelDescent.endDesc (coefficientSmallContinuousInclusion R U)
      (𝟙 _) (by simpa only [Category.id_comp, Category.comp_id] using
        cokernel.condition (coefficientSmallContinuousInclusion R U)) =
      𝟙 (smallContinuousSingularRelativeComplex R U) := by
  change ChainCokernelDescent.endDesc (coefficientSmallContinuousInclusion R U) (𝟙 _) _ =
    𝟙 (cokernel (coefficientSmallContinuousInclusion R U))
  apply (cancel_epi (cokernel.π (coefficientSmallContinuousInclusion R U))).mp
  rw [ChainCokernelDescent.endDesc_fac]
  simp only [Category.id_comp, Category.comp_id]

def smallContinuousSingularRelativeSubdivisionHomotopy :
    Homotopy (𝟙 (smallContinuousSingularRelativeComplex R U))
      (smallContinuousSingularRelativeSubdivision R U) := by
  have h := ChainCokernelDescent.quotientHomotopy
    (coefficientSmallContinuousInclusion R U)
    (f := 𝟙 _) (g := continuousSingularSubdivision R)
    (by simpa only [Category.id_comp, Category.comp_id] using
      cokernel.condition (coefficientSmallContinuousInclusion R U))
    (smallContinuousSingularSubdivision_projection_zero R U)
    (continuousSingularSubdivisionHomotopy R)
    (smallContinuousSingularHomotopy_projection_zero R U)
  simpa only [smallContinuousSingularRelative_identity_desc,
    smallContinuousSingularRelativeSubdivision] using h

theorem smallContinuousSingularRelativeSubdivision_locally_nilpotent
    (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (smallContinuousSingularRelativeComplex R U).X n) :
    ∃ k : ℕ, ((ChainLocalNilpotence.iterate
      (smallContinuousSingularRelativeSubdivision R U) k).f n) x = 0 := by
  let π := smallContinuousSingularRelativeProjection R U
  let S := continuousSingularSubdivision R (M := M)
  let T := smallContinuousSingularRelativeSubdivision R U
  letI : Epi π := by
    dsimp only [π, smallContinuousSingularRelativeProjection]
    infer_instance
  letI : Epi (π.f n) := inferInstance
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (π.f n)).mp inferInstance x
  obtain ⟨k, z, hz⟩ := continuousSingularSubdivision_eventually_smallRange R U hcover n y
  refine ⟨k, ?_⟩
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (ChainLocalNilpotence.iterate_naturality S T π
      (smallContinuousSingularRelativeSubdivision_fac R U) k)) y
  change ((ChainLocalNilpotence.iterate T k).f n) ((π.f n) y) =
    (π.f n) (((ChainLocalNilpotence.iterate S k).f n) y) at hnat
  have hs : ((ChainLocalNilpotence.iterate S k).f n) y =
      iteratedContinuousSingularSubdivision R n k y := by
    change ((ChainLocalNilpotence.iterate S k).f n).hom y = _
    rw [ChainLocalNilpotence.iterate_f_eq_linear_iterate]
    rfl
  have hi := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (smallContinuousSingularRelativeProjection_comp R U)) z
  change (π.f n) (((coefficientSmallContinuousInclusion R U).f n) z) = 0 at hi
  change ((ChainLocalNilpotence.iterate T k).f n) ((π.f n) y) = 0
  rw [hnat, hs, ← hz]
  exact hi

def smallContinuousSingularRelativeContractingHomotopy
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    Homotopy (𝟙 (smallContinuousSingularRelativeComplex R U)) 0 :=
  ChainLocalNilpotence.contraction_of_homotopy_and_local_nilpotence
    (smallContinuousSingularRelativeSubdivision R U)
    (smallContinuousSingularRelativeSubdivisionHomotopy R U)
    (smallContinuousSingularRelativeSubdivision_locally_nilpotent R U hcover)

theorem smallContinuousSingularRelativeComplex_acyclic
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    (smallContinuousSingularRelativeComplex R U).Acyclic :=
  ChainLocalNilpotence.acyclic_of_homotopy_and_local_nilpotence
    (smallContinuousSingularRelativeSubdivision R U)
    (smallContinuousSingularRelativeSubdivisionHomotopy R U)
    (smallContinuousSingularRelativeSubdivision_locally_nilpotent R U hcover)

theorem coefficientSmallContinuousInclusion_quasiIso
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    QuasiIso (coefficientSmallContinuousInclusion R U) := by
  exact RelativeAcyclicQuasiIso.quasiIso_of_acyclic_quotient
    (smallContinuousSingularShortComplex_shortExact R U)
    (smallContinuousSingularRelativeComplex_acyclic R U hcover)

theorem coefficientSmallContinuousCochainRestriction_quasiIso
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    QuasiIso (NativeSingularCochains.dualChainMap (coefficientSmallContinuousInclusion R U)) := by
  letI : QuasiIso (SSet.chainComplexMap (smallContinuousSingularInclusion U)
      (ModuleCat.of R R)) := by
    change QuasiIso (coefficientSmallContinuousInclusion R U)
    exact coefficientSmallContinuousInclusion_quasiIso R U hcover
  exact NativeSingularCochains.simplicial_dualChainMap_quasiIso R
    (smallContinuousSingularInclusion U)

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.smallContinuousSingularRelativeSubdivisionHomotopy
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.smallContinuousSingularRelativeSubdivision_locally_nilpotent
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.smallContinuousSingularRelativeContractingHomotopy
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.coefficientSmallContinuousInclusion_quasiIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.coefficientSmallContinuousCochainRestriction_quasiIso
