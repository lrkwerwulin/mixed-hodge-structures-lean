import CodexAIGCRingSmallContinuousQuasiIso
import CodexAIGCRingContinuousOpenCochains
import CodexAIGCNativeModuleCochainSubcomplex
import CodexAIGCSmallContinuousSingularCoverRefinement

/-! The actual locally-zero continuous cochains over the original ring.
Degreewise restriction is surjective because small simplex generators have
the existing degree retraction. No injective-map dual exactness over Z is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open NativeSingularCochains NativeModuleCochainSubcomplex ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

abbrev coefficientContinuousCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  dualChainCochainComplex (continuousSingularChainComplex R (M := M))

def coefficientSmallContinuousCochainRestriction {J : Type} (U : J → Opens M) :
    coefficientContinuousCochainComplex R (M := M) ⟶
      dualChainCochainComplex (coefficientSmallContinuousChain R U) :=
  dualChainMap (coefficientSmallContinuousInclusion R U)

instance coefficientSmallContinuousCochainRestriction_term_epi {J : Type}
    (U : J → Opens M) (n : ℕ) :
    Epi ((coefficientSmallContinuousCochainRestriction R U).f n) := by
  rw [ModuleCat.epi_iff_surjective]
  intro φ
  change Module.Dual R ((coefficientSmallContinuousChain R U).X n) at φ
  refine ⟨φ.comp (coefficientSmallDegreeRetraction R U n).hom, ?_⟩
  apply LinearMap.ext
  intro x
  change φ ((coefficientSmallDegreeRetraction R U n)
    (((coefficientSmallContinuousInclusion R U).f n) x)) = φ x
  exact congrArg φ (ConcreteCategory.congr_hom
    (coefficientSmallDegreeRetraction_leftInverse R U n) x)

instance coefficientSmallContinuousCochainRestriction_epi {J : Type}
    (U : J → Opens M) : Epi (coefficientSmallContinuousCochainRestriction R U) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  infer_instance

theorem coefficientSmallContinuousCochainKernel_acyclic {J : Type}
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    (kernelComplex (coefficientSmallContinuousCochainRestriction R U)).Acyclic := by
  letI : QuasiIso (coefficientSmallContinuousCochainRestriction R U) :=
    coefficientSmallContinuousCochainRestriction_quasiIso R U hcover
  exact kernelComplex_acyclic _

def coefficientSmallContinuousRefinementChainMap {J K : Type}
    (U : J → Opens M) (V : K → Opens M) (h : CoverRefines U V) :
    coefficientSmallContinuousChain R V ⟶ coefficientSmallContinuousChain R U :=
  SSet.chainComplexMap (smallContinuousSingularRefinement U V h) (ModuleCat.of R R)

theorem coefficientSmallContinuousRefinementChainMap_inclusion {J K : Type}
    (U : J → Opens M) (V : K → Opens M) (h : CoverRefines U V) :
    coefficientSmallContinuousRefinementChainMap R U V h ≫
      coefficientSmallContinuousInclusion R U = coefficientSmallContinuousInclusion R V := by
  change (((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map
      (smallContinuousSingularRefinement U V h)) ≫
      (((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map
        (smallContinuousSingularInclusion U)) = _
  rw [← Functor.map_comp, smallContinuousSingularRefinement_inclusion]
  rfl

def coefficientSmallContinuousRefinementCochainMap {J K : Type}
    (U : J → Opens M) (V : K → Opens M) (h : CoverRefines U V) :
    dualChainCochainComplex (coefficientSmallContinuousChain R U) ⟶
      dualChainCochainComplex (coefficientSmallContinuousChain R V) :=
  dualChainMap (coefficientSmallContinuousRefinementChainMap R U V h)

theorem coefficientSmallContinuousCochainRestriction_refinement {J K : Type}
    (U : J → Opens M) (V : K → Opens M) (h : CoverRefines U V) :
    coefficientSmallContinuousCochainRestriction R U ≫
      coefficientSmallContinuousRefinementCochainMap R U V h =
        coefficientSmallContinuousCochainRestriction R V := by
  change dualChainMap (coefficientSmallContinuousInclusion R U) ≫
    dualChainMap (coefficientSmallContinuousRefinementChainMap R U V h) = _
  rw [← dualChainMap_comp, coefficientSmallContinuousRefinementChainMap_inclusion]
  rfl

theorem coefficientSmallContinuousCochainKernel_refinement {J K : Type}
    (U : J → Opens M) (V : K → Opens M) (h : CoverRefines U V) (n : ℕ) :
    kernelTerms (coefficientSmallContinuousCochainRestriction R U) n ≤
      kernelTerms (coefficientSmallContinuousCochainRestriction R V) n := by
  intro x hx
  change ((coefficientSmallContinuousCochainRestriction R U).f n) x = 0 at hx
  change ((coefficientSmallContinuousCochainRestriction R V).f n) x = 0
  have he := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n)
      (coefficientSmallContinuousCochainRestriction_refinement R U V h)) x
  change ((coefficientSmallContinuousRefinementCochainMap R U V h).f n)
    (((coefficientSmallContinuousCochainRestriction R U).f n) x) =
      ((coefficientSmallContinuousCochainRestriction R V).f n) x at he
  rw [← he, hx, map_zero]

def IsLocallyZeroContinuousCochain (n : ℕ)
    (x : (coefficientContinuousCochainComplex R (M := M)).X n) : Prop :=
  ∃ (J : Type) (U : J → Opens M), (∀ y : M, ∃ j, y ∈ U j) ∧
    x ∈ kernelTerms (coefficientSmallContinuousCochainRestriction R U) n

def locallyZeroContinuousCochains (n : ℕ) :
    Submodule R ((coefficientContinuousCochainComplex R (M := M)).X n) where
  carrier := {x | IsLocallyZeroContinuousCochain R n x}
  zero_mem' := by
    refine ⟨PUnit, fun _ => ⊤, ?_, ?_⟩
    · intro y; exact ⟨PUnit.unit, trivial⟩
    · exact (kernelTerms
        (coefficientSmallContinuousCochainRestriction R (fun _ : PUnit => ⊤)) n).zero_mem
  add_mem' := by
    rintro x y ⟨J, U, hU, hx⟩ ⟨K, V, hV, hy⟩
    let W : J × K → Opens M := fun p => U p.1 ⊓ V p.2
    have hUW : CoverRefines U W := fun p => ⟨p.1, inf_le_left⟩
    have hVW : CoverRefines V W := fun p => ⟨p.2, inf_le_right⟩
    refine ⟨J × K, W, ?_, ?_⟩
    · intro z
      obtain ⟨j, hj⟩ := hU z
      obtain ⟨k, hk⟩ := hV z
      exact ⟨(j, k), hj, hk⟩
    · exact (kernelTerms (coefficientSmallContinuousCochainRestriction R W) n).add_mem
        (coefficientSmallContinuousCochainKernel_refinement R U W hUW n hx)
        (coefficientSmallContinuousCochainKernel_refinement R V W hVW n hy)
  smul_mem' := by
    rintro a x ⟨J, U, hU, hx⟩
    exact ⟨J, U, hU,
      (kernelTerms (coefficientSmallContinuousCochainRestriction R U) n).smul_mem a hx⟩

theorem locallyZeroContinuousCochains_differential (i j : ℕ)
    (x : (coefficientContinuousCochainComplex R (M := M)).X i)
    (hx : x ∈ locallyZeroContinuousCochains R (M := M) i) :
    ((coefficientContinuousCochainComplex R (M := M)).d i j) x ∈
      locallyZeroContinuousCochains R (M := M) j := by
  obtain ⟨J, U, hU, hx⟩ := hx
  exact ⟨J, U, hU, kernelTerms_differential
    (coefficientSmallContinuousCochainRestriction R U) i j x hx⟩

def locallyZeroContinuousCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  complex (coefficientContinuousCochainComplex R (M := M))
    (locallyZeroContinuousCochains R) (locallyZeroContinuousCochains_differential R)

def locallyZeroContinuousCochainInclusion :
    locallyZeroContinuousCochainComplex R (M := M) ⟶
      coefficientContinuousCochainComplex R (M := M) :=
  inclusion (coefficientContinuousCochainComplex R)
    (locallyZeroContinuousCochains R) (locallyZeroContinuousCochains_differential R)

theorem locallyZeroContinuousCochainComplex_acyclic :
    (locallyZeroContinuousCochainComplex R (M := M)).Acyclic := by
  intro n
  rw [exactAt_iff]
  apply ModuleCat.shortComplex_exact
  change Function.Exact ((locallyZeroContinuousCochainComplex R).dTo n)
    ((locallyZeroContinuousCochainComplex R).dFrom n)
  intro x
  constructor
  · intro hx
    obtain ⟨J, U, hU, hxU⟩ := x.2
    let K := kernelComplex (coefficientSmallContinuousCochainRestriction R U)
    let xK : K.X n := ⟨x.val, hxU⟩
    have hxK : (K.dFrom n) xK = 0 := by
      apply Subtype.ext
      have hfull := congrArg
        (fun z : (locallyZeroContinuousCochainComplex R (M := M)).xNext n => z.val) hx
      exact hfull
    have hKE : Function.Exact (K.dTo n) (K.dFrom n) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (K.sc n)).mp
        ((exactAt_iff K n).mp (coefficientSmallContinuousCochainKernel_acyclic R U hU n))
    obtain ⟨y, hy⟩ := (hKE xK).mp hxK
    refine ⟨⟨y.val, ⟨J, U, hU, y.2⟩⟩, ?_⟩
    apply Subtype.ext
    exact congrArg (fun z : K.X n => z.val) hy
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom
      ((locallyZeroContinuousCochainComplex R).dTo_comp_dFrom n) y


/-! Ring kernel and open-restriction dictionary. Geometry remains over ℝ. -/
variable {N : Type} [TopologicalSpace N]

lemma coefficientSmallContinuousCochainRestriction_generator {J : Type}
    (U : J → Opens M) (n : ℕ)
    (φ : Module.Dual R ((continuousSingularChainComplex R (M := M)).X n))
    (σ : (smallContinuousSingularSet (M := M) U).obj (op (SimplexCategory.mk n))) :
    (show Module.Dual R ((coefficientSmallContinuousChain R U).X n) from
      ((coefficientSmallContinuousCochainRestriction R U).f n).hom φ)
        (simplexGenerator (smallContinuousSingularSet U) n σ) =
      φ (simplexGenerator (TopCat.toSSet.obj (TopCat.of M)) n σ.1) := by
  change φ (((coefficientSmallContinuousInclusion R U).f n)
    (simplexGenerator (smallContinuousSingularSet U) n σ)) = _
  exact congrArg φ (ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f (smallContinuousSingularSet U)
      (TopCat.toSSet.obj (TopCat.of M)) (smallContinuousSingularInclusion U)
      (ModuleCat.of R R) σ) (1 : R))

lemma coefficientSmallContinuousCochainKernel_iff {J : Type}
    (U : J → Opens M) (n : ℕ)
    (φ : Module.Dual R ((continuousSingularChainComplex R (M := M)).X n)) :
    φ ∈ kernelTerms (coefficientSmallContinuousCochainRestriction R U) n ↔
      ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)),
        IsCoverSmall U (op (SimplexCategory.mk n)) σ →
          φ (simplexGenerator (TopCat.toSSet.obj (TopCat.of M)) n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    change ((coefficientSmallContinuousCochainRestriction R U).f n).hom φ = 0 at hφ
    have hz := congrArg
      (fun ψ : Module.Dual R ((coefficientSmallContinuousChain R U).X n) =>
        ψ (simplexGenerator (smallContinuousSingularSet U) n ⟨σ, hσ⟩)) hφ
    exact (coefficientSmallContinuousCochainRestriction_generator R U n φ ⟨σ, hσ⟩).symm.trans
      (by simpa only [LinearMap.zero_apply] using hz)
  · intro hφ
    change ((coefficientSmallContinuousInclusion R U).f n).hom.dualMap φ = 0
    apply simplicialCochain_ext (smallContinuousSingularSet U) n
    intro σ
    exact (coefficientSmallContinuousCochainRestriction_generator R U n φ σ).trans
      (hφ σ.1 σ.2)

lemma locallyZeroContinuousCochain_iff_simplex_neighborhoods (n : ℕ)
    (φ : Module.Dual R ((continuousSingularChainComplex R (M := M)).X n)) :
    IsLocallyZeroContinuousCochain R n φ ↔
      ∀ p : M, ∃ V : Opens M, p ∈ V ∧
        ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)),
          (∀ x : stdSimplex ℝ (Fin (n + 1)),
            TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ x ∈ V) →
          φ (simplexGenerator (TopCat.toSSet.obj (TopCat.of M)) n σ) = 0 := by
  classical
  constructor
  · rintro ⟨K, V, hV, hφ⟩ p
    obtain ⟨k, hk⟩ := hV p
    refine ⟨V k, hk, ?_⟩
    intro σ hσ
    exact (coefficientSmallContinuousCochainKernel_iff R V n φ).mp hφ σ ⟨k, hσ⟩
  · intro hp
    let V : M → Opens M := fun p => Classical.choose (hp p)
    refine ⟨M, V, ?_, ?_⟩
    · intro p
      exact ⟨p, (Classical.choose_spec (hp p)).1⟩
    · apply (coefficientSmallContinuousCochainKernel_iff R V n φ).mpr
      intro σ hσ
      obtain ⟨p, hpσ⟩ := hσ
      exact (Classical.choose_spec (hp p)).2 σ hpσ

lemma openContinuousCochainPullback_generator (f : M → N) (hf : Continuous f)
    (n : ℕ) (φ : Module.Dual R ((continuousNativeChains R N).X n))
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) :
    ((openContinuousChainMap R f hf).f n).hom.dualMap φ
        (simplexGenerator (continuousNativeSet M) n σ) =
      φ (simplexGenerator (continuousNativeSet N) n ((openContinuousSingularMap f hf).app _ σ)) :=
  congrArg φ (openContinuousChainMap_generator R f hf n σ)

lemma continuousCochainOpenRestriction_zero_iff (U : Opens M) (n : ℕ)
    (φ : Module.Dual R ((continuousSingularChainComplex R (M := M)).X n)) :
    ((openContinuousCochainPullback R (Subtype.val : U → M)
      continuous_subtype_val).f n).hom φ = 0 ↔
      ∀ σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n)),
        (∀ x, TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ x ∈ U) →
        φ (simplexGenerator (continuousNativeSet M) n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    let τ := continuousSimplexOpenLift U σ hσ
    change ((openContinuousChainMap R (Subtype.val : U → M)
      continuous_subtype_val).f n).hom.dualMap φ = 0 at hφ
    have hg := openContinuousCochainPullback_generator R
      (Subtype.val : U → M) continuous_subtype_val n φ τ
    have hz := congrArg
      (fun ψ : Module.Dual R ((continuousNativeChains R U).X n) =>
        ψ (simplexGenerator (continuousNativeSet U) n τ)) hφ
    have he := continuousSimplexOpenLift_inclusion U σ hσ
    have hgen := congrArg (fun q => φ (simplexGenerator (continuousNativeSet M) n q)) he
    exact hgen.symm.trans (hg.symm.trans (by simpa only [LinearMap.zero_apply] using hz))
  · intro hφ
    change ((openContinuousChainMap R (Subtype.val : U → M)
      continuous_subtype_val).f n).hom.dualMap φ = 0
    apply simplicialCochain_ext (continuousNativeSet U) n
    intro τ
    let σ := (openContinuousSingularMap (Subtype.val : U → M)
      continuous_subtype_val).app (op (SimplexCategory.mk n)) τ
    have hσ : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
        (op (SimplexCategory.mk n)) σ x ∈ U := by
      intro x
      change (TopCat.toSSetObjEquiv (TopCat.of U) (op (SimplexCategory.mk n)) τ x).val ∈ U
      exact (TopCat.toSSetObjEquiv (TopCat.of U) (op (SimplexCategory.mk n)) τ x).property
    exact (openContinuousCochainPullback_generator R
      (Subtype.val : U → M) continuous_subtype_val n φ τ).trans (hφ σ hσ)

lemma locallyZeroContinuousCochain_iff_open_restrictions (n : ℕ)
    (φ : Module.Dual R ((continuousSingularChainComplex R (M := M)).X n)) :
    IsLocallyZeroContinuousCochain R n φ ↔
      ∀ p : M, ∃ U : Opens M, p ∈ U ∧
        ((openContinuousCochainPullback R (Subtype.val : U → M)
          continuous_subtype_val).f n).hom φ = 0 := by
  rw [locallyZeroContinuousCochain_iff_simplex_neighborhoods R]
  constructor
  · intro hp p
    obtain ⟨U, hpU, hU⟩ := hp p
    exact ⟨U, hpU, (continuousCochainOpenRestriction_zero_iff R U n φ).mpr hU⟩
  · intro hp p
    obtain ⟨U, hpU, hU⟩ := hp p
    exact ⟨U, hpU, (continuousCochainOpenRestriction_zero_iff R U n φ).mp hU⟩

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.coefficientSmallContinuousCochainRestriction_term_epi
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.coefficientSmallContinuousCochainKernel_acyclic
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.coefficientSmallContinuousCochainRestriction_refinement
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroContinuousCochainComplex_acyclic

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.coefficientSmallContinuousCochainKernel_iff
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroContinuousCochain_iff_simplex_neighborhoods
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroContinuousCochain_iff_open_restrictions
