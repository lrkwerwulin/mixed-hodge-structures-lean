import CodexAIGCBinaryContinuousMayerVietoris

/-! Exactness and the formulas for the maps in the Mayer–Vietoris sequence
of the actual continuous cochains of a binary open cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex

namespace CodexAIGC.MixedHodge.RingContinuousSingular

open ContinuousSingular NativeSingularCochains

variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M] (U V : Opens M)

abbrev continuousCohomology (M : Type) [TopologicalSpace M] (n : ℕ) :=
  (continuousNativeCochains R M).homology n

abbrev continuousCohomologyPullback {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) (n : ℕ) :
    continuousCohomology R B n ⟶ continuousCohomology R A n :=
  homologyMap (openContinuousCochainPullback R f hf) n

theorem continuousCohomologyPullback_comp {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : A → B) (hf : Continuous f) (g : B → C) (hg : Continuous g) (n : ℕ) :
    continuousCohomologyPullback R (g ∘ f) (hg.comp hf) n =
      continuousCohomologyPullback R g hg n ≫ continuousCohomologyPullback R f hf n := by
  unfold continuousCohomologyPullback
  rw [openContinuousCochainPullback_comp, homologyMap_comp]

def binaryCoverRestriction (h : U ⊔ V = ⊤) (n : ℕ) :
    continuousCohomology R M n ⟶ (binaryMiddle R U V).homology n :=
  (binaryCoverHomologyIso R U V h n).hom ≫ homologyMap (binaryRestrictionMap R U V) n

def binaryCoverDifference (n : ℕ) :
    (binaryMiddle R U V).homology n ⟶ continuousCohomology R (U ⊓ V : Opens M) n :=
  homologyMap (interDifferenceMap R U V) n

private theorem simplicialPullback_comp {A B C : SSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    simplicialPullback R (f ≫ g) = simplicialPullback R g ≫ simplicialPullback R f := by
  change dualChainMap (((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map
    (f ≫ g)) = _
  rw [Functor.map_comp, dualChainMap_comp]

private theorem ambient_restriction_fst :
    dualChainMap (coefficientSmallContinuousInclusion R (binaryOpens U V)) ≫
        binaryRestrictionMap R U V ≫
        productCochainsFst R (continuousNativeCochains R U) (continuousNativeCochains R V) =
      openContinuousCochainPullback R (Subtype.val : U → M) continuous_subtype_val := by
  have h :
      binaryRestrictionMap R U V ≫
          productCochainsFst R (continuousNativeCochains R U) (continuousNativeCochains R V) =
        simplicialPullback R (openIntoSmall (binaryOpens U V) false) := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [h]
  change simplicialPullback R (smallContinuousSingularInclusion (binaryOpens U V)) ≫
    simplicialPullback R (openIntoSmall (binaryOpens U V) false) = _
  rw [← simplicialPullback_comp, openIntoSmall_inclusion]
  rfl

private theorem ambient_restriction_snd :
    dualChainMap (coefficientSmallContinuousInclusion R (binaryOpens U V)) ≫
        binaryRestrictionMap R U V ≫
        productCochainsSnd R (continuousNativeCochains R U) (continuousNativeCochains R V) =
      openContinuousCochainPullback R (Subtype.val : V → M) continuous_subtype_val := by
  have h :
      binaryRestrictionMap R U V ≫
          productCochainsSnd R (continuousNativeCochains R U) (continuousNativeCochains R V) =
        simplicialPullback R (openIntoSmall (binaryOpens U V) true) := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [h]
  change simplicialPullback R (smallContinuousSingularInclusion (binaryOpens U V)) ≫
    simplicialPullback R (openIntoSmall (binaryOpens U V) true) = _
  rw [← simplicialPullback_comp, openIntoSmall_inclusion]
  rfl

theorem binaryCoverRestriction_fst (h : U ⊔ V = ⊤) (n : ℕ) :
    binaryCoverRestriction R U V h n ≫
        homologyMap (productCochainsFst R (continuousNativeCochains R U)
          (continuousNativeCochains R V)) n =
      continuousCohomologyPullback R (Subtype.val : U → M) continuous_subtype_val n := by
  unfold binaryCoverRestriction continuousCohomologyPullback
  change (homologyMap (dualChainMap (coefficientSmallContinuousInclusion R (binaryOpens U V))) n ≫
      homologyMap (binaryRestrictionMap R U V) n) ≫ _ = _
  rw [Category.assoc, ← homologyMap_comp, ← homologyMap_comp, ambient_restriction_fst]

theorem binaryCoverRestriction_snd (h : U ⊔ V = ⊤) (n : ℕ) :
    binaryCoverRestriction R U V h n ≫
        homologyMap (productCochainsSnd R (continuousNativeCochains R U)
          (continuousNativeCochains R V)) n =
      continuousCohomologyPullback R (Subtype.val : V → M) continuous_subtype_val n := by
  unfold binaryCoverRestriction continuousCohomologyPullback
  change (homologyMap (dualChainMap (coefficientSmallContinuousInclusion R (binaryOpens U V))) n ≫
      homologyMap (binaryRestrictionMap R U V) n) ≫ _ = _
  rw [Category.assoc, ← homologyMap_comp, ← homologyMap_comp, ambient_restriction_snd]

theorem binaryCoverDifference_eq (n : ℕ) :
    binaryCoverDifference R U V n =
      (homologyMap (productCochainsFst R (continuousNativeCochains R U)
          (continuousNativeCochains R V)) n ≫
        continuousCohomologyPullback R (Set.inclusion (show U ⊓ V ≤ U from inf_le_left))
          (continuous_inclusion _) n) -
      (homologyMap (productCochainsSnd R (continuousNativeCochains R U)
          (continuousNativeCochains R V)) n ≫
        continuousCohomologyPullback R (Set.inclusion (show U ⊓ V ≤ V from inf_le_right))
          (continuous_inclusion _) n) := by
  let L := productCochainsFst R (continuousNativeCochains R U) (continuousNativeCochains R V) ≫
    openContinuousCochainPullback R (Set.inclusion (show U ⊓ V ≤ U from inf_le_left))
      (continuous_inclusion _)
  let K := productCochainsSnd R (continuousNativeCochains R U) (continuousNativeCochains R V) ≫
    openContinuousCochainPullback R (Set.inclusion (show U ⊓ V ≤ V from inf_le_right))
      (continuous_inclusion _)
  have h : interDifferenceMap R U V = L - K := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  change (homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) n).map (interDifferenceMap R U V) = _
  rw [h, Functor.map_sub]
  unfold L K continuousCohomologyPullback
  rw [← homologyMap_comp, ← homologyMap_comp]
  rfl

private theorem functionExact_of_shortComplex {S : ShortComplex (ModuleCat R)} (hS : S.Exact) :
    Function.Exact S.f.hom S.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS

theorem binaryCover_exact_at_intersection (h : U ⊔ V = ⊤) (n : ℕ) :
    Function.Exact (binaryCoverDifference R U V n).hom (binaryCoverConnecting R U V h n).hom := by
  let hs := binaryCochainShortComplex_shortExact R U V
  let δ := hs.δ n (n + 1) (by simp)
  let e := binaryCoverHomologyIso R U V h (n + 1)
  have hex := functionExact_of_shortComplex R (hs.homology_exact₃ n (n + 1) (by simp))
  have he : Function.Injective e.inv.hom := (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  intro x
  change e.inv.hom (δ.hom x) = 0 ↔ _
  rw [← map_zero e.inv.hom, he.eq_iff]
  exact hex x

theorem binaryCover_exact_at_ambient (h : U ⊔ V = ⊤) (n : ℕ) :
    Function.Exact (binaryCoverConnecting R U V h n).hom
      (binaryCoverRestriction R U V h (n + 1)).hom := by
  let hs := binaryCochainShortComplex_shortExact R U V
  let δ := hs.δ n (n + 1) (by simp)
  let e := binaryCoverHomologyIso R U V h (n + 1)
  have hex := functionExact_of_shortComplex R (hs.homology_exact₁ n (n + 1) (by simp))
  have hinv (x) : e.hom.hom (e.inv.hom x) = x :=
    congrArg (fun f => f.hom x) e.inv_hom_id
  intro x
  change _ = 0 ↔ ∃ y, e.inv.hom (δ.hom y) = x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hex (e.hom.hom x)).mp hx
    refine ⟨y, (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
    rw [hinv, hy]
  · rintro ⟨y, hy⟩
    apply (hex (e.hom.hom x)).mpr
    exact ⟨y, (hinv _).symm.trans (congrArg e.hom.hom hy)⟩

theorem binaryCover_exact_at_pair (h : U ⊔ V = ⊤) (n : ℕ) :
    Function.Exact (binaryCoverRestriction R U V h n).hom
      (binaryCoverDifference R U V n).hom := by
  let hs := binaryCochainShortComplex_shortExact R U V
  let e := binaryCoverHomologyIso R U V h n
  have hex := functionExact_of_shortComplex R (hs.homology_exact₂ n)
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hex x).mp hx
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective e.hom).mp inferInstance y
    exact ⟨z, (congrArg (homologyMap (binaryRestrictionMap R U V) n).hom hz).trans hy⟩
  · rintro ⟨z, hz⟩
    exact (hex x).mpr ⟨e.hom.hom z, hz⟩

theorem binaryCoverRestriction_zero_injective (h : U ⊔ V = ⊤) :
    Function.Injective (binaryCoverRestriction R U V h 0).hom := by
  let S := binaryCochainShortComplex R U V
  haveI : Mono S.f := (binaryCochainShortComplex_shortExact R U V).mono_f
  haveI : Mono (homologyMap S.f 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S.f 0 (by
      intro i
      change i + 1 ≠ 0
      omega)
  change Function.Injective
    ((binaryCoverHomologyIso R U V h 0).hom ≫ homologyMap S.f 0).hom
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousCohomologyPullback_comp
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCoverRestriction_fst
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCoverRestriction_snd
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCoverDifference_eq
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCover_exact_at_intersection
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCover_exact_at_ambient
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCover_exact_at_pair
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCoverRestriction_zero_injective
