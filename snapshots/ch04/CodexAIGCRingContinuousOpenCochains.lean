import CodexAIGCContinuousCochainSheafAugmentation
import CodexAIGCSimplicialCochainAssignments
import CodexAIGCRelativeOpenCoverLabels
import Mathlib.Topology.Sheaves.Flasque

/-! Actual arbitrary-CommRing continuous cochains: open lifting, generator maps,
zero extension across open inclusions, and relative first-vertex assignments.
The geometric simplices remain real simplices; R is only the coefficient ring. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open NativeSingularCochains
open ContinuousSingular
section
variable (R : Type) [CommRing R]
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

abbrev continuousNativeSet (M : Type) [TopologicalSpace M] := TopCat.toSSet.obj (TopCat.of M)
abbrev continuousNativeChains (M : Type) [TopologicalSpace M] :=
  (continuousNativeSet M).chainComplex (ModuleCat.of R R)

def openContinuousSingularMap (f : M → N) (hf : Continuous f) :
    continuousNativeSet M ⟶ continuousNativeSet N :=
  TopCat.toSSet.map (TopCat.ofHom ⟨f,hf⟩)

def openContinuousChainMap (f : M → N) (hf : Continuous f) :
    continuousNativeChains R M ⟶ continuousNativeChains R N :=
  (continuousChainFunctor R).map (TopCat.ofHom ⟨f,hf⟩)

def openContinuousCochainPullback (f : M → N) (hf : Continuous f) :=
  NativeSingularCochains.dualChainMap (openContinuousChainMap R f hf)

lemma openContinuousChainMap_generator (f : M → N) (hf : Continuous f)
    (n : ℕ) (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) :
    ((openContinuousChainMap R f hf).f n).hom
      (simplexGenerator (continuousNativeSet M) n σ) =
    simplexGenerator (continuousNativeSet N) n
      ((openContinuousSingularMap f hf).app _ σ) := by
  have h := congrArg
    (fun u : ModuleCat.of R R ⟶ (continuousNativeChains R N).X n => u.hom 1)
    (SSet.ι_chainComplexMap_f (continuousNativeSet M) (continuousNativeSet N)
      (openContinuousSingularMap f hf) (ModuleCat.of R R) σ)
  simpa only [simplexGenerator, ModuleCat.hom_comp, LinearMap.comp_apply] using! h

lemma openContinuousCochainPullback_comp (f : M → N) (hf : Continuous f)
    (g : N → P) (hg : Continuous g) :
    openContinuousCochainPullback R (g ∘ f) (hg.comp hf) =
      openContinuousCochainPullback R g hg ≫ openContinuousCochainPullback R f hf := by
  change dualChainMap ((continuousChainFunctor R).map
    (TopCat.ofHom ⟨f,hf⟩ ≫ TopCat.ofHom ⟨g,hg⟩)) = _
  rw [(continuousChainFunctor R).map_comp, dualChainMap_comp]
  rfl

def continuousSimplexVertex {n : ℕ}
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) (i : Fin (n+1)) : M :=
  TopCat.toSSetObjEquiv (TopCat.of M) _ σ (stdSimplex.vertex i)

def continuousSimplexOpenLift (U : Opens M) {n : ℕ}
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n)))
    (h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) _ σ x ∈ U) :
    (continuousNativeSet U).obj (op (SimplexCategory.mk n)) :=
  (TopCat.toSSetObjEquiv (TopCat.of U) _).symm
    ⟨fun x => ⟨TopCat.toSSetObjEquiv (TopCat.of M) _ σ x, h x⟩,
      (TopCat.toSSetObjEquiv (TopCat.of M) _ σ).continuous.subtype_mk _⟩

omit [CommRing R] in
lemma continuousSimplexOpenLift_inclusion (U : Opens M) {n : ℕ}
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n)))
    (h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) _ σ x ∈ U) :
    (openContinuousSingularMap (Subtype.val : U → M) continuous_subtype_val).app _
      (continuousSimplexOpenLift U σ h) = σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) _).injective
  ext x
  rfl

omit [CommRing R] in
lemma continuousOpenInclusion_injective (U : Opens M) (n : ℕ) :
    Function.Injective ((openContinuousSingularMap (Subtype.val : U → M)
      continuous_subtype_val).app (op (SimplexCategory.mk n))) := by
  intro σ τ h
  apply (TopCat.toSSetObjEquiv (TopCat.of U) _).injective
  ext x
  exact congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of M) _ z x) h


abbrev continuousNativeCochains (M : Type) [TopologicalSpace M] :=
  dualChainCochainComplex (continuousNativeChains R M)
end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

def continuousOpenCochainExtension (A : Opens M) (n : ℕ)
    (φ : Module.Dual R ((continuousNativeChains R A).X n)) :
    Module.Dual R ((continuousNativeChains R M).X n) := by
  classical
  exact assignmentCochain (continuousNativeSet M) n fun σ =>
    if h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
        (op (SimplexCategory.mk n)) σ x ∈ A then
      φ (simplexGenerator (continuousNativeSet A) n
        (continuousSimplexOpenLift A σ h)) else 0

lemma continuousOpenCochainExtension_restrict (A : Opens M) (n : ℕ)
    (φ : Module.Dual R ((continuousNativeChains R A).X n)) :
    (((openContinuousCochainPullback R (Subtype.val : A → M)
      continuous_subtype_val).f n).hom) (continuousOpenCochainExtension R A n φ) = φ := by
  classical
  apply simplicialCochain_ext (continuousNativeSet A) n
  intro σ
  let σM := (openContinuousSingularMap (Subtype.val : A → M)
    continuous_subtype_val).app (op (SimplexCategory.mk n)) σ
  have hs : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M)
      (op (SimplexCategory.mk n)) σM x ∈ A := fun x =>
    (TopCat.toSSetObjEquiv (TopCat.of A) (op (SimplexCategory.mk n)) σ x).2
  have he : continuousSimplexOpenLift A σM hs = σ := by
    apply continuousOpenInclusion_injective A n
    exact continuousSimplexOpenLift_inclusion A σM hs
  change continuousOpenCochainExtension R A n φ
    (((openContinuousChainMap R (Subtype.val : A → M) continuous_subtype_val).f n).hom
      (simplexGenerator (continuousNativeSet A) n σ)) = _
  rw [openContinuousChainMap_generator R]
  unfold continuousOpenCochainExtension
  erw [assignmentCochain_generator]
  rw [dif_pos hs, he]

lemma continuousRawOpenCochainRestriction_surjective (A : Opens M) (n : ℕ) :
    Function.Surjective (((openContinuousCochainPullback R
      (Subtype.val : A → M) continuous_subtype_val).f n).hom) := by
  intro φ
  exact ⟨continuousOpenCochainExtension R A n φ, continuousOpenCochainExtension_restrict R A n φ⟩

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

def continuousNestedOpenCochainExtension (U V : Opens M) (n : ℕ)
    (φ : Module.Dual R ((continuousNativeChains R U).X n)) :
    Module.Dual R ((continuousNativeChains R V).X n) :=
  (((openContinuousCochainPullback R (Subtype.val : V → M)
    continuous_subtype_val).f n).hom) (continuousOpenCochainExtension R U n φ)

lemma continuousNestedOpenCochainExtension_restrict (U V : Opens M) (h : U ≤ V) (n : ℕ)
    (φ : Module.Dual R ((continuousNativeChains R U).X n)) :
    (((openContinuousCochainPullback R (Opens.inclusion h)
      (continuous_inclusion h)).f n).hom)
      (continuousNestedOpenCochainExtension R U V n φ) = φ := by
  have hh := congrArg (fun f => (f.f n).hom (continuousOpenCochainExtension R U n φ))
    (openContinuousCochainPullback_comp R (Opens.inclusion h)
      (continuous_inclusion h) (Subtype.val : V → M) continuous_subtype_val)
  exact hh.symm.trans (continuousOpenCochainExtension_restrict R U n φ)

lemma continuousSingularRawRestriction_surjective (U V : Opens M) (h : U ≤ V) (n : ℕ) :
    Function.Surjective
      (((continuousCochainPresheafComplex R M).X n).map (homOfLE h).op) := by
  intro φ
  exact ⟨continuousNestedOpenCochainExtension R U V n φ,
    continuousNestedOpenCochainExtension_restrict R U V h n φ⟩

instance continuousSingularRawPresheaf_isFlasque (n : ℕ) :
    TopCat.Presheaf.IsFlasque ((continuousCochainPresheafComplex R M).X n) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact continuousSingularRawRestriction_surjective R V.unop U.unop i.unop.le n

end

section
variable (R : Type) [CommRing R]
variable {M J : Type} [TopologicalSpace M]

abbrev continuousLocalCochainFamily (U : J → Opens M) (n : ℕ) :=
  ∀ j, Module.Dual R ((continuousNativeChains R (U j)).X n)

def continuousLocalSimplexSupport (U : J → Opens M) (n : ℕ) (j : J)
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) : Prop :=
  ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) _ σ x ∈ U j

noncomputable def continuousFirstVertexLabel (V : J → Opens M)
    (hc : ∀ x : M, ∃ j, x ∈ V j) (n : ℕ)
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) : J :=
  Classical.choose (hc (continuousSimplexVertex σ 0))

omit [CommRing R] in
lemma continuousFirstVertexLabel_mem (V : J → Opens M)
    (hc : ∀ x : M, ∃ j, x ∈ V j) (n : ℕ)
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) :
    continuousSimplexVertex σ 0 ∈ V (continuousFirstVertexLabel V hc n σ) :=
  Classical.choose_spec (hc (continuousSimplexVertex σ 0))

def continuousRelativeLabelledCochain (A : Opens M) (U : J → Opens M) (V : J → Opens A)
    (hc : ∀ x : A, ∃ j, x ∈ V j) (n : ℕ) (a : continuousLocalCochainFamily R U n) :
    Module.Dual R ((continuousNativeChains R A).X n) := by
  classical
  exact assignmentCochain (continuousNativeSet A) n fun σ =>
    let j := continuousFirstVertexLabel V hc n σ
    let σM := (openContinuousSingularMap (Subtype.val : A → M)
      continuous_subtype_val).app (op (SimplexCategory.mk n)) σ
    if h : continuousLocalSimplexSupport U n j σM then
      a j (simplexGenerator (continuousNativeSet (U j)) n
        (continuousSimplexOpenLift (U j) σM h)) else 0

lemma continuousRelativeLabelledCochain_restriction (A : Opens M)
    (U : J → Opens M) (V : J → Opens A) (hc : ∀ x : A, ∃ j, x ∈ V j)
    (n : ℕ) (a : continuousLocalCochainFamily R U n) (W : Opens M) (hWA : W ≤ A)
    (T : J → Prop) (hWU : ∀ j, T j → W ≤ U j)
    (hlabel : ∀ y : A, (y : M) ∈ W → ∀ j, y ∈ V j → T j)
    (β : Module.Dual R ((continuousNativeChains R W).X n))
    (hcmp : ∀ j (hj : T j),
      (((openContinuousCochainPullback R (Opens.inclusion (hWU j hj))
        (continuous_inclusion (hWU j hj))).f n).hom) (a j) = β) :
    (((openContinuousCochainPullback R (Opens.inclusion hWA)
      (continuous_inclusion hWA)).f n).hom)
      (continuousRelativeLabelledCochain R A U V hc n a) = β := by
  classical
  apply simplicialCochain_ext (continuousNativeSet W) n
  intro σ
  let σA := (openContinuousSingularMap (Opens.inclusion hWA)
    (continuous_inclusion hWA)).app (op (SimplexCategory.mk n)) σ
  let σM := (openContinuousSingularMap (Subtype.val : A → M)
    continuous_subtype_val).app (op (SimplexCategory.mk n)) σA
  let j := continuousFirstVertexLabel V hc n σA
  have hj : T j := hlabel (continuousSimplexVertex σA 0)
    (by exact (continuousSimplexVertex σ 0).property) j
    (continuousFirstVertexLabel_mem V hc n σA)
  have hs : continuousLocalSimplexSupport U n j σM := by
    intro z
    exact hWU j hj (TopCat.toSSetObjEquiv (TopCat.of W)
      (op (SimplexCategory.mk n)) σ z).property
  have he : continuousSimplexOpenLift (U j) σM hs =
      (openContinuousSingularMap (Opens.inclusion (hWU j hj))
        (continuous_inclusion (hWU j hj))).app (op (SimplexCategory.mk n)) σ := by
    apply continuousOpenInclusion_injective (U j) n
    rw [continuousSimplexOpenLift_inclusion]
    apply (TopCat.toSSetObjEquiv (TopCat.of M) _).injective
    ext x
    rfl
  change continuousRelativeLabelledCochain R A U V hc n a
    (((openContinuousChainMap R (Opens.inclusion hWA)
      (continuous_inclusion hWA)).f n).hom
      (simplexGenerator (continuousNativeSet W) n σ)) = _
  rw [openContinuousChainMap_generator R]
  unfold continuousRelativeLabelledCochain
  erw [assignmentCochain_generator]
  rw [dif_pos hs, he]
  have hh := congrArg (fun φ : Module.Dual R
      ((continuousNativeChains R W).X n) =>
      φ (simplexGenerator (continuousNativeSet W) n σ)) (hcmp j hj)
  change a j (((openContinuousChainMap R (Opens.inclusion (hWU j hj))
    (continuous_inclusion (hWU j hj))).f n).hom
      (simplexGenerator (continuousNativeSet W) n σ)) = _ at hh
  rw [openContinuousChainMap_generator R] at hh
  exact hh

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

def continuousTopOpenIso : TopCat.of M ≅ TopCat.of (⊤ : Opens M) where
  hom := TopCat.ofHom ⟨fun x => ⟨x,trivial⟩,continuous_id.subtype_mk _⟩
  inv := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

def continuousSingularTopOpenChainIso :
    continuousNativeChains R M ≅
      continuousNativeChains R (⊤ : Opens M) :=
  (continuousChainFunctor R).mapIso (continuousTopOpenIso (M := M))

def continuousSingularTopOpenCochainIso :
    continuousNativeCochains R M ≅
      continuousNativeCochains R (⊤ : Opens M) where
  hom := dualChainMap (continuousSingularTopOpenChainIso R (M := M)).inv
  inv := dualChainMap (continuousSingularTopOpenChainIso R (M := M)).hom
  hom_inv_id := by
    rw [←dualChainMap_comp,Iso.hom_inv_id,dualChainMap_id]
  inv_hom_id := by
    rw [←dualChainMap_comp,Iso.inv_hom_id,dualChainMap_id]

lemma continuousSingularTopOpenCochainIso_restriction (U : Opens M) :
    (continuousSingularTopOpenCochainIso R (M := M)).hom ≫
      openContinuousCochainPullback R (Opens.inclusion (show U ≤ ⊤ from le_top))
        (continuous_inclusion le_top) =
      openContinuousCochainPullback R (Subtype.val : U → M) continuous_subtype_val := by
  change openContinuousCochainPullback R (Subtype.val : (⊤ : Opens M) → M)
    continuous_subtype_val ≫ _ = _
  rw [←openContinuousCochainPullback_comp R]
  rfl

end

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.openContinuousChainMap_generator
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.openContinuousCochainPullback_comp
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousOpenCochainExtension_restrict
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularRawRestriction_surjective
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularRawPresheaf_isFlasque
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousRelativeLabelledCochain_restriction
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularTopOpenCochainIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularTopOpenCochainIso_restriction
