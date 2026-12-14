import CodexAIGCContinuousCochainOpenLiftMaps

/-! Relative first-vertex assignments from actual continuous local cochains,
with their genuine restriction formula on a common open neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M J : Type} [TopologicalSpace M]

abbrev continuousLocalCochainFamily (U : J → Opens M) (n : ℕ) :=
  ∀ j, Module.Dual ℝ ((continuousNativeChains (U j)).X n)

def continuousLocalSimplexSupport (U : J → Opens M) (n : ℕ) (j : J)
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) : Prop :=
  ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) _ σ x ∈ U j

noncomputable def continuousFirstVertexLabel (V : J → Opens M)
    (hc : ∀ x : M, ∃ j, x ∈ V j) (n : ℕ)
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) : J :=
  Classical.choose (hc (continuousSimplexVertex σ 0))

lemma continuousFirstVertexLabel_mem (V : J → Opens M)
    (hc : ∀ x : M, ∃ j, x ∈ V j) (n : ℕ)
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) :
    continuousSimplexVertex σ 0 ∈ V (continuousFirstVertexLabel V hc n σ) :=
  Classical.choose_spec (hc (continuousSimplexVertex σ 0))

def continuousRelativeLabelledCochain (A : Opens M) (U : J → Opens M) (V : J → Opens A)
    (hc : ∀ x : A, ∃ j, x ∈ V j) (n : ℕ) (a : continuousLocalCochainFamily U n) :
    Module.Dual ℝ ((continuousNativeChains A).X n) := by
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
    (n : ℕ) (a : continuousLocalCochainFamily U n) (W : Opens M) (hWA : W ≤ A)
    (T : J → Prop) (hWU : ∀ j, T j → W ≤ U j)
    (hlabel : ∀ y : A, (y : M) ∈ W → ∀ j, y ∈ V j → T j)
    (β : Module.Dual ℝ ((continuousNativeChains W).X n))
    (hcmp : ∀ j (hj : T j),
      (((openContinuousCochainPullback (Opens.inclusion (hWU j hj))
        (continuous_inclusion (hWU j hj))).f n).hom) (a j) = β) :
    (((openContinuousCochainPullback (Opens.inclusion hWA)
      (continuous_inclusion hWA)).f n).hom)
      (continuousRelativeLabelledCochain A U V hc n a) = β := by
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
  change continuousRelativeLabelledCochain A U V hc n a
    (((openContinuousChainMap (Opens.inclusion hWA)
      (continuous_inclusion hWA)).f n).hom
      (simplexGenerator (continuousNativeSet W) n σ)) = _
  rw [openContinuousChainMap_generator]
  unfold continuousRelativeLabelledCochain
  erw [assignmentCochain_generator]
  rw [dif_pos hs, he]
  have hh := congrArg (fun φ : Module.Dual ℝ
      ((continuousNativeChains W).X n) =>
      φ (simplexGenerator (continuousNativeSet W) n σ)) (hcmp j hj)
  change a j (((openContinuousChainMap (Opens.inclusion (hWU j hj))
    (continuous_inclusion (hWU j hj))).f n).hom
      (simplexGenerator (continuousNativeSet W) n σ)) = _ at hh
  rw [openContinuousChainMap_generator] at hh
  exact hh

end CodexAIGC.MixedHodge.ContinuousSingular
