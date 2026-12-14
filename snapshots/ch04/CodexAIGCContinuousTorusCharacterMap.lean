import CodexAIGCContinuousTorusCharacters
import CodexAIGCNormalCircleWinding

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.ContinuousTorusCharacterMap

local notation "𝕋" => AddCircle (1 : ℝ)

variable {B ι : Type} [TopologicalSpace B] [Fintype ι]

/-- The actual circle-valued characters with integer normal winding numbers. -/
def character : (ι → ℤ) →ₗ[ℤ] C(B × (ι → 𝕋), 𝕋) where
  toFun n := ⟨fun y => ∑ i, n i • y.2 i, continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_snd).zsmul (n i))⟩
  map_add' n m := by
    apply ContinuousMap.ext
    intro y
    change (∑ i, (n i+m i) • y.2 i) = (∑ i, n i • y.2 i) + ∑ i, m i • y.2 i
    simp only [add_zsmul, Finset.sum_add_distrib]
  map_smul' a n := by
    apply ContinuousMap.ext
    intro y
    change (∑ i, (a * n i) • y.2 i) = a • ∑ i, n i • y.2 i
    simp only [Finset.smul_sum, mul_smul]

/-- A character with a continuous real lift has all its normal winding
numbers zero, by restriction to the actual coordinate circles. -/
theorem zero_of_real_lift (b₀ : B) (n : ι → ℤ) (g : C(B × (ι → 𝕋), ℝ))
    (hg : ∀ y, (g y : 𝕋) = character n y) : n = 0 := by
  classical
  funext i
  let u (t : 𝕋) : ι → 𝕋 := fun j => if j = i then t else 0
  let j : C(𝕋, B × (ι → 𝕋)) := ⟨fun t => (b₀, u t), continuous_const.prodMk (continuous_pi (fun k => by
    by_cases hk : k = i
    · have hc : Continuous (fun t : 𝕋 => t) := continuous_id
      simpa only [u, if_pos hk] using hc
    · simpa only [u, if_neg hk] using (continuous_const : Continuous (fun _ : 𝕋 => (0 : 𝕋)))))⟩
  change n i = 0
  apply (NormalCircleWinding.lift_iff (n i)).1
  refine ⟨g.comp j, fun t => ?_⟩
  change (g (j t) : 𝕋) = n i • t
  rw [hg]
  change (∑ k, n k • u t k) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [u]
  · intro k _ hk
    simp [u, hk]

#print axioms character
#print axioms zero_of_real_lift

end CodexAIGC.ContinuousTorusCharacterMap
