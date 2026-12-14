import CodexAIGCPuncturedPolydiskNormalCohomology

/-! On concentric punctured polydisks the normal angle agrees under actual
inclusion. This identifies the raw cohomology transition maps for shrinking
the neighbourhood on the stalk calculation. -/
noncomputable section
set_option autoImplicit false

open CategoryTheory Metric Opposite Set

namespace CodexAIGC.PuncturedPolydiskNormalHomotopy

open PuncturedPolydiskProduct
open MixedHodge.ContinuousSingular
open HomologicalComplex

variable {d : ℕ} (K : Finset (Fin d)) (c : Fin d → ℂ)
variable {s r : ℝ}

theorem domain_mono (hsr : s ≤ r) : domain K c s ⊆ domain K c r := by
  intro z hz
  change z ∈ Set.pi univ (fun i => if i ∈ K then ball (c i) s \ {0} else ball (c i) s) at hz
  change z ∈ Set.pi univ (fun i => if i ∈ K then ball (c i) r \ {0} else ball (c i) r)
  intro i hi
  have hz' := hz i hi
  by_cases hiK : i ∈ K
  · simp only [if_pos hiK] at hz' ⊢
    exact ⟨ball_subset_ball hsr hz'.1, hz'.2⟩
  · simp only [if_neg hiK] at hz' ⊢
    exact ball_subset_ball hsr hz'

variable (hsr : s ≤ r) (hs : 0 < s) (hr : 0 < r)
variable (hc : ∀ i ∈ K, c i = 0)

theorem angular_restriction :
    TopCat.ofHom (ContinuousMap.inclusion (domain_mono K c hsr)) ≫
      TopCat.ofHom (equiv K c r hr hc).toFun =
    TopCat.ofHom (equiv K c s hs hc).toFun := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  change equiv K c r hr hc (ContinuousMap.inclusion (domain_mono K c hsr) z) =
    equiv K c s hs hc z
  rw [equiv_apply, equiv_apply] <;> rfl

variable (R : Type) [CommRing R]

/-- The angular comparisons commute with the actual raw cohomology restriction. -/
theorem continuousCohomologyIso_restriction (n : ℕ) :
    (continuousCohomologyIso R K c r hr hc n).hom ≫
      homologyMap ((continuousCochainFunctor R).map
        (TopCat.ofHom (ContinuousMap.inclusion (domain_mono K c hsr))).op) n =
    (continuousCohomologyIso R K c s hs hc n).hom := by
  have h := congrArg Quiver.Hom.op (angular_restriction K c hsr hs hr hc)
  simp only [op_comp] at h
  rw [continuousCohomologyIso_hom, continuousCohomologyIso_hom, ← homologyMap_comp,
    ← (continuousCochainFunctor R).map_comp, h]

end CodexAIGC.PuncturedPolydiskNormalHomotopy

#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.domain_mono
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.angular_restriction
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.continuousCohomologyIso_restriction
