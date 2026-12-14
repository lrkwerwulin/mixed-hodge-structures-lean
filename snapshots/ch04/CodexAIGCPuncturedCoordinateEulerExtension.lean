import CodexAIGCCoordinateSplitDomain
import CodexAIGCPuncturedDiscEulerRegular

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.PuncturedDiscEulerDegreeZero

open CoordinateDivisionCoefficients RegularEulerPrimitive PuncturedDiscDescent
  PuncturedDiscEulerSplit AnalyticDirectionalDerivative

variable {d : ℕ}

private theorem mem_image_split (i : Fin (d+1)) {A : Set (E (d+1))} {z : E (d+1)} :
    split i z ∈ split i '' A ↔ z ∈ A := by
  constructor
  · rintro ⟨w,hw,he⟩
    rwa [← (split i).injective he]
  · exact fun hz => mem_image_of_mem _ hz

/-- Filling one punctured factor in an actual coordinate product leaves all
other factors fixed. The selected Euler derivative controls this extension. -/
theorem extends_on_coordinate_product (i : Fin (d+1)) (A : Fin (d+1) → Set ℂ)
    (hA : ∀ j, IsOpen (A j)) {r : ℝ} (hr : 0 < r)
    (hi : A i = puncturedDisc r) {z₀ : ℂ} (hz₀ : z₀ ∈ puncturedDisc r)
    {f G : E (d+1) → ℂ}
    (hf : AnalyticOnNhd ℂ f (univ.pi A))
    (hG : AnalyticOnNhd ℂ G (univ.pi (Function.update A i (ball (0 : ℂ) r))))
    (heuler : EqOn (fun z => z i * fderiv ℂ f z (normal i)) G (univ.pi A)) :
    ∃ F : E (d+1) → ℂ, AnalyticOnNhd ℂ F (univ.pi (Function.update A i (ball (0 : ℂ) r))) ∧
      EqOn f F (univ.pi A) := by
  let A' := Function.update A i (ball (0 : ℂ) r)
  let e := split i
  let P := univ.pi (A ∘ i.succAbove)
  have hP : IsOpen P := isOpen_set_pi finite_univ (fun j _ => hA (i.succAbove j))
  have hA' : A' ∘ i.succAbove = A ∘ i.succAbove := by
    funext j
    exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
  have hpun : e '' univ.pi A = P ×ˢ puncturedDisc r := by
    change split i '' univ.pi A = _
    rw [CoordinateSplitDomain.image_pi, hi]
  have hfull : e '' univ.pi A' = P ×ˢ ball (0 : ℂ) r := by
    change split i '' univ.pi A' = _
    rw [CoordinateSplitDomain.image_pi, hA']
    rw [show A' i = ball (0 : ℂ) r from Function.update_self _ _ _]
  let f' := f ∘ e.symm
  let G' := G ∘ e.symm
  have hmem {x : E d × ℂ} (hx : x ∈ P ×ˢ puncturedDisc r) : e.symm x ∈ univ.pi A := by
    apply (mem_image_split i).mp
    change e (e.symm x) ∈ e '' univ.pi A
    rwa [e.apply_symm_apply, hpun]
  have hf' : AnalyticOnNhd ℂ f' (P ×ˢ puncturedDisc r) := by
    intro x hx
    exact (hf _ (hmem hx)).comp (f := e.symm) (e.symm.toContinuousLinearMap.analyticAt x)
  have hG' : AnalyticOnNhd ℂ G' (P ×ˢ ball (0 : ℂ) r) := by
    intro x hx
    have hm : e.symm x ∈ univ.pi A' := by
      apply (mem_image_split i).mp
      change e (e.symm x) ∈ e '' univ.pi A'
      rwa [e.apply_symm_apply, hfull]
    exact (hG _ hm).comp (f := e.symm) (e.symm.toContinuousLinearMap.analyticAt x)
  have he' : EqOn (euler f') G' (P ×ˢ puncturedDisc r) := by
    intro x hx
    let z := e.symm x
    have hz : z ∈ univ.pi A := hmem hx
    change euler f' x = G z
    rw [← e.apply_symm_apply x]
    change (e z).2 * applyAt (f ∘ e.symm) (0,1) (e z) = G z
    rw [CoordinateSplitDomain.derivative_normal i (hf z hz).differentiableAt]
    exact heuler hz
  obtain ⟨F,hF,hEF⟩ := extends_on_product i hr hP hz₀ hf' hG' he'
  refine ⟨F ∘ e, ?_, ?_⟩
  · intro z hz
    have hw : e z ∈ P ×ˢ ball (0 : ℂ) r := hfull ▸ mem_image_of_mem e hz
    exact (hF _ hw).comp (f := e) (e.toContinuousLinearMap.analyticAt z)
  · intro z hz
    have hw : e z ∈ P ×ˢ puncturedDisc r := hpun ▸ mem_image_of_mem e hz
    have h := hEF hw
    change f (e.symm (e z)) = F (e z) at h
    rwa [e.symm_apply_apply] at h

#print axioms extends_on_coordinate_product

end CodexAIGC.PuncturedDiscEulerDegreeZero
