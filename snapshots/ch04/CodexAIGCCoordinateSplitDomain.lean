import CodexAIGCRegularEulerPrimitive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace CodexAIGC.CoordinateSplitDomain

open CoordinateDivisionCoefficients RegularEulerPrimitive AnalyticDirectionalDerivative

variable {d : ℕ} (i : Fin (d+1))

/-- The original product of coordinate domains splits off its selected
factor, including when that factor is a punctured disk. -/
theorem image_pi (A : Fin (d+1) → Set ℂ) :
    split i '' (univ.pi A) = (univ.pi (A ∘ i.succAbove)) ×ˢ A i := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨fun j _ => hz (i.succAbove j) (mem_univ _), hz i (mem_univ _)⟩
  · intro hx
    refine ⟨(split i).symm x, ?_, (split i).apply_symm_apply x⟩
    intro j _
    induction j using Fin.succAboveCases i
    · simpa only [split_symm_apply, Fin.insertNth_apply_same] using hx.2
    · simpa only [split_symm_apply, Fin.insertNth_apply_succAbove, Function.comp_apply] using hx.1 _ (mem_univ _)

theorem split_normal (c : ℂ) :
    split i (Pi.single i c) = (0,c) := by
  apply Prod.ext
  · funext k
    change (Pi.single i c : E (d+1)) (i.succAbove k) = 0
    simp only [Pi.single_eq_of_ne (Fin.succAbove_ne i k)]
  · change (Pi.single i c : E (d+1)) i = c
    simp only [Pi.single_eq_same]

theorem split_parameter (j : Fin d) (c : ℂ) :
    split i (Pi.single (i.succAbove j) c) = (Pi.single j c,0) := by
  apply Prod.ext
  · funext k
    change (Pi.single (i.succAbove j) c : E (d+1)) (i.succAbove k) = (Pi.single j c : E d) k
    by_cases h : k = j
    · subst k
      simp only [Pi.single_eq_same]
    · have hn : i.succAbove k ≠ i.succAbove j := fun e => h (Fin.succAbove_right_injective e)
      simp only [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne h]
  · change (Pi.single (i.succAbove j) c : E (d+1)) i = 0
    simp only [Pi.single_eq_of_ne (Fin.succAbove_ne i j).symm]

private theorem derivative_transform {f : E (d+1) → ℂ} {z : E (d+1)}
    (hf : DifferentiableAt ℂ f z) (u : E d × ℂ) :
    applyAt (f ∘ (split i).symm) u (split i z) = applyAt f ((split i).symm u) z := by
  let e := split i
  let L := e.symm.toContinuousLinearMap
  have hF : HasFDerivAt f (fderiv ℂ f z) (e.symm (e z)) := by
    rw [e.symm_apply_apply]
    exact hf.hasFDerivAt
  have hL : HasFDerivAt (fun x => e.symm x) L (e z) := L.hasFDerivAt
  have h := hF.comp (e z) hL
  exact congrArg (fun M : E d × ℂ →L[ℂ] ℂ => M u) h.fderiv

theorem derivative_normal {f : E (d+1) → ℂ} {z : E (d+1)}
    (hf : DifferentiableAt ℂ f z) :
    applyAt (f ∘ (split i).symm) (0,1) (split i z) = applyAt f (Pi.single i 1) z := by
  rw [derivative_transform i hf]
  rw [← split_normal i 1, (split i).symm_apply_apply]

theorem derivative_parameter {f : E (d+1) → ℂ} {z : E (d+1)}
    (hf : DifferentiableAt ℂ f z) (j : Fin d) :
    applyAt (f ∘ (split i).symm) (Pi.single j 1,0) (split i z) =
      applyAt f (Pi.single (i.succAbove j) 1) z := by
  rw [derivative_transform i hf]
  rw [← split_parameter i j 1, (split i).symm_apply_apply]

#print axioms image_pi
#print axioms derivative_normal
#print axioms derivative_parameter

end CodexAIGC.CoordinateSplitDomain
