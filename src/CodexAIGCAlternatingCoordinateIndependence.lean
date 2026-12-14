import CodexAIGCAlternatingCoordinateExpansion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.AlternatingCoordinateIndependence
open AlternatingCoordinateExpansion Module

theorem basis_tuple {d p : ℕ} (s : Index d p) :
    exteriorPower.ιMulti ℂ p (fun i => Pi.single (enumerate s i) 1) = basis d p s := by
  dsimp only [basis]
  rw [exteriorPower.basis_apply,exteriorPower.ιMulti_family]
  apply congrArg (exteriorPower.ιMulti ℂ p)
  funext i
  exact (Pi.basisFun_apply ℂ (Fin d) (enumerate s i)).symm

theorem determinant_basis {d p : ℕ} (s t : Index d p) :
    determinant s (fun i => Pi.single (enumerate t i) 1) = if s=t then 1 else 0 := by
  classical
  rw [← repr_ιMulti,basis_tuple,Basis.repr_self,Finsupp.single_apply]
  by_cases h : s=t <;> simp [h,eq_comm]

theorem coefficient_eq {d p : ℕ} (a : (E d) [⋀^Fin p]→ₗ[ℂ] ℂ) (f : Index d p → ℂ)
    (hf : ∀ v, a v = ∑ s : Index d p, f s * determinant s v) (s : Index d p) :
    coefficient a s = f s := by
  classical
  have he := hf (fun i => Pi.single (enumerate s i) 1)
  simpa [determinant_basis,coefficient] using he

theorem unique {d p : ℕ} (a : (E d) [⋀^Fin p]→ₗ[ℂ] ℂ) (f g : Index d p → ℂ)
    (hf : ∀ v, a v = ∑ s : Index d p, f s * determinant s v)
    (hg : ∀ v, a v = ∑ s : Index d p, g s * determinant s v) : f=g := by
  funext s
  exact (coefficient_eq a f hf s).symm.trans (coefficient_eq a g hg s)

theorem weighted_determinant {d p : ℕ} (w : Fin d → ℂ) (s : Index d p)
    (v : Fin p → E d) :
    Matrix.det (fun i j => w (enumerate s i) * v j (enumerate s i)) =
      (∏ i, w (enumerate s i)) * determinant s v :=
  Matrix.det_mul_column (fun i => w (enumerate s i)) (fun i j => v j (enumerate s i))

theorem weighted_unique {d p : ℕ} (f g w : Index d p → ℂ)
    (hw : ∀ s, w s ≠ 0)
    (h : ∀ v : Fin p → E d,
      (∑ s : Index d p, f s * w s * determinant s v) =
        ∑ s : Index d p, g s * w s * determinant s v) : f=g := by
  classical
  funext s
  have he := h (fun i => Pi.single (enumerate s i) 1)
  have hfg : f s * w s = g s * w s := by simpa [determinant_basis] using he
  exact mul_right_cancel₀ (hw s) hfg

end CodexAIGC.AlternatingCoordinateIndependence
