import CodexAIGCPetersSteenbrinkCh03Complete

/-! The kernel statement and the nonsurjective difference map in the
unnumbered argument preceding 3.37. The cone models derived Hom;
the printed unconditional surjectivity assertion is not assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Absolute
open CategoryTheory
open CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

/-- In the coefficient basis of Z(1), W0=Q and F0=0. -/
def tateOneDifference : (ℤ × ℚ) →+ (ℚ × ℂ) where
  toFun x := ((x.1 : ℚ)-x.2, (x.2 : ℂ))
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

theorem p3_37_difference_not_surjective : ¬ Function.Surjective tateOneDifference := by
  intro hs
  obtain ⟨x,hx⟩ := hs (0,Complex.I)
  have hi := congrArg (fun z : ℚ × ℂ => z.2.im) hx
  norm_num [tateOneDifference] at hi

theorem p3_37_difference_kernel : tateOneDifference.ker = ⊥ := by
  ext x
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
  constructor
  · intro hx
    have hb := congrArg Prod.snd hx
    change (x.2 : ℂ) = 0 at hb
    have hq : x.2 = 0 := by
      exact_mod_cast hb
    have ha := congrArg Prod.fst hx
    have hz : x.1 = 0 := by
      have h : (x.1 : ℚ) = 0 := by simpa [tateOneDifference,hq] using ha
      exact_mod_cast h
    exact Prod.ext hz hq
  · rintro rfl
    exact map_zero _

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def degreeZeroHodgeVectors (A : MHSCat.{0} R) : AddSubgroup A.carrier where
  carrier := {x | (1 ⊗ₜ[R] x : CanonicalRationalization.Carrier R ⊗[R] A.carrier) ∈
      A.hodge.weight.step 0 ∧ (1 ⊗ₜ[R] x : ℂ ⊗[R] A.carrier) ∈ A.hodge.hodge.step 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (1 ⊗ₜ[R] (x+y) : CanonicalRationalization.Carrier R ⊗[R] A.carrier) ∈ _ ∧
      (1 ⊗ₜ[R] (x+y) : ℂ ⊗[R] A.carrier) ∈ _
    simp only [TensorProduct.tmul_add]
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  neg_mem' := by
    intro x hx
    change (1 ⊗ₜ[R] (-x) : CanonicalRationalization.Carrier R ⊗[R] A.carrier) ∈ _ ∧
      (1 ⊗ₜ[R] (-x) : ℂ ⊗[R] A.carrier) ∈ _
    rw [TensorProduct.tmul_neg, TensorProduct.tmul_neg]
    exact ⟨Submodule.neg_mem _ hx.1, Submodule.neg_mem _ hx.2⟩

/-- Underived Hodge classes are the actual W0/F0-compatible
integral elements. No vanishing of the cokernel is imposed. -/
theorem p3_37_underived_Hom (U : TateZeroObject R) (A : MHSCat.{0} R) :
    ∃! e : (U.object ⟶ A) ≃+ degreeZeroHodgeVectors R A,
      ∀ f, (e f).val = f.linear (U.basis.symm 1) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Absolute
