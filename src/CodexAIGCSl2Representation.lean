import CodexAIGCSl2BookBasis

/-! The universal representation for the actual ordered matrix basis:
three elements satisfying the book's brackets determine one Lie homomorphism.
No faithfulness or nonzero image is required. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

theorem bookBasis_expansion (X : RealSl2) :
    X=X.val 1 0 • ell + X.val 0 1 • lambda + X.val 1 1 • b := by
  have ht : Matrix.trace X.val=0 := X.property
  have hsum : X.val 0 0+X.val 1 1=0 := by
    simpa [Matrix.trace,Fin.sum_univ_two] using ht
  have h00 : X.val 0 0 = -X.val 1 1 := by linarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ell,lambda,b,LieAlgebra.SpecialLinear.val_single,
      LieAlgebra.SpecialLinear.val_singleSubSingle,Matrix.single,h00]

variable {A : Type*} [LieRing A] [LieAlgebra ℝ A]

structure BookRelations (L Λ B : A) : Prop where
  ell_lambda : ⁅L,Λ⁆=B
  ell_b : ⁅L,B⁆=-(2 • L)
  lambda_b : ⁅Λ,B⁆=2 • Λ

def bookLinearMap (L Λ B : A) : RealSl2 →ₗ[ℝ] A where
  toFun X := X.val 1 0 • L + X.val 0 1 • Λ + X.val 1 1 • B
  map_add' := by
    intro X Y
    change (X.val 1 0+Y.val 1 0) • L + (X.val 0 1+Y.val 0 1) • Λ +
      (X.val 1 1+Y.val 1 1) • B = _
    simp only [add_smul]
    abel
  map_smul' := by
    intro c X
    change (c*X.val 1 0) • L + (c*X.val 0 1) • Λ + (c*X.val 1 1) • B = _
    simp only [mul_smul,smul_add,RingHom.id_apply]

@[simp] theorem bookLinearMap_ell (L Λ B : A) : bookLinearMap L Λ B ell=L := by
  simp [bookLinearMap,ell,LieAlgebra.SpecialLinear.val_single,Matrix.single]

@[simp] theorem bookLinearMap_lambda (L Λ B : A) : bookLinearMap L Λ B lambda=Λ := by
  simp [bookLinearMap,lambda,LieAlgebra.SpecialLinear.val_single,Matrix.single]

@[simp] theorem bookLinearMap_b (L Λ B : A) : bookLinearMap L Λ B b=B := by
  simp [bookLinearMap,b,LieAlgebra.SpecialLinear.val_singleSubSingle,Matrix.single]

namespace BookRelations
variable {L Λ B : A}

def toLieHom (T : BookRelations L Λ B) : RealSl2 →ₗ⁅ℝ⁆ A where
  __ := bookLinearMap L Λ B
  map_lie' := by
    intro X Y
    change bookLinearMap L Λ B ⁅X,Y⁆ = ⁅bookLinearMap L Λ B X,bookLinearMap L Λ B Y⁆
    have hlambdaEll : ⁅lambda,ell⁆=-b := bookBasis_triple.lie_e_f
    have hbL : ⁅b,ell⁆=2 • ell := by rw [← lie_skew,ell_b_commutator,neg_neg]
    have hbΛ : ⁅b,lambda⁆=-(2 • lambda) := by rw [← lie_skew,lambda_b_commutator]
    have hΛL : ⁅Λ,L⁆=-B := by rw [← lie_skew,T.ell_lambda]
    have hBL : ⁅B,L⁆=2 • L := by rw [← lie_skew,T.ell_b,neg_neg]
    have hBΛ : ⁅B,Λ⁆=-(2 • Λ) := by rw [← lie_skew,T.lambda_b]
    rw [bookBasis_expansion X,bookBasis_expansion Y]
    simp only [add_lie,lie_add,smul_lie,lie_smul,lie_self,ell_lambda_commutator,
      ell_b_commutator,lambda_b_commutator,hlambdaEll,hbL,hbΛ,
      map_add,map_smul,map_zero,map_neg,bookLinearMap_ell,bookLinearMap_lambda,
      bookLinearMap_b,T.ell_lambda,T.ell_b,T.lambda_b,hΛL,hBL,hBΛ,two_smul]

@[simp] theorem toLieHom_ell (T : BookRelations L Λ B) : T.toLieHom ell=L :=
  bookLinearMap_ell L Λ B

@[simp] theorem toLieHom_lambda (T : BookRelations L Λ B) : T.toLieHom lambda=Λ :=
  bookLinearMap_lambda L Λ B

@[simp] theorem toLieHom_b (T : BookRelations L Λ B) : T.toLieHom b=B :=
  bookLinearMap_b L Λ B

theorem toLieHom_unique (T : BookRelations L Λ B) (ρ : RealSl2 →ₗ⁅ℝ⁆ A)
    (hL : ρ ell=L) (hΛ : ρ lambda=Λ) (hB : ρ b=B) : ρ=T.toLieHom := by
  apply LieHom.ext
  intro X
  change ρ X=bookLinearMap L Λ B X
  calc
    ρ X=ρ (X.val 1 0 • ell + X.val 0 1 • lambda + X.val 1 1 • b) :=
      congrArg ρ (bookBasis_expansion X)
    _=X.val 1 0 • L+X.val 0 1 • Λ+X.val 1 1 • B := by simp [hL,hΛ,hB]
    _=bookLinearMap L Λ B X := rfl

theorem existsUnique_lieHom (T : BookRelations L Λ B) :
    ∃! ρ : RealSl2 →ₗ⁅ℝ⁆ A,ρ ell=L ∧ ρ lambda=Λ ∧ ρ b=B := by
  exact ⟨T.toLieHom,⟨T.toLieHom_ell,T.toLieHom_lambda,T.toLieHom_b⟩,
    fun ρ hρ => T.toLieHom_unique ρ hρ.1 hρ.2.1 hρ.2.2⟩

end BookRelations
end CodexAIGC.MixedHodge.Sl2Lefschetz
