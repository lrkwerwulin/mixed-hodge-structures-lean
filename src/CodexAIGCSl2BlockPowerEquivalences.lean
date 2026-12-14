import CodexAIGCSl2BlockWeightSpaces
import CodexAIGCSl2PrimitivePowerImages

/-! Actual powers of L give the symmetric weight equivalences in each block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
theorem submodule_cast_equiv_apply {A : Type*} [AddCommGroup A] [Module ℝ A]
    (P Q P' Q' : Submodule ℝ A) (e : P ≃ₗ[ℝ] Q) (hp : P'=P) (hq : Q=Q')
    (f : Module.End ℝ A) (he : ∀ v : P,(e v:A)=f v) (v : P') :
    (((LinearEquiv.ofEq P' P hp).trans
      (e.trans (LinearEquiv.ofEq Q Q' hq))) v : A)=f v := by
  simp only [LinearEquiv.trans_apply,LinearEquiv.coe_ofEq_apply]
  rw [he,LinearEquiv.coe_ofEq_apply]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def bookBlockWeightPowerEquiv (r : ℕ) (n : ℕ∞) (j s : ℕ)
    (hj : j≤r) (hs : j+s≤r) :
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace
      (-(r:ℝ)+2*(j:ℝ)) ≃ₗ[ℝ]
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace
      (-(r:ℝ)+2*((j+s:ℕ):ℝ)) := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue r) n
  have hp : bookPrimitiveCartan (V := A)=(r:ℝ) • 1 :=
    book_primitiveCartan_eq_smul_of_unique_primitive_weight (r:ℝ)
      (fun {_ _} P => book_casimir_block_primitive_weight r n P)
  exact (LinearEquiv.ofEq _ _
    (book_casimirBlock_weight_eq_primitiveLayer (V := V) r n ⟨j,by omega⟩)).trans
    ((powerImageEquiv (raising (V := A) ell) (primitiveSpace lambda) j s
      (book_primitive_raising_injective r (j+s) hs hp)).trans
        (LinearEquiv.ofEq _ _
          (book_casimirBlock_weight_eq_primitiveLayer (V := V) r n ⟨j+s,by omega⟩).symm))

@[simp] theorem bookBlockWeightPowerEquiv_coe (r : ℕ) (n : ℕ∞) (j s : ℕ)
    (hj : j≤r) (hs : j+s≤r)
    (v : (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace
      (-(r:ℝ)+2*(j:ℝ))) :
    (bookBlockWeightPowerEquiv r n j s hj hs v :
      bookCasimirBlock (V := V) (casimirEigenvalue r) n)=
      ((raising (V := bookCasimirBlock (V := V) (casimirEigenvalue r) n) ell)^s) v := rfl

def bookBlockLefschetzEquiv (m j : ℕ) (n : ℕ∞) :
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue (m+2*j)) n) b).eigenspace
      (-(m:ℝ)) ≃ₗ[ℝ]
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue (m+2*j)) n) b).eigenspace
      (m:ℝ) := by
  let B := LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue (m+2*j)) n) b
  have hneg : -((m+2*j:ℕ):ℝ)+2*(j:ℝ)=-(m:ℝ) := by push_cast; ring
  have hpos : -((m+2*j:ℕ):ℝ)+2*((j+m:ℕ):ℝ)=(m:ℝ) := by push_cast; ring
  exact (LinearEquiv.ofEq _ _ (congrArg B.eigenspace hneg).symm).trans
    ((bookBlockWeightPowerEquiv (V := V) (m+2*j) n j m (by omega) (by omega)).trans
      (LinearEquiv.ofEq _ _ (congrArg B.eigenspace hpos)))

@[simp] theorem bookBlockLefschetzEquiv_coe (m j : ℕ) (n : ℕ∞)
    (v : (LieModule.toEnd ℝ RealSl2
      (bookCasimirBlock (V := V) (casimirEigenvalue (m+2*j)) n) b).eigenspace (-(m:ℝ))) :
    (bookBlockLefschetzEquiv m j n v : bookCasimirBlock (V := V) (casimirEigenvalue (m+2*j)) n)=
      ((raising (V := bookCasimirBlock (V := V) (casimirEigenvalue (m+2*j)) n) ell)^m) v := by
  unfold bookBlockLefschetzEquiv
  apply submodule_cast_equiv_apply
  exact fun x => bookBlockWeightPowerEquiv_coe _ _ _ _ _ _ x

end CodexAIGC.MixedHodge.Sl2Lefschetz
