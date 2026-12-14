import CodexAIGCSl2AmbientPrimitiveDecomposition

/-! The primitive decomposition uses the actual powers of L on ambient vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

@[simp] theorem restrictedImageEquiv_coe {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (P : Submodule ℝ A)
    (hi : Function.Injective (f.comp P.subtype)) (v : P) :
    (restrictedImageEquiv f P hi v : B)=f v := rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

@[simp] theorem positiveBlockPrimitiveEquiv_coe (m : ℕ)
    (v : primitiveSpace (V := positivePrimitiveBlock (V := V) m) lambda) :
    (positiveBlockPrimitiveEquiv m v : V)=((v:positivePrimitiveBlock (V := V) m):V) := rfl

theorem positiveBlockPrimitiveEquiv_symm_coe (m : ℕ)
    (v : bookPrimitiveWeightSpace (V := V) m) :
    (((positiveBlockPrimitiveEquiv m).symm v : positivePrimitiveBlock (V := V) m):V)=(v:V) := by
  have h := congrArg (fun x : bookPrimitiveWeightSpace (V := V) m => (x:V))
    ((positiveBlockPrimitiveEquiv m).apply_symm_apply v)
  simpa only [positiveBlockPrimitiveEquiv_coe] using h

theorem positiveBlockPrimitiveLayerEquiv_coe (m : ℕ) (j : Fin (m+1))
    (v : bookPrimitiveWeightSpace (V := V) m) :
    (((positiveBlockPrimitiveLayerEquiv m j v : positivePrimitiveBlock (V := V) m):V))=
      ((raising ell)^j.val) (v:V) := by
  let A := positivePrimitiveBlock (V := V) m
  let x := (positiveBlockPrimitiveEquiv m).symm v
  have hpow : ∀ n : ℕ,(((raising (V := A) ell)^n) (x:A):V)=
      ((raising ell)^n) (v:V) := by
    intro n
    induction n with
    | zero => simpa using positiveBlockPrimitiveEquiv_symm_coe m v
    | succ n ih =>
      simp only [pow_succ',Module.End.mul_apply]
      change raising ell (((raising (V := A) ell)^n) (x:A):V)=raising ell (((raising ell)^n) (v:V))
      exact congrArg (raising ell) ih
  change (((restrictedImageEquiv ((raising (V := A) ell)^j.val)
    (primitiveSpace (V := A) lambda) _ x : A):V))=_
  rw [restrictedImageEquiv_coe]
  exact hpow j.val

end CodexAIGC.MixedHodge.Sl2Lefschetz

