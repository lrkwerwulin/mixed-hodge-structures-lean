import CodexAIGCFieldTensorPowers

/-! Canonical native complexification, conjugation and permutation dictionaries
for actual tensor powers over a real coefficient field. Prepared for compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge.FieldTensorPowers
open FieldComplexification FieldTensor
variable {V : Type*}

theorem append_last (n : ℕ) (f : Fin (n+1) → V) :
    Fin.append (fun i : Fin n => f (Fin.castAdd 1 i))
      (fun _ : Fin 1 => f (Fin.last n)) = f := by
  have hr : (fun j : Fin 1 => f (Fin.natAdd n j)) =
      (fun _ : Fin 1 => f (Fin.last n)) := by
    funext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [← hr]
  exact Fin.append_castAdd_natAdd

private theorem singleton_symm_tprod {S M : Type*} [CommSemiring S]
    [AddCommMonoid M] [Module S M] (v : M) :
    (PiTensorProduct.subsingletonEquiv (R := S) (s := fun _ : Fin 1 => M) 0).symm v =
      PiTensorProduct.tprod S (fun _ : Fin 1 => v) := by
  apply (PiTensorProduct.subsingletonEquiv (R := S) (s := fun _ : Fin 1 => M) 0).injective
  simp

variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
/-- The genuine real-field-to-complex tensor-power equivalence on pure tensor generators. -/
theorem complexEquiv_tprod (n : ℕ) (z : ℂ) (f : Fin n → V) :
    complexEquiv n (z ⊗ₜ[K] PiTensorProduct.tprod K f) =
      z • PiTensorProduct.tprod ℂ (fun i => (1 : ℂ) ⊗ₜ[K] f i) := by
  induction n with
  | zero =>
    simp [complexEquiv,PiTensorProduct.isEmptyEquiv,
      TensorProduct.AlgebraTensorModule.rid_tmul]
    congr 2
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have hf : PiTensorProduct.tprod K f = succEquiv n
        ((PiTensorProduct.tprod K (fun i : Fin n => f (Fin.castAdd 1 i))) ⊗ₜ[K] f (Fin.last n)) := by
      rw [succEquiv_tprod,append_last]
    rw [hf,complexEquiv_succ_tmul,ih,singleton_symm_tprod,
      ← TensorProduct.smul_tmul',map_smul]
    change z • TensorPower.mulEquiv
      ((PiTensorProduct.tprod ℂ (fun i : Fin n => (1 : ℂ) ⊗ₜ[K] f (Fin.castAdd 1 i))) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ (fun _ : Fin 1 => (1 : ℂ) ⊗ₜ[K] f (Fin.last n))) = _
    rw [← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
    exact congrArg (fun g => z • PiTensorProduct.tprod ℂ g)
      (append_last (V := Carrier (K := K) V) n (fun i => (1 : ℂ) ⊗ₜ[K] f i))

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
/-- Actual scalar extension of a permutation agrees with permutation of the complex factors. -/
theorem complexEquiv_reindex (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (complexEquiv (V := V) n).toLinearMap.comp
      ((PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ) =
    (PiTensorProduct.reindex ℂ (fun _ : Fin n => Carrier (K := K) V) e).toLinearMap.comp
      (complexEquiv n).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  let L : TensorPower K n V →ₗ[K] TensorPower ℂ n (Carrier (K := K) V) :=
    ((complexEquiv n).toLinearMap.restrictScalars K).comp
      (TensorProduct.mk K ℂ (TensorPower K n V) z)
  have hh : L.comp (PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap =
      ((PiTensorProduct.reindex ℂ (fun _ : Fin n => Carrier (K := K) V) e).toLinearMap.restrictScalars K).comp L := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp [L,PiTensorProduct.reindex_tprod,complexEquiv_tprod]
  exact LinearMap.congr_fun hh x
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
/-- Splitting a complex pure tensor into its actual final field tensor factor. -/
theorem complexEquiv_symm_append_tprod (n : ℕ)
    (f : Fin n → Carrier (K := K) V) (x : Carrier (K := K) V) :
    (complexEquiv (V := V) (n+1)).symm
      (PiTensorProduct.tprod ℂ (Fin.append f (fun _ : Fin 1 => x))) =
      ((succEquiv (V := V) n).toLinearMap.baseChange ℂ)
        (FieldTensor.tensorComplexificationEquiv.symm
          (((complexEquiv n).symm (PiTensorProduct.tprod ℂ f)) ⊗ₜ[ℂ] x)) := by
  apply (complexEquiv (V := V) (n+1)).injective
  simp only [LinearEquiv.apply_symm_apply]
  change PiTensorProduct.tprod ℂ (Fin.append f (fun _ : Fin 1 => x)) =
    complexEquiv (n+1)
      (((succEquiv (V := V) n).baseChange K ℂ)
        (FieldTensor.tensorComplexificationEquiv.symm
          (((complexEquiv n).symm (PiTensorProduct.tprod ℂ f)) ⊗ₜ[ℂ] x)))
  rw [complexEquiv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change PiTensorProduct.tprod ℂ (Fin.append f (fun _ : Fin 1 => x)) =
    TensorPower.mulEquiv
      ((TensorProduct.congr (LinearEquiv.refl ℂ (TensorPower ℂ n (Carrier (K := K) V)))
        (PiTensorProduct.subsingletonEquiv (R := ℂ)
          (s := fun _ : Fin 1 => Carrier (K := K) V) 0).symm)
        ((TensorProduct.congr (complexEquiv n) (LinearEquiv.refl ℂ (Carrier (K := K) V)))
          (FieldTensor.tensorComplexificationEquiv
            (FieldTensor.tensorComplexificationEquiv.symm
              (((complexEquiv n).symm (PiTensorProduct.tprod ℂ f)) ⊗ₜ[ℂ] x)))))
  simp only [LinearEquiv.apply_symm_apply,TensorProduct.congr_tmul,LinearEquiv.refl_apply,
    singleton_symm_tprod]
  exact (TensorPower.tprod_mul_tprod ℂ f (fun _ : Fin 1 => x)).symm
private theorem tensorComplexificationEquiv_symm_conjugation
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (t : Carrier (K := K) A ⊗[ℂ] Carrier (K := K) B) :
    FieldComplexification.conj (FieldTensor.tensorComplexificationEquiv.symm t) =
      FieldTensor.tensorComplexificationEquiv.symm (FieldTensor.tensorConjugation t) := by
  apply FieldTensor.tensorComplexificationEquiv.injective
  simp [FieldTensor.tensorComplexificationEquiv_conjugation]

/-- Conjugation of actual field tensor powers acts factorwise on complex tensor generators. -/
theorem complexEquiv_symm_conjugation_tprod (n : ℕ) (x : Fin n → Carrier (K := K) V) :
    FieldComplexification.conj ((complexEquiv n).symm (PiTensorProduct.tprod ℂ x)) =
      (complexEquiv n).symm (PiTensorProduct.tprod ℂ (fun i => FieldComplexification.conj (x i))) := by
  induction n with
  | zero =>
    have he (f : Fin 0 → Carrier (K := K) V) :
        (complexEquiv 0).symm (PiTensorProduct.tprod ℂ f) =
          (1 : ℂ) ⊗ₜ[K] PiTensorProduct.tprod K (Fin.elim0 : Fin 0 → V) := by
      apply (complexEquiv 0).injective
      rw [LinearEquiv.apply_symm_apply,complexEquiv_tprod]
      simp only [one_smul]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he,he]
    simp
  | succ n ih =>
    rw [← append_last (V := Carrier (K := K) V) n x,complexEquiv_symm_append_tprod,
      ← FieldComplexification.baseChange_conj,tensorComplexificationEquiv_symm_conjugation]
    simp only [FieldTensor.tensorConjugation,TensorProduct.congr_tmul]
    rw [ih]
    symm
    rw [append_last]
    rw [← append_last (V := Carrier (K := K) V) n (fun i => FieldComplexification.conj (x i)),
      complexEquiv_symm_append_tprod]
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexEquiv_symm_reindex (n : ℕ)
    (e : Equiv.Perm (Fin n)) (t : TensorPower ℂ n (Carrier (K := K) V)) :
    ((PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ)
      ((complexEquiv n).symm t) =
      (complexEquiv n).symm
        (PiTensorProduct.reindex ℂ (fun _ : Fin n => Carrier (K := K) V) e t) := by
  apply (complexEquiv n).injective
  have h := LinearMap.congr_fun (complexEquiv_reindex (V := V) n e)
    ((complexEquiv n).symm t)
  simpa only [LinearMap.comp_apply,LinearEquiv.apply_symm_apply,LinearEquiv.coe_coe] using h
end CodexAIGC.MixedHodge.FieldTensorPowers
