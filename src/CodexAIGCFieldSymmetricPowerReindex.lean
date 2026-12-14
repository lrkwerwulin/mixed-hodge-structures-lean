import CodexAIGCFieldSymmetricGradedHodgeAlgebra

/-! Genuine symmetric-quotient reindexing and block interchange. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge.FieldSymmetricPower
variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

def reindex {n m : ℕ} (e : Fin n ≃ Fin m) :
    SymmetricPower K (Fin n) V →ₗ[K] SymmetricPower K (Fin m) V :=
  lift n ((SymmetricPower.mk K (Fin m) V).comp
    (PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap) (by
      intro p v
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,PiTensorProduct.reindex_tprod]
      change SymmetricPower.tprod K (fun j => v (e.symm j)) =
        SymmetricPower.tprod K (fun j => v (p (e.symm j)))
      have h := SymmetricPower.tprod_equiv (R := K)
        (e.symm.trans (p.trans e)) (fun j => v (e.symm j))
      simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using h.symm)

@[simp] theorem reindex_mk {n m : ℕ} (e : Fin n ≃ Fin m) (x : TensorPower K n V) :
    reindex e (SymmetricPower.mk K (Fin n) V x) =
      SymmetricPower.mk K (Fin m) V (PiTensorProduct.reindex K (fun _ : Fin n => V) e x) := rfl

@[simp] theorem reindex_tprod {n m : ℕ} (e : Fin n ≃ Fin m) (v : Fin n → V) :
    reindex e (SymmetricPower.tprod K v) = SymmetricPower.tprod K (fun j => v (e.symm j)) := by
  change reindex e (SymmetricPower.mk K (Fin n) V (PiTensorProduct.tprod K v)) = _
  rw [reindex_mk,PiTensorProduct.reindex_tprod]
  rfl

theorem reindex_eq {n m : ℕ} (e f : Fin n ≃ Fin m) :
    reindex (K := K) (V := V) e = reindex f := by
  have h : (reindex (K := K) (V := V) e).comp (SymmetricPower.mk K (Fin n) V) =
      (reindex f).comp (SymmetricPower.mk K (Fin n) V) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,reindex_mk,
      PiTensorProduct.reindex_tprod]
    change SymmetricPower.tprod K (fun j => v (e.symm j)) =
      SymmetricPower.tprod K (fun j => v (f.symm j))
    have hp := SymmetricPower.tprod_equiv (R := K) (e.symm.trans f) (fun j => v (f.symm j))
    have he : (fun j => v (f.symm ((e.symm.trans f) j))) =
        (fun j => v (e.symm j)) := by
      funext j
      exact congrArg v (f.symm_apply_apply (e.symm j))
    change SymmetricPower.tprod K (fun j => v (f.symm ((e.symm.trans f) j))) =
      SymmetricPower.tprod K (fun j => v (f.symm j)) at hp
    rw [he] at hp
    exact hp
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V) x
  exact LinearMap.congr_fun h y

@[simp] theorem reindex_refl (n : ℕ) :
    reindex (K := K) (V := V) (Equiv.refl (Fin n)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V) x
  simp only [reindex_mk,PiTensorProduct.reindex_refl,LinearEquiv.refl_apply,LinearMap.id_apply]

theorem sigma_reindex_cast {n m : ℕ} (h : n=m) (x : SymmetricPower K (Fin n) V) :
    (GradedMonoid.mk n x : GradedMonoid (fun j => SymmetricPower K (Fin j) V)) =
      GradedMonoid.mk m (reindex (finCongr h) x) := by
  subst m
  simp only [finCongr_refl,reindex_refl,LinearMap.id_apply]

theorem multiplication_block_interchange (n m : ℕ) :
    (reindex (finAddFlip : Fin (n+m) ≃ Fin (m+n))).comp
      (multiplication (K := K) (V := V) n m) =
      (multiplication m n).comp
        (TensorProduct.comm K (SymmetricPower K (Fin n) V)
          (SymmetricPower K (Fin m) V)).toLinearMap := by
  have h : ((reindex (finAddFlip : Fin (n+m) ≃ Fin (m+n))).comp
      (multiplication (K := K) (V := V) n m)).comp
      (TensorProduct.map (SymmetricPower.mk K (Fin n) V) (SymmetricPower.mk K (Fin m) V)) =
      ((multiplication m n).comp
        (TensorProduct.comm K (SymmetricPower K (Fin n) V)
          (SymmetricPower K (Fin m) V)).toLinearMap).comp
        (TensorProduct.map (SymmetricPower.mk K (Fin n) V) (SymmetricPower.mk K (Fin m) V)) := by
    apply TensorProduct.ext
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,TensorProduct.mk_apply,
      LinearMap.compr₂ₛₗ_apply,TensorProduct.map_tmul,LinearEquiv.coe_coe,
      TensorProduct.comm_tmul,multiplication_mk,rawMultiplication_tprod]
    rw [reindex_tprod]
    congr 1
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [finAddFlip]
  apply TensorProduct.ext'
  intro x y
  obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V) x
  obtain ⟨w,rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin m) V) y
  exact LinearMap.congr_fun h (v ⊗ₜ[K] w)

end CodexAIGC.MixedHodge.FieldSymmetricPower
