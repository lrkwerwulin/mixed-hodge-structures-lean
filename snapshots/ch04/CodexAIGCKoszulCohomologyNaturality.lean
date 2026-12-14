import CodexAIGCKoszulInteriorHomology

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N M' N' : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N']

open SymmetricExteriorDifferential

abbrev Term (A B : Type u) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (a q : ℕ) :=
  SymmetricPower ℚ (Fin a) A ⊗[ℚ] (⋀[ℚ]^q B)

def kernelMap (f : M →ₗ[ℚ] N) (f' : M' →ₗ[ℚ] N') (r : M →ₗ[ℚ] M')
    (s : N →ₗ[ℚ] N') (comm : s.comp f = f'.comp r) : f.ker →ₗ[ℚ] f'.ker :=
  (r.comp f.ker.subtype).codRestrict f'.ker (fun x => by
    change f' (r x.val) = 0
    have h : s (f x.val) = f' (r x.val) := LinearMap.congr_fun comm x.val
    rw [← h, LinearMap.mem_ker.mp x.property, map_zero])

/-- A pure generator with all symmetric factors in the kernel is a boundary
as soon as one exterior factor is in the image. -/
theorem pure_mem_range (f : M →ₗ[ℚ] N) (a q : ℕ)
    (v : Fin a → f.ker) (w : Fin (q+1) → N) (j : Fin (q+1)) (hw : w j ∈ f.range) :
    SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w ∈
      (d f a q).range := by
  obtain ⟨x, hx⟩ := hw
  let y := j.removeNth w
  let z := SymmetricPower.tprod ℚ (Fin.cons x (fun i => (v i).val)) ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ q y
  have hd : d f a q z =
      SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ (q+1) (Fin.cons (f x) y) := by
    rw [show z = _ from rfl, d_pure, Fin.sum_univ_succ]
    simp only [← Fin.removeNth_apply, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero]
    rw [add_eq_left]
    apply Finset.sum_eq_zero
    intro i _
    have hv : f (v i).val = 0 := LinearMap.mem_ker.mp (v i).property
    have hz : exteriorPower.ιMulti ℚ (q+1) (Fin.cons (0 : N) y) = 0 :=
      (exteriorPower.ιMulti ℚ (q+1)).map_coord_zero 0 rfl
    rw [Fin.cons_succ, hv, hz, TensorProduct.tmul_zero]
  have hAlt := (exteriorPower.ιMulti ℚ (q+1)).map_insertNth j (w j) (j.removeNth w)
  rw [Fin.insertNth_self_removeNth] at hAlt
  change exteriorPower.ιMulti ℚ (q+1) w =
    (-1 : ℤ) ^ (j : ℕ) • exteriorPower.ιMulti ℚ (q+1) (Fin.cons (w j) y) at hAlt
  refine ⟨((-1 : ℤ) ^ (j : ℕ)) • z, ?_⟩
  rw [map_zsmul, hd, hx]
  let L : (⋀[ℚ]^(q+1) N) →ₗ[ℚ] SymmetricPower ℚ (Fin a) M ⊗[ℚ] (⋀[ℚ]^(q+1) N) :=
    TensorProduct.mk ℚ _ _ (SymmetricPower.tprod ℚ (fun i => (v i).val))
  change ((-1 : ℤ) ^ (j : ℕ)) • L (exteriorPower.ιMulti ℚ (q+1) (Fin.cons (w j) y)) =
    L (exteriorPower.ιMulti ℚ (q+1) w)
  rw [← map_zsmul, ← hAlt]

/-- The class of a pure tensor with kernel symmetric factors depends only on
the classes of the exterior factors in the cokernel. -/
theorem pure_mkQ_eq (f : M →ₗ[ℚ] N) (a q : ℕ)
    (v : Fin a → f.ker) (w w' : Fin (q+1) → N)
    (h : ∀ i, f.range.mkQ (w i) = f.range.mkQ (w' i)) :
    (d f a q).range.mkQ
        (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w) =
      (d f a q).range.mkQ
        (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w') := by
  classical
  let S := (d f a q).range
  let A := (S.mkQ.comp (TensorProduct.mk ℚ _ _ (SymmetricPower.tprod ℚ
    (fun i => (v i).val)))).compAlternatingMap (exteriorPower.ιMulti ℚ (q+1))
  change A w = A w'
  let t := w - w'
  have ht (i : Fin (q+1)) : t i ∈ f.range := by
    rw [← f.range.ker_mkQ, LinearMap.mem_ker]
    change f.range.mkQ (w i - w' i) = 0
    rw [map_sub, h i, sub_self]
  have hw : w = t + w' := by funext i; exact (sub_add_cancel _ _).symm
  rw [hw]
  change A.toMultilinearMap (t + w') = A w'
  rw [A.toMultilinearMap.map_add_univ]
  refine (Finset.sum_eq_single (∅ : Finset (Fin (q+1))) ?_ (by simp)).trans ?_
  · intro s _ hs
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hmem : (s.piecewise t w') i ∈ f.range := (s.piecewise_eq_of_mem t w' hi) ▸ ht i
    change S.mkQ
      (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ (q+1) (s.piecewise t w')) = 0
    exact LinearMap.mem_ker.mp (S.ker_mkQ.symm ▸ pure_mem_range f a q v _ i hmem)
  · simp

#print axioms pure_mem_range
#print axioms pure_mkQ_eq

end CodexAIGC.KoszulCohomologyNaturality

