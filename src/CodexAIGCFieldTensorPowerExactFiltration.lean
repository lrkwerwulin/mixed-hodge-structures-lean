import CodexAIGCFieldTensorPowerFiltration

/-! Book II, Definition 2.3: the literal filtration convolution for positive
powers. The zeroth tensor power retains its scalar-unit filtration; an empty
exact-degree convolution is not the displayed formula for negative degrees.
Prepared proof, pending direct Lean validation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge

namespace PiTensorFamilies
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
theorem subspace_mono (n : ℕ) (P Q : Fin n → Submodule K M)
    (h : ∀ i, P i ≤ Q i) : subspace n P ≤ subspace n Q := by
  rintro y ⟨x,rfl⟩
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    apply Submodule.smul_mem
    refine ⟨PiTensorProduct.tprod K (fun i => (⟨(x i : M),h i (x i).property⟩ : Q i)), ?_⟩
    simp only [PiTensorProduct.mapIncl,PiTensorProduct.map_tprod]
    rfl
  | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
end PiTensorFamilies

namespace FieldPureHodgeStructure
open FieldComplexification FieldTensorPowers
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

def tensorPowerFiltrationSubspace (H : FieldPureHodgeStructure K V k) (n : ℕ)
    (r : Fin n → ℤ) : Submodule ℂ (Carrier (K := K) (TensorPower K n V)) :=
  (PiTensorFamilies.subspace n (fun i => H.hodge.step (r i))).map
    (complexEquiv n).symm.toLinearMap

theorem tensorPowerFiltrationSubspace_le (H : FieldPureHodgeStructure K V k)
    (n : ℕ) (r : Fin n → ℤ) :
    H.tensorPowerFiltrationSubspace n r ≤ (H.tensorPower n).hodge.step (∑ i,r i) := by
  rintro y ⟨x,⟨z,rfl⟩,rfl⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul,PiTensorProduct.mapIncl,PiTensorProduct.map_tprod]
    exact Submodule.smul_mem _ c
      (H.tensorPower_tprod_mem_hodge n r (fun i => (x i : Carrier (K := K) V))
        (fun i => (x i).property))
  | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy

theorem tensorPower_hodge_step_exact_convolution (H : FieldPureHodgeStructure K V k)
    (n : ℕ) (hn : 0 < n) (p : ℤ) :
    (H.tensorPower n).hodge.step p =
      ⨆ r : Fin n → ℤ, ⨆ (_ : (∑ i,r i)=p), H.tensorPowerFiltrationSubspace n r := by
  cases n with
  | zero => omega
  | succ n =>
    apply le_antisymm
    · rw [H.tensorPower_hodge_step]
      refine iSup_le fun r => iSup_le fun hr => ?_
      let s : Fin (n+1) → ℤ := Fin.cons (p-∑ i : Fin n,r i.succ) (fun i => r i.succ)
      have hs : (∑ i,s i)=p := by simp [s,Fin.sum_univ_succ]
      have hsr : ∀ i,s i ≤ r i := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hsum := hr
          rw [Fin.sum_univ_succ] at hsum
          simp only [s,Fin.cons_zero]
          omega
        · simp [s]
      refine le_trans ?_ (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
      apply Submodule.map_mono
      exact PiTensorFamilies.subspace_mono _ _ _ (fun i =>
        (H.component_le_step _ _).trans (H.hodge.antitone (hsr i)))
    · refine iSup_le fun r => iSup_le fun hr => ?_
      simpa only [hr] using H.tensorPowerFiltrationSubspace_le (n+1) r
end FieldPureHodgeStructure
end CodexAIGC.MixedHodge