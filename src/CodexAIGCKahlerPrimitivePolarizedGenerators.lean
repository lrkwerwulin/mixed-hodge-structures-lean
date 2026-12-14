import CodexAIGCExteriorContractionPrimitiveGenerators
import CodexAIGCKahlerComplexTypeLowering

/-! Prepared source Example 1.29 in an actual polarized unitary coframe:
wedges using at most one covector from each conjugate pair are primitive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem polarized_pair_coords_annihilate (b : PairedFrame n M) (a : Fin n) (k : ℕ)
    (v : Fin k → Fin n × Fin 2) (hv : Function.Injective (fun i => (v i).1)) :
    (∀i,(polarizedFrameBasis b).coord (a,0) (polarizedFrameBasis b (v i))=0) ∨
    (∀i,(polarizedFrameBasis b).coord (a,1) (polarizedFrameBasis b (v i))=0) := by
  by_cases h0 : ∃i,v i=(a,0)
  · right
    obtain ⟨i,hi⟩ := h0
    intro j
    have hne : v j≠(a,1) := by
      intro hj
      have hfirst : (v i).1=(v j).1 := by rw [hi,hj]
      have hij := hv hfirst
      have hvi1 : v i=(a,1) := by rw [hij]; exact hj
      have hboth : (a,(0 : Fin 2))=(a,(1 : Fin 2)) := hi.symm.trans hvi1
      have h01 := congrArg Prod.snd hboth
      norm_num at h01
    change (polarizedFrameBasis b).repr (polarizedFrameBasis b (v j)) (a,1)=0
    rw [Module.Basis.repr_self_apply,if_neg hne]
  · left
    intro i
    have hne : v i≠(a,0) := fun hi => h0 ⟨i,hi⟩
    change (polarizedFrameBasis b).repr (polarizedFrameBasis b (v i)) (a,0)=0
    rw [Module.Basis.repr_self_apply,if_neg hne]

theorem polarized_wedge_primitive (b : PairedFrame n M) (k : ℕ)
    (v : Fin k → Fin n × Fin 2) (hv : Function.Injective (fun i => (v i).1)) :
    complexFrameLowering b
      (ExteriorAlgebra.ιMulti ℂ k (fun i => polarizedFrameBasis b (v i)))=0 := by
  rw [complexFrameLowering,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  change (2*Complex.I) •
    (FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,1))
      (FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,0))
        (ExteriorAlgebra.ιMulti ℂ k (fun i => polarizedFrameBasis b (v i)))))=0
  rw [FieldExteriorContraction.pair_contraction_ιMulti_zero _ _ k _
    (polarized_pair_coords_annihilate b a k v hv),smul_zero]

end CodexAIGC.MixedHodge.KahlerCovectorOperators


