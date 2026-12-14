import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! A nondegenerate lowering matrix has exactly its first basis line as kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem lowering_basis_kernel (m : ℕ) (b : Module.Basis (Fin (m+1)) ℝ V)
    (E : Module.End ℝ V) (c : Fin m → ℝ) (hc : ∀ i,c i≠0)
    (h0 : E (b 0)=0)
    (hs : ∀ i : Fin m,E (b ⟨i.val+1,by omega⟩)=c i • b ⟨i.val,by omega⟩) :
    LinearMap.ker E=Submodule.span ℝ {b 0} := by
  let a : Fin m → V := fun i => b ⟨i.val,by omega⟩
  have ha : LinearIndependent ℝ a := b.linearIndependent.comp
    (fun i : Fin m => (⟨i.val,by omega⟩ : Fin (m+1))) (by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun z : Fin (m+1) => z.val) hij)
  let v : Fin m → V := fun i => c i • a i
  have hv : LinearIndependent ℝ v := by
    have heq : (fun i => Units.mk0 (c i) (hc i)) • a = v := by
      funext i
      simp [v,Units.smul_def]
    rw [← heq]
    exact ha.units_smul (fun i => Units.mk0 (c i) (hc i))
  have hspan : Submodule.span ℝ (Set.range v)≤LinearMap.range E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨b ⟨i.val+1,by omega⟩,hs i⟩
  have hdimspan : Module.finrank ℝ (Submodule.span ℝ (Set.range v))=m := by
    simpa using Module.finrank_eq_card_basis (Module.Basis.span hv)
  have hr : m≤Module.finrank ℝ (LinearMap.range E) := by
    rw [← hdimspan]
    exact Submodule.finrank_mono hspan
  have hdim : Module.finrank ℝ V=m+1 := by
    simpa using Module.finrank_eq_card_basis b
  have hline : Submodule.span ℝ {b 0}≤LinearMap.ker E := by
    apply Submodule.span_le.mpr
    rintro z (rfl : z=b 0)
    exact h0
  have hdimline : Module.finrank ℝ (Submodule.span ℝ {b 0})=1 :=
    finrank_span_singleton (b.ne_zero 0)
  have hklo := Submodule.finrank_mono hline
  have hnull := LinearMap.finrank_range_add_finrank_ker E
  have hdimker : Module.finrank ℝ (LinearMap.ker E)=1 := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hline (by rw [hdimline,hdimker])).symm

end CodexAIGC.MixedHodge.Sl2Lefschetz
