import CodexAIGCKahlerPrimitiveBasisExamples
import Mathlib.Algebra.BigOperators.Fin

/-! Prepared explicit disjoint holomorphic/antiholomorphic wedge indices
for the source Example 1.29, with exact Hodge count. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def primitiveExampleEmbedding (p q : ℕ) (hpq : p+q≤n) :
    @OrderEmbedding (Fin (p+q)) (Fin n × Fin 2) inferInstance
      (pairedFrameIndexLinearOrder n).toLE :=
  @OrderEmbedding.ofStrictMono (Fin (p+q)) (Fin n × Fin 2) inferInstance
    (pairedFrameIndexLinearOrder n).toPreorder (fun i => (Fin.castLE hpq i,if i.val<p then 0 else 1))
    (by
      intro i j hij
      change Prod.Lex (fun a b : Fin n => a < b) (fun a b : Fin 2 => a < b) _ _
      exact Prod.Lex.left _ _ (show Fin.castLE hpq i < Fin.castLE hpq j from hij))

def primitiveExampleIndex (p q : ℕ) (hpq : p+q≤n) :
    Set.powersetCard (Fin n × Fin 2) (p+q) :=
  Set.powersetCard.ofFinEmbEquiv (primitiveExampleEmbedding p q hpq)

theorem primitiveExample_first_injective (p q : ℕ) (hpq : p+q≤n) :
    Function.Injective (fun i : Fin (p+q) =>
      (Set.powersetCard.ofFinEmbEquiv.symm (primitiveExampleIndex p q hpq) i).1) := by
  simp only [primitiveExampleIndex,Equiv.symm_apply_apply,primitiveExampleEmbedding]
  intro i j hij
  change Fin.castLE hpq i = Fin.castLE hpq j at hij
  exact Fin.ext (congrArg (fun z : Fin n => z.val) hij)

theorem holomorphic_indicator_sum (p q : ℕ) :
    (∑ i : Fin (p+q),if i.val<p then (1:ℤ) else 0)=(p:ℤ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show p+1+q=(p+q)+1 by omega,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.zero_lt_succ,ite_true,
      Nat.add_lt_add_iff_right,ih,Nat.cast_add,Nat.cast_one,add_comm]

theorem primitiveExample_hodge_count (p q : ℕ) (hpq : p+q≤n) :
    frameExteriorHodgeIndex (p+q) (primitiveExampleIndex p q hpq)=(p:ℤ) := by
  simp only [frameExteriorHodgeIndex,primitiveExampleIndex,Equiv.symm_apply_apply,
    primitiveExampleEmbedding]
  change (∑ i : Fin (p+q),
    if (if i.val<p then (0 : Fin 2) else 1)=0 then (1 : ℤ) else 0)=(p : ℤ)
  have he : (fun i : Fin (p+q) =>
      if (if i.val<p then (0:Fin 2) else 1)=0 then (1:ℤ) else 0)=
    (fun i => if i.val<p then (1:ℤ) else 0) := by
    funext i
    by_cases hi : i.val < p
    · simp only [hi,ite_true]
    · simp only [hi,ite_false]
      norm_num
  rw [he]
  exact holomorphic_indicator_sum p q

end CodexAIGC.MixedHodge.KahlerCovectorOperators





