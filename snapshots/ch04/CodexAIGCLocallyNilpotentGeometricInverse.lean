import CodexAIGCGeneratorEventualSubspace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! A pointwise locally nilpotent linear operator has a genuinely invertible
identity-minus-operator. The inverse exists by finite geometric sums. -/
noncomputable section
open scoped BigOperators
namespace CodexAIGC.MixedHodge.LocalNilpotentInverse
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
open GeneratorEventualSubspace

def geometricSum (T : V →ₗ[R] V) : ℕ → V → V
  | 0, _ => 0
  | n+1, x => geometricSum T n x + iterate T n x

lemma geometricSum_telescope (T : V →ₗ[R] V) (n : ℕ) (x : V) :
    geometricSum T n x - T (geometricSum T n x) = x - iterate T n x := by
  induction n with
  | zero => simp only [geometricSum,map_zero,sub_self,iterate,LinearMap.id_apply]
  | succ n ih =>
    simp only [geometricSum,map_add,iterate,LinearMap.comp_apply]
    calc
      _ = (geometricSum T n x - T (geometricSum T n x)) +
          iterate T n x - T (iterate T n x) := by abel
      _ = (x - iterate T n x) + iterate T n x - T (iterate T n x) := by rw [ih]
      _ = x - T (iterate T n x) := by abel

lemma identity_sub_bijective (T : V →ₗ[R] V)
    (hnil : ∀ x : V, ∃ n : ℕ, iterate T n x = 0) :
    Function.Bijective ((LinearMap.id : V →ₗ[R] V) - T) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    change x - T x = 0 at hx
    have hTx : T x = x := (sub_eq_zero.mp hx).symm
    have hfix : ∀ n : ℕ, iterate T n x = x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => change T (iterate T n x) = x; rw [ih,hTx]
    obtain ⟨n,hn⟩ := hnil x
    change x = 0
    exact (hfix n).symm.trans hn
  · intro x
    obtain ⟨n,hn⟩ := hnil x
    refine ⟨geometricSum T n x,?_⟩
    change geometricSum T n x - T (geometricSum T n x) = x
    rw [geometricSum_telescope,hn,sub_zero]

end CodexAIGC.MixedHodge.LocalNilpotentInverse

