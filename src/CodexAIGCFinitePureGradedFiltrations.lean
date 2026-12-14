import CodexAIGCFinitePureGradedCarrier
import Mathlib.Data.Fintype.Order

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat
open Complexification

def weightStep (X : FinitePureGradedCat.{u}) (n : ℤ) : Submodule ℚ (RationalCarrier X) where
  carrier := {x | ∀ k, n < k → x k = 0}
  zero_mem' := by change ∀ k, n < k → (0 : RationalCarrier X) k = 0; intros; rfl
  add_mem' := by intro x y hx hy k hk; exact by simp [hx k hk,hy k hk]
  smul_mem' := by intro a x hx k hk; exact by simp [hx k hk]

def weightFiltration (X : FinitePureGradedCat.{u}) : IncreasingFiltration ℚ (RationalCarrier X) where
  step := weightStep X
  monotone := by intro a b hab x hx k hk; exact hx k (lt_of_le_of_lt hab hk)
  bounded := by
    obtain ⟨a,ha⟩ := Finite.bddBelow_range (fun k : X.support => (k : ℤ))
    obtain ⟨b,hb⟩ := Finite.bddAbove_range (fun k : X.support => (k : ℤ))
    refine ⟨a-1,b,?_,?_⟩
    · apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      funext k
      by_cases hk : k ∈ X.support
      · exact hx k (by
          have h := ha (Set.mem_range_self (⟨k,hk⟩ : X.support))
          change a ≤ k at h
          omega)
      · haveI := X.outside_zero k hk
        exact Subsingleton.elim _ _
    · apply eq_top_iff.mpr
      intro x _ k hk
      have hn : k ∉ X.support := by
        intro hs
        have h := hb (Set.mem_range_self (⟨k,hs⟩ : X.support))
        change k ≤ b at h
        omega
      haveI := X.outside_zero k hn
      exact Subsingleton.elim _ _

def hodgeStep (X : FinitePureGradedCat.{u}) (p : ℤ) : Submodule ℂ (Carrier (RationalCarrier X)) :=
  ⨅ k : ℤ, ((X.piece k).hodge.hodge.step p).comap ((carrierEvaluation X k).baseChange ℂ)

def hodgeFiltration (X : FinitePureGradedCat.{u}) :
    DecreasingFiltration ℂ (Carrier (RationalCarrier X)) where
  step := hodgeStep X
  antitone := by intro p q hpq; exact iInf_mono (fun k => Submodule.comap_mono ((X.piece k).hodge.hodge.antitone hpq))
  bounded := by
    let lower (k : X.support) := Classical.choose (X.piece k).hodge.hodge.bounded
    let upper (k : X.support) := Classical.choose (Classical.choose_spec (X.piece k).hodge.hodge.bounded)
    obtain ⟨a,ha⟩ := Finite.bddBelow_range lower
    obtain ⟨b,hb⟩ := Finite.bddAbove_range upper
    refine ⟨a,b,?_,?_⟩
    · apply eq_top_iff.mpr
      intro x _
      simp only [hodgeStep, Submodule.mem_iInf, Submodule.mem_comap]
      intro k
      by_cases hk : k ∈ X.support
      · let j : X.support := ⟨k,hk⟩
        have htop := (Classical.choose_spec (Classical.choose_spec (X.piece k).hodge.hodge.bounded)).1
        have hle := (X.piece k).hodge.hodge.antitone (ha (Set.mem_range_self j))
        apply hle
        rw [htop]
        trivial
      · haveI := X.outside_zero k hk
        have hz : (carrierEvaluation X k).baseChange ℂ x = 0 := Subsingleton.elim _ _
        rw [hz]
        exact Submodule.zero_mem _
    · apply eq_bot_iff.mpr
      intro x hx
      simp only [hodgeStep, Submodule.mem_iInf, Submodule.mem_comap] at hx
      apply complex_evaluations_jointly_injective X x
      intro k
      by_cases hk : k ∈ X.support
      · let j : X.support := ⟨k,hk⟩
        have hbot := (Classical.choose_spec (Classical.choose_spec (X.piece k).hodge.hodge.bounded)).2
        have hle := (X.piece k).hodge.hodge.antitone (hb (Set.mem_range_self j))
        have hm := hle (hx k)
        rw [hbot] at hm
        exact hm
      · haveI := X.outside_zero k hk
        exact Subsingleton.elim _ _

end CodexAIGC.MixedHodge.FinitePureGradedCat

