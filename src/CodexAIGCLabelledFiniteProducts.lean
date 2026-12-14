import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.LabelledFiniteProducts
variable {A B : Type} [Fintype A] [Fintype B] (l : A ↪ B)

def factor (v : A → ℂ) : B → ℂ := Function.extend l v (fun _ => 1)

theorem factor_at (v : A → ℂ) (a : A) : factor l v (l a) = v a :=
  l.injective.extend_apply v (fun _ => 1) a

theorem factor_off (v : A → ℂ) (b : B) (hb : ¬∃ a, l a = b) : factor l v b = 1 :=
  Function.extend_apply' v (fun _ => 1) b hb

theorem product (v : A → ℂ) : (∏ b, factor l v b) = ∏ a, v a := by
  let s : Finset B := Finset.univ.image l
  have hs : (∏ b ∈ s, factor l v b) = ∏ b, factor l v b := by
    apply Finset.prod_subset (Finset.subset_univ s)
    intro b _ hb
    apply factor_off
    intro ⟨a,ha⟩
    apply hb
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,ha⟩
  rw [← hs]
  change (∏ b ∈ Finset.univ.image l, factor l v b) = _
  rw [Finset.prod_image]
  · exact Finset.prod_congr rfl (fun a _ => factor_at l v a)
  · intro a _ b _ hab
    exact l.injective hab

theorem analytic_factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : A → E → ℂ) (x : E) (hv : ∀ a, AnalyticAt ℂ (v a) x) (b : B) :
    AnalyticAt ℂ (fun z => factor l (fun a => v a z) b) x := by
  by_cases hb : ∃ a, l a = b
  · obtain ⟨a,rfl⟩ := hb
    simpa only [factor_at] using hv a
  · simpa only [factor_off l _ b hb] using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (1 : ℂ)) x)

theorem zero_iff (v : A → ℂ) (D : B → Prop)
    (hD : ∀ b, D b ↔ ∃ a, l a = b ∧ v a = 0) (b : B) :
    factor l v b = 0 ↔ D b := by
  by_cases hb : ∃ a, l a = b
  · obtain ⟨a,rfl⟩ := hb
    rw [factor_at,hD]
    constructor
    · intro ha
      exact ⟨a,rfl,ha⟩
    · rintro ⟨a',haa,ha'⟩
      have he : a' = a := l.injective haa
      simpa only [he] using ha'
  · rw [factor_off l v b hb,hD]
    constructor
    · intro h
      exact (one_ne_zero h).elim
    · rintro ⟨a,ha,_⟩
      exact (hb ⟨a,ha⟩).elim

end CodexAIGC.LabelledFiniteProducts
