import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective

/-! The algebra of the two-arc cover of a circle times another space.
The two difference maps in Mayer–Vietoris have diagonal image and kernel. -/
noncomputable section
set_option autoImplicit false

namespace CodexAIGC.TorusMayerVietoris

variable {R A B H : Type*} [Ring R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup H] [Module R H]

/-- The two restriction differences when all four component restrictions
are identified with the same pullback. -/
def diagonalDifference (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    M × M →ₗ[R] M × M :=
  let d := LinearMap.fst R M M - LinearMap.snd R M M
  d.prod d

@[simp]
theorem diagonalDifference_apply {M : Type*} [AddCommGroup M] [Module R M] (x : M × M) :
    diagonalDifference R M x = (x.1 - x.2, x.1 - x.2) :=
  rfl

/-- From the actual connecting map and restriction map, split the middle
term into the preceding-degree term and the same-degree term. -/
theorem split [Module.Projective R B]
    (t : A × A →ₗ[R] H) (u : H →ₗ[R] B × B)
    (h₁ : Function.Exact (diagonalDifference R A) t)
    (h₂ : Function.Exact t u) (h₃ : Function.Exact u (diagonalDifference R B)) :
    Nonempty ((A × B) ≃ₗ[R] H) := by
  let j : A →ₗ[R] H := t.comp (LinearMap.inr R A A)
  let p : H →ₗ[R] B := (LinearMap.fst R B B).comp u
  have hdiag (a : A) : t (a, a) = 0 :=
    (h₁ (a, a)).mpr ⟨(a, 0), by simp⟩
  have ht (x : A × A) : t x = j (x.2 - x.1) := by
    change t x = t (0, x.2 - x.1)
    have hpair : x - (x.1, x.1) = (0, x.2 - x.1) :=
      Prod.ext (sub_self _) rfl
    rw [← hpair, map_sub, hdiag, sub_zero]
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro a ha
    change t (0, a) = 0 at ha
    obtain ⟨x, hx⟩ := (h₁ (0, a)).mp ha
    have hleft : x.1 - x.2 = 0 := congrArg Prod.fst hx
    have hright : x.1 - x.2 = a := congrArg Prod.snd hx
    exact hright.symm.trans hleft
  have hpj (a : A) : p (j a) = 0 := by
    change (u (t (0, a))).1 = 0
    exact congrArg Prod.fst (h₂.apply_apply_eq_zero (0, a))
  have hu (z : H) : (u z).1 = (u z).2 := by
    have h := h₃.apply_apply_eq_zero z
    exact sub_eq_zero.mp (congrArg Prod.fst h)
  have hp : Function.Surjective p := by
    intro b
    obtain ⟨z, hz⟩ := (h₃ (b, b)).mp (by simp)
    exact ⟨z, congrArg Prod.fst hz⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hps (b : B) : p (s b) = b := DFunLike.congr_fun hs b
  refine ⟨LinearEquiv.ofBijective (j.coprod s) ⟨?_, ?_⟩⟩
  · apply (injective_iff_map_eq_zero (j.coprod s)).mpr
    rintro ⟨a, b⟩ hab
    change j a + s b = 0 at hab
    have hb : b = 0 := by
      have h := congrArg (fun z => p z) hab
      rw [map_add, hpj, hps, zero_add, map_zero] at h
      exact h
    simp only [hb, map_zero, add_zero] at hab
    exact Prod.ext ((j.map_eq_zero_iff hj).mp hab) hb
  · intro z
    have hker : p (z - s (p z)) = 0 := by rw [map_sub, hps, sub_self]
    have huv : u (z - s (p z)) = 0 :=
      Prod.ext hker ((hu _).symm.trans hker)
    obtain ⟨x, hx⟩ := (h₂ (z - s (p z))).mp huv
    refine ⟨(x.2 - x.1, p z), ?_⟩
    change j (x.2 - x.1) + s (p z) = z
    rw [← ht x, hx, sub_add_cancel]

end CodexAIGC.TorusMayerVietoris

#print axioms CodexAIGC.TorusMayerVietoris.diagonalDifference_apply
#print axioms CodexAIGC.TorusMayerVietoris.split
