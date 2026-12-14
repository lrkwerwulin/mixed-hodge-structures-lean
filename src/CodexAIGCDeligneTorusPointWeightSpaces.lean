import CodexAIGCDeligneTorusPointAction
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! Actual point eigenspaces agree with the character spaces of the
coaction. Two positive real coordinate points suffice to separate integer
characters; no faithfulness or simultaneous diagonalization is assumed. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def positiveTwo : ℂˣ := Units.mk0 2 (by norm_num)

theorem positiveTwo_zpow_injective :
    Function.Injective (fun n : ℤ => (positiveTwo : ℂ)^n) := by
  intro m n h
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  change (2 : ℂ)^m = (2 : ℂ)^n at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h

theorem characters_separate (i j : ℤ × ℤ) (hij : i ≠ j) :
    ∃ z : Points, evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) ≠
      evaluation z (SplitTorus.character ℂ (ℤ × ℤ) j) := by
  by_cases hfirst : i.1 = j.1
  · have hsecond : i.2 ≠ j.2 := fun h => hij (Prod.ext hfirst h)
    refine ⟨(1,positiveTwo), ?_⟩
    simp only [evaluation_character, Units.val_one, one_zpow, one_mul]
    exact fun h => hsecond (positiveTwo_zpow_injective h)
  · refine ⟨(positiveTwo,1), ?_⟩
    simp only [evaluation_character, Units.val_one, one_zpow, mul_one]
    exact fun h => hfirst (positiveTwo_zpow_injective h)

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
namespace Representation

theorem projection_pointAction (D : Representation (V := V)) (z : Points)
    (i : ℤ × ℤ) (x : V) :
    D.projection i (D.pointAction z x) =
      evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) • D.projection i x := by
  have he : (D.projection i).comp (D.pointActionLinear z) =
      evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) • D.projection i := by
    apply InternalFamily.linear_ext D.weightSpace D.weightSpaces_internal
    intro j y
    simp only [LinearMap.comp_apply, D.pointActionLinear_on_weight z j y y.property,
      map_smul, LinearMap.smul_apply, D.projection_on_weight i j y y.property]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  exact LinearMap.congr_fun he x

theorem point_eigen_iff_weight (D : Representation (V := V)) (i : ℤ × ℤ) (x : V) :
    (∀ z : Points, D.pointAction z x =
      evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) • x) ↔ x ∈ D.weightSpace i := by
  constructor
  · intro h
    have hzero (j : ℤ × ℤ) (hji : j ≠ i) : D.projection j x = 0 := by
      obtain ⟨z,hsep⟩ := characters_separate j i hji
      have he : evaluation z (SplitTorus.character ℂ (ℤ × ℤ) j) • D.projection j x =
          evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) • D.projection j x := by
        rw [← D.projection_pointAction z j x, h z, map_smul]
      have hz : (evaluation z (SplitTorus.character ℂ (ℤ × ℤ) j) -
          evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i)) • D.projection j x = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr he
      exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hsep)
    have hcoeff : D.coefficients x = Finsupp.single i (D.projection i x) := by
      ext j
      change D.projection j x = (Finsupp.single i (D.projection i x)) j
      by_cases hji : j = i
      · subst j
        simp
      · simp [hji, hzero j hji]
    have hs := D.sum_projection x
    rw [hcoeff] at hs
    have hx : D.projection i x = x := by
      simpa [SplitTorus.sumCoefficients] using hs
    rw [← hx]
    exact D.projection_mem i x
  · intro hx z
    exact D.pointActionLinear_on_weight z i x hx

theorem component_point_eigenspace (D : Representation (V := V))
    (p q : ℤ) (x : V) :
    x ∈ D.component (p,q) ↔ ∀ z : Points,
      D.pointAction z x = ((z.1 : ℂ)^(-p) * (z.2 : ℂ)^(-q)) • x := by
  change x ∈ D.weightSpace (-p,-q) ↔ ∀ z : Points,
    D.pointAction z x = ((z.1 : ℂ)^(-p) * (z.2 : ℂ)^(-q)) • x
  simpa only [evaluation_character] using (D.point_eigen_iff_weight (-p,-q) x).symm

end Representation
end CodexAIGC.MixedHodge.ComplexDeligneTorus
