import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.PuncturedDisk

open Set Metric

private abbrev Disk (r : ℝ) := ↥(ball (0 : ℂ) r \ {0})
private abbrev Radii (r : ℝ) := ↥(Ioo (0 : ℝ) r)

private theorem ne_zero {r : ℝ} (z : Disk r) : (z : ℂ) ≠ 0 := by
  simpa only [mem_singleton_iff] using z.property.2

private theorem radial_norm {r : ℝ} (a : Radii r) (u : Circle) :
    ‖(a : ℝ) • (u : ℂ)‖ = (a : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg a.property.1.le, Circle.norm_coe, mul_one]

private def polar {r : ℝ} (z : Disk r) : Radii r × Circle :=
  (⟨‖(z : ℂ)‖, norm_pos_iff.mpr (ne_zero z),
    by simpa only [mem_ball, dist_zero_right] using z.property.1⟩,
    ⟨NormedSpace.normalize (z : ℂ),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (ne_zero z))⟩)

private def fromPolar {r : ℝ} (a : Radii r × Circle) : Disk r :=
  ⟨(a.1 : ℝ) • (a.2 : ℂ),
    by
      constructor
      · simpa only [mem_ball, dist_zero_right, radial_norm] using a.1.property.2
      · simpa only [mem_singleton_iff] using
          smul_ne_zero a.1.property.1.ne' (Circle.coe_ne_zero a.2)⟩

/-- The polar homeomorphism on a centered punctured complex coordinate disk.
Its angle coordinate is the normalized original complex coordinate. -/
def polarHomeomorph (r : ℝ) : Disk r ≃ₜ Radii r × Circle where
  toFun := polar
  invFun := fromPolar
  left_inv := by
    intro z
    apply Subtype.ext
    exact NormedSpace.norm_smul_normalize (z : ℂ)
  right_inv := by
    rintro ⟨a, u⟩
    apply Prod.ext
    · exact Subtype.ext (radial_norm a u)
    · apply Circle.ext
      exact (NormedSpace.normalize_smul_of_pos a.property.1 (u : ℂ)).trans
        (NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe u))
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_subtype_val.norm.subtype_mk _
    · have h : Continuous (fun z : Disk r => (‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)) :=
        (continuous_subtype_val.norm.inv₀
          (fun z => norm_ne_zero_iff.mpr (ne_zero z))).smul continuous_subtype_val
      exact h.subtype_mk _
  continuous_invFun := by
    exact ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem angle (r : ℝ) (z : Disk r) :
    ((polarHomeomorph r z).2 : ℂ) = NormedSpace.normalize (z : ℂ) := rfl

#print axioms polarHomeomorph
#print axioms angle

end CodexAIGC.PuncturedDisk

