import CodexAIGCExteriorComplexificationContraction
import CodexAIGCKahlerComplexFrame

/-! Actual dual coordinates of the polarized frame. Prepared for compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Complexified real frame coordinates are the actual complex basis coordinates. -/
theorem complexified_frame_coord (b : PairedFrame n M) (j : Fin n × Fin 2) :
    complexifiedCovector (b.coord j) = (complexFrameBasis b).coord j := by
  apply (complexFrameBasis b).ext
  intro i
  simp [complexFrameBasis, Module.Basis.baseChange_apply,
    complexifiedCovector_tmul, Module.Basis.coord_apply]

/-- The original first real coordinate is the sum of the two polarized ones. -/
theorem complexified_frame_coord_zero (b : PairedFrame n M) (a : Fin n) :
    complexifiedCovector (b.coord (a,0)) =
      (polarizedFrameBasis b).coord (a,0) + (polarizedFrameBasis b).coord (a,1) := by
  apply (polarizedFrameBasis b).ext
  rintro ⟨c,j⟩
  by_cases hj : j = 0
  · subst j
    simp only [LinearMap.add_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [polarizedFrameBasis_zero, holomorphicFrame, map_sub, map_smul]
    by_cases hac : a = c <;> simp [complexFrameBasis, Module.Basis.baseChange_apply, complexifiedCovector_tmul, hac, eq_comm]
  · have hj1 : j = 1 := by omega
    subst j
    simp only [LinearMap.add_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [polarizedFrameBasis_one, antiholomorphicFrame, map_add, map_smul]
    by_cases hac : a = c <;> simp [complexFrameBasis, Module.Basis.baseChange_apply, complexifiedCovector_tmul, hac]

/-- The original second real coordinate is -i alpha+i beta. -/
theorem complexified_frame_coord_one (b : PairedFrame n M) (a : Fin n) :
    complexifiedCovector (b.coord (a,1)) =
      (-Complex.I) • (polarizedFrameBasis b).coord (a,0) +
        Complex.I • (polarizedFrameBasis b).coord (a,1) := by
  apply (polarizedFrameBasis b).ext
  rintro ⟨c,j⟩
  by_cases hj : j = 0
  · subst j
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    rw [polarizedFrameBasis_zero, holomorphicFrame, map_sub, map_smul]
    by_cases hac : a = c <;> simp [complexFrameBasis, Module.Basis.baseChange_apply, complexifiedCovector_tmul, hac, eq_comm]
  · have hj1 : j = 1 := by omega
    subst j
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    rw [polarizedFrameBasis_one, antiholomorphicFrame, map_add, map_smul]
    by_cases hac : a = c <;> simp [complexFrameBasis, Module.Basis.baseChange_apply, complexifiedCovector_tmul, hac, eq_comm]

end CodexAIGC.MixedHodge.KahlerCovectorOperators