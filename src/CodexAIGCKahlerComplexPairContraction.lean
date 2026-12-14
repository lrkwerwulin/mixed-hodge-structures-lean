import CodexAIGCKahlerPolarizedDualCoordinates
import CodexAIGCExteriorFieldContractionRelations

/-! The actual real-frame pair contraction becomes 2i C_beta C_alpha in
polarized coordinates. Prepared source awaiting compilation. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification FieldExteriorContraction
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem complexified_pair_contraction (b : PairedFrame n M) (a : Fin n) :
    (FieldExteriorContraction.contraction (complexifiedCovector (b.coord (a,1)))).comp
      (FieldExteriorContraction.contraction (complexifiedCovector (b.coord (a,0)))) =
    (2 * Complex.I) •
      (FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,1))).comp
        (FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,0))) := by
  let A := FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,0))
  let B := FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,1))
  have hA : A.comp A = 0 := contraction_squared _
  have hB : B.comp B = 0 := contraction_squared _
  have hswap : A.comp B = -(B.comp A) :=
    eq_neg_of_add_eq_zero_left (contraction_anticommutation _ _)
  rw [complexified_frame_coord_zero, complexified_frame_coord_one,
    contraction_add, contraction_smul]
  simp only [contraction_add, contraction_smul]
  change ((-Complex.I) • A + Complex.I • B).comp (A+B) =
    (2*Complex.I) • B.comp A
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    hA,hB,smul_zero,zero_add,add_zero,hswap,smul_neg]
  module

end CodexAIGC.MixedHodge.KahlerCovectorOperators