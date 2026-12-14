import CodexAIGCScalarWedgeDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Filter
open scoped Topology
namespace CodexAIGC.ScalarPoleDerivativeIdentity
open ContinuousAlternatingMap ComplexAlternatingWedge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem identity {p : ℕ} (P : E → ℂ) (A B : E → Alt p E) (C : E → Alt (p+1) E)
    (z : E) (hP : DifferentiableAt ℂ P z) (hA : DifferentiableAt ℂ A z)
    (hB : B =ᶠ[nhds z] (fun w => P w • A w))
    (hC : C z = P z • extDeriv A z) :
    P z • extDeriv B z = alternatizeUncurryFin ((fderiv ℂ P z).smulRight (B z)) +
      P z • C z := by
  have hS : (fderiv ℂ P z).smulRight (P z • A z) =
      P z • (fderiv ℂ P z).smulRight (A z) := by
    apply ContinuousLinearMap.ext
    intro v
    ext u
    change fderiv ℂ P z v * (P z * A z u) = P z * (fderiv ℂ P z v * A z u)
    ring
  rw [hB.extDeriv_eq,ScalarWedgeDifferential.product P A z hP hA,
    hB.self_of_nhds,hC,hS,alternatizeUncurryFin_smul,smul_add]

end CodexAIGC.ScalarPoleDerivativeIdentity
