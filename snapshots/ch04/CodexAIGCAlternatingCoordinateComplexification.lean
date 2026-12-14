import CodexAIGCAlternatingCoordinateExpansion
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Topology.Instances.Matrix

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.AlternatingCoordinateComplexification

open Module AlternatingCoordinateExpansion
open scoped BigOperators

variable {m p : ℕ}

def ofReal : (Fin m → ℝ) →L[ℝ] E m :=
  ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

private def liftLinear (a : (Fin m → ℝ) [⋀^Fin p]→L[ℝ] ℂ) :
    (⋀[ℂ]^p (E m)) →ₗ[ℂ] ℂ :=
  (basis m p).constr ℂ (fun s =>
    a (fun i => Pi.single (enumerate s i) 1))

private def liftAlternating (a : (Fin m → ℝ) [⋀^Fin p]→L[ℝ] ℂ) :
    E m [⋀^Fin p]→ₗ[ℂ] ℂ :=
  exteriorPower.alternatingMapLinearEquiv.symm (liftLinear a)

private theorem continuous_lift (a : (Fin m → ℝ) [⋀^Fin p]→L[ℝ] ℂ) :
    Continuous (liftAlternating a) := by
  classical
  have he : (liftAlternating a : (Fin p → E m) → ℂ) =
      fun v => ∑ J : SortedIndex m p, liftAlternating a (fun i => Pi.single (J.val i) 1) *
        Matrix.det (fun i j => v j (J.val i)) :=
    funext (sorted_expansion (liftAlternating a))
  rw [he]
  exact continuous_finsetSum _ (fun J _ =>
    continuous_const.mul (Continuous.matrix_det (continuous_pi fun i =>
      continuous_pi fun j => (continuous_apply _).comp (continuous_apply _))))

def extend (a : (Fin m → ℝ) [⋀^Fin p]→L[ℝ] ℂ) :
    E m [⋀^Fin p]→L[ℂ] ℂ :=
  { liftAlternating a with cont := continuous_lift a }

/-- A real alternating form with complex values has a complex multilinear
extension along the standard real coordinate inclusion. -/
theorem extend_apply (a : (Fin m → ℝ) [⋀^Fin p]→L[ℝ] ℂ)
    (v : Fin p → Fin m → ℝ) :
    extend a (fun i => ofReal (v i)) = a v := by
  let b := (Pi.basisFun ℝ (Fin m)).exteriorPower p
  let c : (Fin m → ℝ) [⋀^Fin p]→ₗ[ℝ] ℂ :=
    (((extend a).restrictScalars ℝ).compContinuousLinearMap ofReal).toAlternatingMap
  have h : c = a.toAlternatingMap := by
    apply exteriorPower.alternatingMapLinearEquiv.injective
    apply b.ext
    intro s
    simp only [b,exteriorPower.basis_apply,exteriorPower.ιMulti_family,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change c (fun i => Pi.basisFun ℝ (Fin m) (enumerate s i)) =
      a.toAlternatingMap (fun i => Pi.basisFun ℝ (Fin m) (enumerate s i))
    simp only [Pi.basisFun_apply]
    change liftAlternating a (fun i => ofReal (Pi.single (enumerate s i) 1)) =
      a (fun i => Pi.single (enumerate s i) 1)
    have hOfReal (j : Fin m) : ofReal (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
      funext k
      change (((Pi.single j (1 : ℝ) : Fin m → ℝ) k : ℝ) : ℂ) =
        (Pi.single j (1 : ℂ) : Fin m → ℂ) k
      by_cases hj : k = j <;> simp [Pi.single,hj]
    rw [show (fun i => ofReal (Pi.single (enumerate s i) 1)) =
        (fun i => Pi.single (enumerate s i) 1) from funext (fun i => hOfReal (enumerate s i))]
    rw [← coefficient,← lift_basis,liftAlternating,LinearEquiv.apply_symm_apply,liftLinear]
    exact (basis m p).constr_basis ℂ _ _
  exact congrArg (fun w => w v) h

#print axioms extend_apply

end CodexAIGC.AlternatingCoordinateComplexification
