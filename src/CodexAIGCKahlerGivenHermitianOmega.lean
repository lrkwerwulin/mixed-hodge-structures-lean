import CodexAIGCKahlerGivenHermitianExteriorMetric
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-! The intrinsic degree-two Kähler bivector on the real covector carrier.
It is the inverse metric image of the alternating functional g(Jx,y). -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

def kahlerAlternating (h : GivenHermitianJ M) : M [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := h.metric (h.complexStructure (v 0)) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp [map_add]
  map_update_smul' v i c x := by
    fin_cases i <;> simp [map_smul]
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0 = v 1 at hij
      rw [hij, h.symmetric]
      exact h.metric_self_complexStructure _
    · change v 1 = v 0 at hij
      rw [hij, h.symmetric]
      exact h.metric_self_complexStructure _
    · exact (hne rfl).elim

def kahlerFunctional (h : GivenHermitianJ M) : Module.Dual ℝ (⋀[ℝ]^2 M) :=
  exteriorPower.alternatingMapLinearEquiv h.kahlerAlternating

theorem exteriorMetric_injective (h : GivenHermitianJ M) (k : ℕ) :
    Function.Injective (h.exteriorMetric k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have hp := h.exteriorMetric_positive k hn
  have hz : h.exteriorMetric k x x = 0 := by
    have he : h.exteriorMetric k x = 0 := hx
    exact congrArg (fun f : Module.Dual ℝ (⋀[ℝ]^k M) => f x) he
  linarith

def exteriorMetricEquiv (h : GivenHermitianJ M) (k : ℕ) :
    (⋀[ℝ]^k M) ≃ₗ[ℝ] Module.Dual ℝ (⋀[ℝ]^k M) :=
  LinearEquiv.ofInjectiveOfFinrankEq (h.exteriorMetric k)
    (h.exteriorMetric_injective k) Subspace.dual_finrank_eq.symm

def omega (h : GivenHermitianJ M) : ⋀[ℝ]^2 M :=
  (h.exteriorMetricEquiv 2).symm h.kahlerFunctional

theorem omega_characterization (h : GivenHermitianJ M) (v : Fin 2 → M) :
    h.exteriorMetric 2 h.omega (exteriorPower.ιMulti ℝ 2 v) =
      h.metric (h.complexStructure (v 0)) (v 1) := by
  change h.exteriorMetricEquiv 2 h.omega (exteriorPower.ιMulti ℝ 2 v) = _
  rw [omega, LinearEquiv.apply_symm_apply]
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

theorem omega_unique (h : GivenHermitianJ M) (z : ⋀[ℝ]^2 M)
    (hz : ∀ v : Fin 2 → M, h.exteriorMetric 2 z (exteriorPower.ιMulti ℝ 2 v) =
      h.metric (h.complexStructure (v 0)) (v 1)) : z = h.omega := by
  apply h.exteriorMetric_injective 2
  apply exteriorPower.linearMap_ext
  ext v
  exact (hz v).trans (h.omega_characterization v).symm
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators