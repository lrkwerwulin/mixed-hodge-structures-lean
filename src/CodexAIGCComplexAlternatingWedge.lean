import CodexAIGCContinuousAlternatingWedge
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.ComplexAlternatingWedge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
abbrev Alt (p : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E [⋀^Fin p]→L[ℂ] ℂ

instance finite (p : ℕ) : FiniteDimensional ℂ (Alt p E) := by
  let f : Alt p E →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin p => E) ℂ :=
    { toFun := fun a => a.toAlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro a b h
  ext v
  exact congrArg (fun m : MultilinearMap ℂ (fun _ : Fin p => E) ℂ => m v) h

def wedge {p q : ℕ} (a : Alt p E) (b : Alt q E) : Alt (p+q) E :=
  Classical.choose (CodexAIGC.ContinuousAlternatingWedge.exists_wedge p q a b)

theorem wedge_apply {p q : ℕ} (a : Alt p E) (b : Alt q E) (v : Fin (p+q) → E) :
    wedge a b v = ((p.factorial*q.factorial : ℕ) : ℂ)⁻¹ *
      ∑ s : Equiv.Perm (Fin (p+q)), (Equiv.Perm.sign s : ℤ) *
        a (fun i => v (s (Fin.castAdd q i))) * b (fun j => v (s (Fin.natAdd p j))) :=
  Classical.choose_spec (CodexAIGC.ContinuousAlternatingWedge.exists_wedge p q a b) v

theorem wedge_add_left {p q : ℕ} (a b : Alt p E) (c : Alt q E) :
    wedge (a+b) c = wedge a c + wedge b c := by
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.add_apply,add_mul,mul_add,Finset.sum_add_distrib]

theorem wedge_add_right {p q : ℕ} (a : Alt p E) (b c : Alt q E) :
    wedge a (b+c) = wedge a b + wedge a c := by
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.add_apply,add_mul,mul_add,Finset.sum_add_distrib]

theorem wedge_smul_left {p q : ℕ} (r : ℂ) (a : Alt p E) (b : Alt q E) :
    wedge (r • a) b = r • wedge a b := by
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

theorem wedge_smul_right {p q : ℕ} (r : ℂ) (a : Alt p E) (b : Alt q E) :
    wedge a (r • b) = r • wedge a b := by
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

def bilinear (p q : ℕ) : Alt p E →ₗ[ℂ] Alt q E →ₗ[ℂ] Alt (p+q) E where
  toFun a :=
    { toFun := wedge a
      map_add' := wedge_add_right a
      map_smul' := fun r b => wedge_smul_right r a b }
  map_add' a b := by ext c v; exact congrArg (fun d : Alt (p+q) E => d v) (wedge_add_left a b c)
  map_smul' r a := by ext b v; exact congrArg (fun d : Alt (p+q) E => d v) (wedge_smul_left r a b)

def continuousBilinear (p q : ℕ) : Alt p E →L[ℂ] Alt q E →L[ℂ] Alt (p+q) E :=
  LinearMap.toContinuousLinearMap {
    toFun a := LinearMap.toContinuousLinearMap (bilinear p q a)
    map_add' a b := by ext c v; exact congrArg (fun d : Alt (p+q) E => d v) (wedge_add_left a b c)
    map_smul' r a := by ext b v; exact congrArg (fun d : Alt (p+q) E => d v) (wedge_smul_left r a b) }

theorem analyticAt (p q : ℕ) (x : Alt p E × Alt q E) :
    AnalyticAt ℂ (fun t : Alt p E × Alt q E => wedge t.1 t.2) x :=
  (continuousBilinear p q).analyticAt_bilinear x

end CodexAIGC.ComplexAlternatingWedge
