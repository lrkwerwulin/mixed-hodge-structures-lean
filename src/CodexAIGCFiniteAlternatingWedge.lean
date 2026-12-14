import CodexAIGCContinuousAlternatingWedge
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Tactic.Ring.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped ContDiff
namespace CodexAIGC.FiniteAlternatingWedge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
abbrev Alt (p : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin p]→L[ℝ] ℂ

instance finite (p : ℕ) : FiniteDimensional ℝ (Alt p E) := by
  let f : Alt p E →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin p => E) ℂ :=
    { toFun := fun a => a.toAlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro a b h
  ext v
  exact congrArg (fun m : MultilinearMap ℝ (fun _ : Fin p => E) ℂ => m v) h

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
  simp only [wedge_apply, ContinuousAlternatingMap.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

theorem wedge_add_right {p q : ℕ} (a : Alt p E) (b c : Alt q E) :
    wedge a (b+c) = wedge a b + wedge a c := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

theorem wedge_smul_left {p q : ℕ} (r : ℝ) (a : Alt p E) (b : Alt q E) :
    wedge (r • a) b = r • wedge a b := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

theorem wedge_smul_right {p q : ℕ} (r : ℝ) (a : Alt p E) (b : Alt q E) :
    wedge a (r • b) = r • wedge a b := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

def bilinear (p q : ℕ) : Alt p E →ₗ[ℝ] Alt q E →ₗ[ℝ] Alt (p+q) E where
  toFun a :=
    { toFun := wedge a
      map_add' := wedge_add_right a
      map_smul' := fun r b => wedge_smul_right r a b }
  map_add' a b := by
    ext c v
    exact congrArg (fun d : Alt (p+q) E => d v) (wedge_add_left a b c)
  map_smul' r a := by
    ext b v
    exact congrArg (fun d : Alt (p+q) E => d v) (wedge_smul_left r a b)

theorem contDiff_wedge (p q : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : Alt p E × Alt q E => wedge x.1 x.2) := by
  let bp := Module.finBasis ℝ (Alt p E)
  let bq := Module.finBasis ℝ (Alt q E)
  have he : (fun x : Alt p E × Alt q E => wedge x.1 x.2) =
      (fun x => ∑ i, ∑ j, (bp.repr x.1 i * bq.repr x.2 j) • wedge (bp i) (bq j)) := by
    funext x
    calc
      _ = bilinear p q (∑ i, bp.repr x.1 i • bp i) (∑ j, bq.repr x.2 j • bq j) := by
        exact congrArg₂ (fun a b => bilinear p q a b) (bp.sum_repr x.1).symm (bq.sum_repr x.2).symm
      _ = _ := by
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
          Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        change (bq.repr x.2 j * bp.repr x.1 i) • wedge (bp i) (bq j) = _
        rw [mul_comm]
  rw [he]
  apply ContDiff.sum
  intro i hi
  apply ContDiff.sum
  intro j hj
  let li : Alt p E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (bp.coord i)
  let lj : Alt q E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (bq.coord j)
  exact ((li.contDiff.comp contDiff_fst).mul (lj.contDiff.comp contDiff_snd)).smul contDiff_const

end CodexAIGC.FiniteAlternatingWedge
