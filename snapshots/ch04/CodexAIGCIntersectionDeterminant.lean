import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.LocallyConstant.Algebra

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.IntersectionDeterminant

universe u
variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Y'] [TopologicalSpace Z'] {q : ℕ}

private def rows (g : Fin q → C(Y, Z)) :
    LocallyConstant Z ℚ →ₗ[ℚ] (Fin q → LocallyConstant Y ℚ) :=
  LinearMap.pi fun j => LocallyConstant.comapₗ ℚ (g j)

private def determinant :
    (Fin q → LocallyConstant Y ℚ) [⋀^Fin q]→ₗ[ℚ] LocallyConstant Y ℚ :=
  let d : (Fin q → LocallyConstant Y ℚ) [⋀^Fin q]→ₗ[LocallyConstant Y ℚ] LocallyConstant Y ℚ :=
    Matrix.detRowAlternating
  { d.toMultilinearMap.restrictScalars ℚ with
    map_eq_zero_of_eq' := fun _ _ _ h hij => d.map_eq_zero_of_eq _ h hij }

private def alternating (g : Fin q → C(Y, Z)) :
    (LocallyConstant Z ℚ) [⋀^Fin q]→ₗ[ℚ] LocallyConstant Y ℚ :=
  determinant.compLinearMap (rows g)

/-- Evaluate an exterior product of locally constant functions along an
ordered family of maps and take their determinant on the common domain. -/
def map (g : Fin q → C(Y, Z)) :
    (⋀[ℚ]^q (LocallyConstant Z ℚ)) →ₗ[ℚ] LocallyConstant Y ℚ :=
  exteriorPower.alternatingMapLinearEquiv (R := ℚ) (M := LocallyConstant Z ℚ)
    (N := LocallyConstant Y ℚ) (alternating g)

theorem map_generator (g : Fin q → C(Y, Z)) (v : Fin q → LocallyConstant Z ℚ) (y : Y) :
    map g (exteriorPower.ιMulti ℚ q v) y =
      (Matrix.of fun i j => v i (g j y)).det := by
  have he : map g (exteriorPower.ιMulti ℚ q v) = alternating g v :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (alternating g) v
  rw [he]
  let M : Matrix (Fin q) (Fin q) (LocallyConstant Y ℚ) :=
    Matrix.of fun i j => (v i).comap (g j)
  change LocallyConstant.evalRingHom y M.det = _
  rw [RingHom.map_det]
  rfl

/-- The exterior determinant commutes with restriction on both the common
domain and the domain of the original functions. -/
theorem map_natural (g : Fin q → C(Y, Z)) (g' : Fin q → C(Y', Z'))
    (r : C(Z', Z)) (s : C(Y', Y))
    (h : ∀ j y, g j (s y) = r (g' j y)) :
    (LocallyConstant.comapₗ ℚ s).comp (map g) =
      (map g').comp (exteriorPower.map q (LocallyConstant.comapₗ ℚ r)) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply LocallyConstant.ext
  intro y
  change map g (exteriorPower.ιMulti ℚ q v) (s y) =
    map g' ((exteriorPower.map q (LocallyConstant.comapₗ ℚ r)) (exteriorPower.ιMulti ℚ q v)) y
  rw [exteriorPower.map_apply_ιMulti, map_generator, map_generator]
  exact congrArg Matrix.det (Matrix.ext fun i j => congrArg (v i) (h j y))

#print axioms map_generator
#print axioms map_natural

end CodexAIGC.IntersectionDeterminant

