import CodexAIGCSplitTorusComodule

/-! The actual finite coefficient dictionary for a torus coaction.
Its coefficient maps come from the canonical basis of the coordinate
group algebra, not a supplied decomposition of the representation. -/
noncomputable section
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
universe u v w
namespace CodexAIGC.MixedHodge.SplitTorus
variable (K : Type u) [Field K] (I : Type v) [AddCommGroup I]
  (V : Type w) [AddCommGroup V] [Module K V]

def coefficientEquiv : CoordinateAlgebra K I ⊗[K] V ≃ₗ[K] (I →₀ V) := by
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft
    (Finsupp.basisSingleOne : Module.Basis I K (I →₀ K))

def coefficient (i : I) : CoordinateAlgebra K I ⊗[K] V →ₗ[K] V :=
  (Finsupp.lapply i).comp (coefficientEquiv K I V).toLinearMap

omit [AddCommGroup I] in
theorem coefficient_tmul (i : I) (a : CoordinateAlgebra K I) (x : V) :
    coefficient K I V i (a ⊗ₜ[K] x) = a i • x := by
  classical
  simp [coefficient, coefficientEquiv, Finsupp.basisSingleOne, LinearEquiv.refl]
  rfl

omit [AddCommGroup I] in
theorem coefficient_character_tmul (i j : I) (x : V) :
    coefficient K I V i (character K I j ⊗ₜ[K] x) = if i=j then x else 0 := by
  classical
  rw [coefficient_tmul]
  by_cases h : i=j
  · subst j
    simp [character]
  · simp [character, h]

def sumCoefficients : (I →₀ V) →ₗ[K] V := Finsupp.lsum K (fun _ => LinearMap.id)

omit [AddCommGroup I] in
theorem sumCoefficients_dictionary (z : CoordinateAlgebra K I ⊗[K] V) :
    sumCoefficients K I V (coefficientEquiv K I V z) =
      TensorProduct.lid K V ((Coalgebra.counit (R := K)).rTensor V z) := by
  classical
  have he : (sumCoefficients K I V).comp (coefficientEquiv K I V).toLinearMap =
      (TensorProduct.lid K V).toLinearMap.comp
        ((Coalgebra.counit (R := K) (A := CoordinateAlgebra K I)).rTensor V) := by
    ext i x
    simp [sumCoefficients, coefficientEquiv, AddMonoidAlgebra.counit_single,
      Finsupp.basisSingleOne, LinearEquiv.refl]
    change (Finsupp.mapRange (fun c : K => c • x) (zero_smul K x)
      (Finsupp.single i 1)).sum (fun _ => id) = x
    simp
  exact LinearMap.congr_fun he z

namespace Comodule
variable {K I V}

def coefficients (D : Comodule K I V) : V →ₗ[K] (I →₀ V) :=
  (coefficientEquiv K I V).toLinearMap.comp D.coaction

def projection (D : Comodule K I V) (i : I) : V →ₗ[K] V :=
  (coefficient K I V i).comp D.coaction

omit [AddCommGroup I] in
theorem sum_projection (D : Comodule K I V) (x : V) :
    sumCoefficients K I V (D.coefficients x) = x :=
  (sumCoefficients_dictionary K I V (D.coaction x)).trans (D.counit_apply x)

omit [AddCommGroup I] in
theorem projection_on_weight (D : Comodule K I V) (i j : I)
    (x : V) (hx : x ∈ D.weightSpace j) :
    D.projection i x = if i=j then x else 0 := by
  change coefficient K I V i (D.coaction x) = _
  rw [(D.mem_weightSpace j x).mp hx]
  exact coefficient_character_tmul K I V i j x

end Comodule
end CodexAIGC.MixedHodge.SplitTorus
