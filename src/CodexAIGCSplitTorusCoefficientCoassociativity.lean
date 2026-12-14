import CodexAIGCSplitTorusCoefficients

/-! Coassociativity, contracted against one actual coordinate coefficient,
forces the projected vector into the corresponding character subspace. -/
noncomputable section
open scoped TensorProduct
attribute [local instance] Classical.propDecidable
universe u v w
namespace CodexAIGC.MixedHodge.SplitTorus
variable (K : Type u) [Field K] (I : Type v) [AddCommGroup I]
  (V : Type w) [AddCommGroup V] [Module K V]

def firstCoefficient (i : I) :
    CoordinateAlgebra K I ⊗[K] (CoordinateAlgebra K I ⊗[K] V) →ₗ[K]
      CoordinateAlgebra K I ⊗[K] V :=
  (TensorProduct.lid K (CoordinateAlgebra K I ⊗[K] V)).toLinearMap.comp
    ((Finsupp.lapply i : CoordinateAlgebra K I →ₗ[K] K).rTensor _)

omit [AddCommGroup I] in
theorem firstCoefficient_tmul (i : I) (a : CoordinateAlgebra K I)
    (z : CoordinateAlgebra K I ⊗[K] V) :
    firstCoefficient K I V i (a ⊗ₜ[K] z) = a i • z := by
  change TensorProduct.lid K (CoordinateAlgebra K I ⊗[K] V)
    ((a i) ⊗ₜ[K] z) = a i • z
  exact TensorProduct.lid_tmul z (a i)

omit [AddCommGroup I] in
theorem firstCoefficient_comul (i : I) :
    (firstCoefficient K I V i).comp
        ((TensorProduct.assoc K (CoordinateAlgebra K I) (CoordinateAlgebra K I) V).toLinearMap.comp
          ((Coalgebra.comul (R := K) (A := CoordinateAlgebra K I)).rTensor V)) =
      (TensorProduct.mk K (CoordinateAlgebra K I) V (character K I i)).comp
        (coefficient K I V i) := by
  classical
  ext j x
  by_cases h : i=j
  · subst j
    simp [firstCoefficient_tmul, AddMonoidAlgebra.comul_single, character, coefficient_tmul]
  · simp [firstCoefficient_tmul, AddMonoidAlgebra.comul_single, character,
      coefficient_tmul, h]

omit [AddCommGroup I] in
theorem firstCoefficient_lTensor (i : I)
    (f : V →ₗ[K] CoordinateAlgebra K I ⊗[K] V) :
    (firstCoefficient K I V i).comp (f.lTensor (CoordinateAlgebra K I)) =
      f.comp (coefficient K I V i) := by
  apply TensorProduct.ext
  ext a x
  simp [firstCoefficient_tmul, coefficient_tmul]

namespace Comodule
variable {K I V}

omit [AddCommGroup I] in
theorem coaction_projection (D : Comodule K I V) (i : I) (x : V) :
    D.coaction (D.projection i x) = character K I i ⊗ₜ[K] D.projection i x := by
  have he := congrArg (fun z => firstCoefficient K I V i z) (D.coassoc_apply x)
  have hl := LinearMap.congr_fun (firstCoefficient_comul K I V i) (D.coaction x)
  have hr := LinearMap.congr_fun (firstCoefficient_lTensor K I V i D.coaction) (D.coaction x)
  exact hr.symm.trans (he.symm.trans hl)

omit [AddCommGroup I] in
theorem projection_mem (D : Comodule K I V) (i : I) (x : V) :
    D.projection i x ∈ D.weightSpace i :=
  (D.mem_weightSpace i _).mpr (D.coaction_projection i x)

omit [AddCommGroup I] in
theorem projection_projection (D : Comodule K I V) (i j : I) (x : V) :
    D.projection i (D.projection j x) = if i=j then D.projection j x else 0 :=
  D.projection_on_weight i j _ (D.projection_mem j x)

end Comodule
end CodexAIGC.MixedHodge.SplitTorus
