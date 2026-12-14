import CodexAIGCKoszulBoundaryClassMap
import CodexAIGCKoszulEuler

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

open SymmetricExteriorDifferential

/-- The quotient by incoming boundaries retains the full tensor of kernel
symmetric factors and cokernel exterior factors. -/
theorem classMap_injective (f : M →ₗ[ℚ] N) (a q : ℕ) :
    Function.Injective (classMap f a q) := by
  obtain ⟨g, hf, _⟩ := KoszulEuler.exists_partialInverse f
  let κ := (LinearMap.id - g.comp f).codRestrict f.ker (fun z => by
    change f (z - g (f z)) = 0
    rw [map_sub, hf, sub_self])
  let π := f.range.mkQ
  let L : Term M N a (q+1) →ₗ[ℚ] Term f.ker (N ⧸ f.range) a (q+1) :=
    TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) κ) (exteriorPower.map (q+1) π)
  letI : AddCommGroup (Term f.ker (N ⧸ f.range) a (q+1)) :=
    Module.addCommMonoidToAddCommGroup ℚ
  have hL : L.comp (d f a q) = 0 := by
    refine SymmetricPowerMap.tensor_ext (R := ℚ) (ι := Fin (a+1)) (q := q)
      (f := L.comp (d f a q)) ?_
    intro v w
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_pure, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp only [L, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
      exteriorPower.map_apply_ιMulti]
    have hv : π (f (v i)) = 0 := LinearMap.mem_ker.mp
      (f.range.ker_mkQ.symm ▸ LinearMap.mem_range_self f (v i))
    have hz : exteriorPower.ιMulti ℚ (q+1) (π ∘ Fin.cons (f (v i)) w) = 0 :=
      (exteriorPower.ιMulti ℚ (q+1)).map_coord_zero 0 (by
        change π (f (v i)) = 0
        exact hv)
    rw [hz, TensorProduct.tmul_zero]
  let back := (d f a q).range.liftQ L (by
    rintro _ ⟨z, rfl⟩
    have hz := LinearMap.congr_fun hL z
    change L (d f a q z) = 0 at hz
    exact LinearMap.mem_ker.mpr hz)
  have hback : back.comp (classMap f a q) = LinearMap.id := by
    apply SymmetricPowerMap.tensor_ext
    intro v y
    choose w hw using fun i => f.range.mkQ_surjective (y i)
    have hy : y = fun i => π (w i) := funext fun i => (hw i).symm
    rw [hy]
    change back (classMap f a q (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ (q+1) (fun i => π (w i)))) =
      SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) (fun i => π (w i))
    rw [classMap_generator]
    change L (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w) = _
    simp only [L, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
      exteriorPower.map_apply_ιMulti]
    have hκ (i : Fin a) : κ (v i).val = v i := by
      apply Subtype.ext
      change (v i).val - g (f (v i).val) = (v i).val
      rw [LinearMap.mem_ker.mp (v i).property, map_zero, sub_zero]
    simp only [hκ]
    rfl
  have hleft : Function.LeftInverse back (classMap f a q) :=
    fun z => LinearMap.congr_fun hback z
  exact hleft.injective

#print axioms classMap_injective

end CodexAIGC.KoszulCohomologyNaturality

