import CodexAIGCKoszulBoundaryClassMap

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

open SymmetricExteriorDifferential KoszulCycleProjection

/-- The outgoing differential descends to the quotient by incoming boundaries. -/
def outgoingOnQuotient (f : M →ₗ[ℚ] N) (a q : ℕ) :
    BoundaryQuotient f (a+1) q →ₗ[ℚ] Term M N a (q+2) :=
  (d f (a+1) q).range.liftQ (d f a (q+1))
    (LinearMap.range_le_ker_iff.mpr (d_comp_d f a q))

set_option maxHeartbeats 500000 in
/-- The canonical kernel-cokernel class map has image precisely the cycles
in the quotient by incoming boundaries. -/
theorem classMap_interior_image (f : M →ₗ[ℚ] N) (a q : ℕ) :
    (classMap f (a+1) q).range = (outgoingOnQuotient f a q).ker := by
  apply le_antisymm
  · apply LinearMap.range_le_ker_iff.mpr
    apply SymmetricPowerMap.tensor_ext
    intro v y
    choose w hw using fun i => f.range.mkQ_surjective (y i)
    have hy : y = fun i => f.range.mkQ (w i) := funext fun i => (hw i).symm
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hy, classMap_generator]
    change d f a (q+1) (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
      exteriorPower.ιMulti ℚ (q+1) w) = 0
    rw [d_pure]
    apply Finset.sum_eq_zero
    intro i _
    have hv : f (v i).val = 0 := LinearMap.mem_ker.mp (v i).property
    rw [hv, show exteriorPower.ιMulti ℚ (q+2) (Fin.cons (0 : N) w) = 0 from
      (exteriorPower.ιMulti ℚ (q+2)).map_coord_zero 0 rfl, TensorProduct.tmul_zero]
  · intro c hc
    let B := (d f (a+1) q).range
    obtain ⟨z, rfl⟩ := B.mkQ_surjective c
    have hz : d f a (q+1) z = 0 := LinearMap.mem_ker.mp hc
    obtain ⟨g, hf, hg⟩ := KoszulEuler.exists_partialInverse f
    let P := LinearMap.id - g.comp f
    let Q := LinearMap.id - f.comp g
    let κ := P.codRestrict f.ker (fun x => by
      change f (x - g (f x)) = 0
      rw [map_sub, hf, sub_self])
    let L := TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) κ)
      (exteriorPower.map (q+1) f.range.mkQ)
    have hproj : B.mkQ.comp (projection f g (a+1) (q+1)) = (classMap f (a+1) q).comp L := by
      apply SymmetricPowerMap.tensor_ext
      intro v w
      simp only [LinearMap.comp_apply, projection, L, TensorProduct.map_tmul,
        SymmetricPowerMap.map_tprod, exteriorPower.map_apply_ιMulti]
      change B.mkQ (SymmetricPower.tprod ℚ (fun i => P (v i)) ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ (q+1) (fun i => Q (w i))) =
        classMap f (a+1) q (SymmetricPower.tprod ℚ (fun i => κ (v i)) ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i)))
      rw [classMap_generator]
      exact pure_mkQ_eq f (a+1) q (fun i => κ (v i)) _ _ (fun i => by
        change f.range.mkQ (w i - f (g (w i))) = f.range.mkQ (w i)
        have him : f.range.mkQ (f (g (w i))) = 0 := LinearMap.mem_ker.mp
          (f.range.ker_mkQ.symm ▸ LinearMap.mem_range_self f (g (w i)))
        rw [map_sub, him, sub_zero])
    have hdiff : z - projection f g (a+1) (q+1) z ∈ B :=
      cycle_sub_projection_mem_range f g hf hg a q z hz
    have hzero : B.mkQ (z - projection f g (a+1) (q+1) z) = 0 :=
      LinearMap.mem_ker.mp (B.ker_mkQ.symm ▸ hdiff)
    rw [map_sub] at hzero
    exact ⟨L z, (LinearMap.congr_fun hproj z).symm.trans (sub_eq_zero.mp hzero).symm⟩

#print axioms outgoingOnQuotient
#print axioms classMap_interior_image

end CodexAIGC.KoszulCohomologyNaturality

