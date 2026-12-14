import CodexAIGCKoszulBottomClassMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

open SymmetricExteriorDifferential KoszulCycleProjection KoszulEulerPolynomial

set_option maxHeartbeats 650000 in
/-- The natural map of bottom generators identifies their tensor with the
kernel of the outgoing Koszul differential. -/
theorem bottomCycleMap_bijective (f : M →ₗ[ℚ] N) (a : ℕ) :
    Function.Bijective (bottomCycleMap f a) := by
  obtain ⟨g, hf, hg⟩ := KoszulEuler.exists_partialInverse f
  let P := LinearMap.id - g.comp f
  let κ := P.codRestrict f.ker (fun x => by
    change f (x - g (f x)) = 0
    rw [map_sub, hf, sub_self])
  let U := exteriorPower.zeroEquiv ℚ N
  let V := exteriorPower.zeroEquiv ℚ (N ⧸ f.range)
  let L : Term M N (a+1) 0 →ₗ[ℚ] Term f.ker (N ⧸ f.range) (a+1) 0 :=
    TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) κ) (U.trans V.symm).toLinearMap
  have hL (v : Fin (a+1) → M) (w : Fin 0 → N) :
      L (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 0 w) =
        SymmetricPower.tprod ℚ (fun i => κ (v i)) ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ 0 (Fin.elim0 : Fin 0 → N ⧸ f.range) := by
    simp only [L, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    congr 1
    apply V.injective
    simp only [U, V, LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_ιMulti]
  letI : AddCommGroup (Term f.ker (N ⧸ f.range) (a+1) 0) :=
    Module.addCommMonoidToAddCommGroup ℚ
  have hleft : L.comp (bottomTermMap f a) = LinearMap.id := by
    refine SymmetricPowerMap.tensor_ext (R := ℚ) (ι := Fin (a+1)) (q := 0)
      (f := L.comp (bottomTermMap f a)) ?_
    intro v w
    rw [LinearMap.comp_apply, bottomTermMap_pure, hL, LinearMap.id_apply]
    have hκ (i : Fin (a+1)) : κ (v i).val = v i := by
      apply Subtype.ext
      change (v i).val - g (f (v i).val) = (v i).val
      rw [LinearMap.mem_ker.mp (v i).property, map_zero, sub_zero]
    simp only [hκ]
    congr 1
  have hproj : (bottomTermMap f a).comp L = projection f g (a+1) 0 := by
    apply SymmetricPowerMap.tensor_ext
    intro v w
    rw [LinearMap.comp_apply, hL, bottomTermMap_pure]
    simp only [projection, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
      exteriorPower.map_apply_ιMulti]
    congr 1
  let E := (KoszulContraction.contract g a 0).comp (d f a 0)
  have hfilter : filter E (a+1+0) = projection f g (a+1) 0 := by
    apply filter_eq_projection_of_eigen f g hf hg
    intro v y I J hv _
    have hJ : (Finset.univ.filter (fun j : Fin 0 => J j)).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa using Finset.card_filter_le (s := Finset.univ) (fun j : Fin 0 => J j)
    dsimp only
    rw [hJ, add_zero]
    exact KoszulBottomEuler.eigen_pure f g a v y I hv
  have hfix (z : (d f a 0).ker) : projection f g (a+1) 0 z.val = z.val := by
    have he : E z.val = 0 := by
      change KoszulContraction.contract g a 0 (d f a 0 z.val) = 0
      rw [LinearMap.mem_ker.mp z.property, map_zero]
    rw [← hfilter]
    exact filter_zero_eigen E (a+1+0) z.val he
  let r : (d f a 0).ker → Term f.ker (N ⧸ f.range) (a+1) 0 := fun z => L z.val
  have hl : Function.LeftInverse r (bottomCycleMap f a) := fun z => LinearMap.congr_fun hleft z
  have hr : Function.RightInverse r (bottomCycleMap f a) := by
    intro z
    apply Subtype.ext
    exact (LinearMap.congr_fun hproj z.val).trans (hfix z)
  exact ⟨hl.injective, hr.surjective⟩

#print axioms bottomCycleMap_bijective

end CodexAIGC.KoszulCohomologyNaturality

