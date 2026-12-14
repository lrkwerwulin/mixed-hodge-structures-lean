import CodexAIGCKoszulBottomEuler
import CodexAIGCKoszulCycleProjection
import CodexAIGCSymmetricExteriorNaturality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
open CategoryTheory

namespace CodexAIGC.KoszulInteriorHomology

open SymmetricExteriorDifferential KoszulCycleProjection KoszulEulerPolynomial

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

def shortComplex (f : M →ₗ[ℚ] N) (a q : ℕ) : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.mk (ModuleCat.ofHom (d f (a+1) q)) (ModuleCat.ofHom (d f a (q+1))) (by
    apply ModuleCat.hom_ext
    exact d_comp_d f a q)

private theorem zero_d (a q : ℕ) : d (0 : M →ₗ[ℚ] N) a q = 0 := by
  apply SymmetricPowerMap.tensor_ext
  intro v y
  rw [d_pure, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h : exteriorPower.ιMulti ℚ (q+1) (Fin.cons (0 : N) y) = 0 :=
    (exteriorPower.ιMulti ℚ (q+1)).map_coord_zero 0 rfl
  simp only [LinearMap.zero_apply, h, TensorProduct.tmul_zero]

set_option maxHeartbeats 400000 in
private def homologyOfRetraction (S : ShortComplex (ModuleCat.{u} ℚ)) {T : Type u}
    [AddCommGroup T] [Module ℚ T] (r : S.X₂ →ₗ[ℚ] T) (s : T →ₗ[ℚ] S.X₂)
    (hrs : r.comp s = LinearMap.id) (hs : S.g.hom.comp s = 0) (hr : r.comp S.f.hom = 0)
    (hcycle : ∀ z : S.X₂, S.g.hom z = 0 → z - s (r z) ∈ S.f.hom.range) :
    S.homology ≅ ModuleCat.of ℚ T := by
  let t := r.comp S.g.hom.ker.subtype
  have hRange : S.moduleCatToCycles.range = t.ker := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      change r (S.f.hom y) = 0
      exact LinearMap.congr_fun hr y
    · intro x hx
      have h := hcycle x.val x.property
      have hv : r x.val = 0 := LinearMap.mem_ker.mp hx
      rw [hv, map_zero, sub_zero] at h
      obtain ⟨z, hz⟩ := h
      exact ⟨z, Subtype.ext hz⟩
  have ht : Function.Surjective t := by
    intro v
    refine ⟨⟨s v, LinearMap.congr_fun hs v⟩, ?_⟩
    exact LinearMap.congr_fun hrs v
  exact S.moduleCatHomologyIso ≪≫
    ((Submodule.quotEquivOfEq _ _ hRange).trans
      (LinearMap.quotKerEquivOfSurjective t ht)).toModuleIso

set_option maxHeartbeats 550000 in
private theorem exists_split (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] M)
    (hf : ∀ x, f (g (f x)) = f x) (a q : ℕ) :
    ∃ (r : SymmetricPower ℚ (Fin (a+1)) M ⊗[ℚ] (⋀[ℚ]^q N) →ₗ[ℚ]
        SymmetricPower ℚ (Fin (a+1)) f.ker ⊗[ℚ] (⋀[ℚ]^q (N ⧸ f.range)))
      (s : SymmetricPower ℚ (Fin (a+1)) f.ker ⊗[ℚ] (⋀[ℚ]^q (N ⧸ f.range)) →ₗ[ℚ]
        SymmetricPower ℚ (Fin (a+1)) M ⊗[ℚ] (⋀[ℚ]^q N)),
      r.comp s = LinearMap.id ∧ s.comp r = projection f g (a+1) q ∧ (d f a q).comp s = 0 := by
  let P := LinearMap.id - g.comp f
  let Q := LinearMap.id - f.comp g
  let ι := f.ker.subtype
  let κ := P.codRestrict f.ker (fun x => by
    change f (x - g (f x)) = 0
    rw [map_sub, hf, sub_self])
  let π := f.range.mkQ
  let σ := f.range.liftQ Q (by
    rintro _ ⟨x, rfl⟩
    change f x - f (g (f x)) = 0
    rw [hf, sub_self])
  have hκ (x : f.ker) : κ (ι x) = x := by
    apply Subtype.ext
    change x.val - g (f x.val) = x.val
    rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero]
  have hσ (y : N ⧸ f.range) : π (σ y) = y := by
    obtain ⟨z, rfl⟩ := f.range.mkQ_surjective y
    change π (z - f (g z)) = π z
    have h : π (f (g z)) = 0 :=
      LinearMap.mem_ker.mp (f.range.ker_mkQ.symm ▸ LinearMap.mem_range_self f (g z))
    rw [map_sub, h, sub_zero]
  let r := TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) κ) (exteriorPower.map q π)
  let s := TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) ι) (exteriorPower.map q σ)
  have hrs : r.comp s = LinearMap.id := by
    have hκ' : κ.comp ι = LinearMap.id := LinearMap.ext hκ
    have hσ' : π.comp σ = LinearMap.id := LinearMap.ext hσ
    simp only [r, s, ← TensorProduct.map_comp, ← SymmetricPowerMap.map_comp,
      ← exteriorPower.map_comp, hκ', hσ', SymmetricPowerMap.map_id, exteriorPower.map_id,
      TensorProduct.map_id]
  have hsr : s.comp r = projection f g (a+1) q := by
    apply SymmetricPowerMap.tensor_ext
    intro v y
    simp only [LinearMap.comp_apply, r, s, projection, TensorProduct.map_tmul,
      SymmetricPowerMap.map_tprod, exteriorPower.map_apply_ιMulti]
    rfl
  let d₁ := d f a q
  have hds : d₁.comp s = 0 := by
    apply SymmetricPowerMap.tensor_ext
    intro v y
    simp only [LinearMap.comp_apply, s, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
      exteriorPower.map_apply_ιMulti, d₁, d_pure, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hz : exteriorPower.ιMulti ℚ (q+1)
        (Fin.cons (f (ι (v i))) (σ ∘ y)) = 0 :=
      (exteriorPower.ιMulti ℚ (q+1)).map_coord_zero 0 (v i).property
    rw [hz, TensorProduct.tmul_zero]
  exact ⟨r, s, hrs, hsr, hds⟩

set_option maxHeartbeats 1000000 in
/-- The interior homology of the actual symmetric/exterior differential.
Kernel and cokernel here are the original linear kernel and quotient. -/
theorem homology (f : M →ₗ[ℚ] N) (a q : ℕ) :
    Nonempty ((shortComplex f a q).homology ≅ ModuleCat.of ℚ
      (SymmetricPower ℚ (Fin (a+1)) f.ker ⊗[ℚ] (⋀[ℚ]^(q+1) (N ⧸ f.range)))) := by
  obtain ⟨g, hf, hg⟩ := KoszulEuler.exists_partialInverse f

  obtain ⟨r, s, hrs, hsr, hds⟩ := exists_split f g hf a (q+1)
  let d₀ := d f (a+1) q
  let d₁ := d f a (q+1)
  let P := LinearMap.id - g.comp f
  let Q := LinearMap.id - f.comp g
  have hQ : Q.comp f = (0 : M →ₗ[ℚ] N).comp P := by
    apply LinearMap.ext
    intro x
    change f x - f (g (f x)) = 0
    rw [hf, sub_self]
  have hProj : (projection f g (a+1) (q+1)).comp d₀ = 0 := by
    change (TensorProduct.map (SymmetricPowerMap.map (ι := Fin (a+1)) P)
      (exteriorPower.map (q+1) Q)).comp (d f (a+1) q) = 0
    rw [d_naturality f 0 P Q hQ, zero_d, LinearMap.zero_comp]
  have hrd : r.comp d₀ = 0 := by
    have hleft : Function.LeftInverse r s := LinearMap.congr_fun hrs
    apply LinearMap.ext
    intro z
    change r (d₀ z) = 0
    apply hleft.injective
    rw [map_zero s]
    exact (LinearMap.congr_fun hsr (d₀ z)).trans (LinearMap.congr_fun hProj z)
  let S := shortComplex f a q
  refine ⟨homologyOfRetraction S r s hrs hds hrd ?_⟩
  change ∀ z : SymmetricPower ℚ (Fin (a+1)) M ⊗[ℚ] (⋀[ℚ]^(q+1) N),
    d₁ z = 0 → z - (s.comp r) z ∈ d₀.range
  intro z hz
  rw [hsr]
  exact cycle_sub_projection_mem_range f g hf hg a q z hz


set_option maxHeartbeats 600000 in
/-- The kernel at the zero-degree term of every positive finite Koszul complex. -/
theorem bottomKernel (f : M →ₗ[ℚ] N) (a : ℕ) :
    Nonempty (ModuleCat.of ℚ (d f a 0).ker ≅ ModuleCat.of ℚ
      (SymmetricPower ℚ (Fin (a+1)) f.ker ⊗[ℚ] (⋀[ℚ]^0 (N ⧸ f.range)))) := by
  obtain ⟨g, hf, hg⟩ := KoszulEuler.exists_partialInverse f
  obtain ⟨r, s, hrs, hsr, hds⟩ := exists_split f g hf a 0
  let d₁ := d f a 0
  let E := (KoszulContraction.contract g a 0).comp d₁
  have hP : filter E (a+1+0) = projection f g (a+1) 0 := by
    apply filter_eq_projection_of_eigen f g hf hg
    intro v y I J hv _
    have hJ : (Finset.univ.filter (fun j : Fin 0 => J j)).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa using Finset.card_filter_le (s := Finset.univ) (fun j : Fin 0 => J j)
    dsimp only
    rw [hJ, add_zero]
    exact KoszulBottomEuler.eigen_pure f g a v y I hv
  let R := r.comp d₁.ker.subtype
  let S := s.codRestrict d₁.ker (fun x => LinearMap.congr_fun hds x)
  have hRS : R.comp S = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hrs x
  have hSR : S.comp R = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change s (r x.val) = x.val
    have he : E x.val = 0 := by
      change KoszulContraction.contract g a 0 (d₁ x.val) = 0
      rw [LinearMap.mem_ker.mp x.property, map_zero]
    have h := filter_zero_eigen E (a+1+0) x.val he
    rw [hP, ← hsr] at h
    exact h
  exact ⟨(LinearEquiv.ofLinear R S hRS hSR).toModuleIso⟩

end CodexAIGC.KoszulInteriorHomology

#print axioms CodexAIGC.KoszulInteriorHomology.homology
#print axioms CodexAIGC.KoszulInteriorHomology.bottomKernel
