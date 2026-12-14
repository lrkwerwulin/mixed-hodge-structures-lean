import CodexAIGCHodgeDecomposition
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RingTheory.Flat.Basic

noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open Complexification

section Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

/-- The actual complexification of the rational tensor product. -/
def tensorComplexificationEquiv :
    Carrier (V ⊗[ℚ] U) ≃ₗ[ℂ] Carrier V ⊗[ℂ] Carrier U :=
  TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ V U

@[simp] theorem tensorComplexificationEquiv_tmul (z : ℂ) (v : V) (u : U) :
    tensorComplexificationEquiv (z ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u)) =
      (z ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] (1 ⊗ₜ[ℚ] u) := rfl

@[simp] theorem tensorComplexificationEquiv_symm_tmul (z w : ℂ) (v : V) (u : U) :
    tensorComplexificationEquiv.symm ((z ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] (w ⊗ₜ[ℚ] u)) =
      (z * w) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul ℚ ℂ v u z w

/-- The tensor product of the two canonical conjugations is conjugate-semilinear. -/
def tensorConjugation : Carrier V ⊗[ℂ] Carrier U ≃ₛₗ[starRingEnd ℂ]
    Carrier V ⊗[ℂ] Carrier U := TensorProduct.congr conj conj

@[simp] theorem tensorConjugation_tmul (x : Carrier V) (y : Carrier U) :
    tensorConjugation (x ⊗ₜ[ℂ] y) = conj x ⊗ₜ[ℂ] conj y := rfl

/-- The scalar-extension comparison respects the actual rational conjugation. -/
theorem tensorComplexificationEquiv_conjugation (x : Carrier (V ⊗[ℚ] U)) :
    tensorComplexificationEquiv (conj x) = tensorConjugation (tensorComplexificationEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v u => simp
    | add t s ht hs => simp only [TensorProduct.tmul_add, map_add, ht, hs]
  | add x y hx hy => simp only [map_add, hx, hy]

end Complexification

section TensorFamilies
variable {K M N ι κ : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [DecidableEq ι] [DecidableEq κ]

/-- The genuine image of the tensor product of two subspaces. -/
def tensorSubspace (P : Submodule K M) (Q : Submodule K N) : Submodule K (M ⊗[K] N) :=
  LinearMap.range (TensorProduct.mapIncl P Q)

/-- Over a field, the tensor inclusion is injective, so this image identifies with the tensor subspace. -/
def tensorSubspaceEquiv (P : Submodule K M) (Q : Submodule K N) :
    P ⊗[K] Q ≃ₗ[K] tensorSubspace P Q :=
  LinearEquiv.ofInjective (TensorProduct.mapIncl P Q)
    (TensorProduct.map_injective_of_flat_flat P.subtype Q.subtype P.injective_subtype Q.injective_subtype)

/-- The external tensor decomposition induced by two actual internal families. -/
def tensorFamilyEquiv (A : ι → Submodule K M) (B : κ → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B) :
    (⨁ i : ι × κ, A i.1 ⊗[K] B i.2) ≃ₗ[K] M ⊗[K] N :=
  (TensorProduct.directSum K K (fun i => A i) (fun j => B j)).symm.trans
    (TensorProduct.congr
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA)
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap B) hB))

@[simp] theorem tensorFamilyEquiv_lof_tmul (A : ι → Submodule K M) (B : κ → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (i : ι) (j : κ) (x : A i) (y : B j) :
    tensorFamilyEquiv A B hA hB
      (DirectSum.lof K (ι × κ) (fun ij => A ij.1 ⊗[K] B ij.2) (i, j) (x ⊗ₜ[K] y)) =
      (x : M) ⊗ₜ[K] (y : N) := by
  simp only [tensorFamilyEquiv, LinearEquiv.trans_apply,
    TensorProduct.directSum_symm_lof_tmul, TensorProduct.congr_tmul,
    LinearEquiv.ofBijective_apply, DirectSum.coeLinearMap_lof]

/-- The actual tensor-image subspaces form an internal direct sum. -/
theorem tensorSubspaces_isInternal (A : ι → Submodule K M) (B : κ → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B) :
    DirectSum.IsInternal (fun ij : ι × κ => tensorSubspace (A ij.1) (B ij.2)) := by
  let C := fun ij : ι × κ => tensorSubspace (A ij.1) (B ij.2)
  let u := DirectSum.congrLinearEquiv (fun ij : ι × κ => tensorSubspaceEquiv (A ij.1) (B ij.2))
  let e := tensorFamilyEquiv A B hA hB
  have hcomp : (DirectSum.coeLinearMap C).comp u.toLinearMap = e.toLinearMap := by
    ext ⟨i, j⟩ x y : 4
    change DirectSum.coeLinearMap C
      (u (DirectSum.lof K (ι × κ) (fun ij => A ij.1 ⊗[K] B ij.2) (i,j) (x ⊗ₜ[K] y))) = _
    change DirectSum.coeLinearMap C
      (DirectSum.lmap (fun ij => (tensorSubspaceEquiv (A ij.1) (B ij.2)).toLinearMap)
        (DirectSum.lof K (ι × κ) (fun ij => A ij.1 ⊗[K] B ij.2) (i,j) (x ⊗ₜ[K] y))) = _
    rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
    change (x : M) ⊗ₜ[K] (y : N) = _
    exact (tensorFamilyEquiv_lof_tmul A B hA hB i j x y).symm
  have hfun : ∀ t, DirectSum.coeLinearMap C (u t) = e t := LinearMap.congr_fun hcomp
  change Function.Bijective (DirectSum.coeLinearMap C)
  constructor
  · intro x y hxy
    apply u.symm.injective
    apply e.injective
    rw [← hfun, ← hfun, u.apply_symm_apply, u.apply_symm_apply]
    exact hxy
  · intro y
    refine ⟨u (e.symm y), ?_⟩
    rw [hfun, e.apply_symm_apply]

end TensorFamilies
/-- Regrouping an internal family along any index map preserves internality. -/
theorem groupedFamily_isInternal {K M ι κ : Type*} [Field K]
    [AddCommGroup M] [Module K M] [DecidableEq ι] [DecidableEq κ]
    (A : ι → Submodule K M) (d : ι → κ) (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal (fun k => ⨆ i, ⨆ (_ : d i = k), A i) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro k
    have hd := hA.submodule_iSupIndep.disjoint_biSup_biSup
      (s := {i | d i = k}) (t := {i | d i ≠ k})
      (Set.disjoint_left.mpr (by intro i hi hni; exact hni hi))
    refine hd.mono_right ?_
    refine iSup_le fun j => iSup_le fun hj => iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le i (le_iSup_of_le (by simpa [hi] using hj) le_rfl)
  · apply top_unique
    rw [← hA.submodule_iSup_eq_top]
    exact iSup_le fun i => le_iSup_of_le (d i) (le_iSup_of_le i (le_iSup_of_le rfl le_rfl))

section PureTensor
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
  [FiniteDimensional ℚ V] [FiniteDimensional ℚ U]
variable {k l : ℤ}

/-- The actual rational tensor subspace attached to a pair of Hodge indices. -/
def tensorPairComponent (D : HodgeDecomposition V k) (E : HodgeDecomposition U l)
    (i : ℤ × ℤ) : Submodule ℂ (Carrier (V ⊗[ℚ] U)) :=
  (tensorSubspace (D.component i.1) (E.component i.2)).map
    tensorComplexificationEquiv.symm.toLinearMap

theorem tensorPairComponents_isInternal (D : HodgeDecomposition V k)
    (E : HodgeDecomposition U l) : DirectSum.IsInternal (tensorPairComponent D E) := by
  have h := tensorSubspaces_isInternal D.component E.component D.internal E.internal
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LinearMap.iSupIndep_map tensorComplexificationEquiv.symm.toLinearMap
      tensorComplexificationEquiv.symm.injective h.submodule_iSupIndep
  · unfold tensorPairComponent
    rw [← Submodule.map_iSup, h.submodule_iSup_eq_top]
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ tensorComplexificationEquiv.symm.surjective

private theorem tensorConjugation_mem (D : HodgeDecomposition V k)
    (E : HodgeDecomposition U l) (p q : ℤ) {x : Carrier V ⊗[ℂ] Carrier U}
    (hx : x ∈ tensorSubspace (D.component p) (E.component q)) :
    tensorConjugation x ∈ tensorSubspace (D.component (k-p)) (E.component (l-q)) := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => simp [tensorSubspace]
  | tmul a b =>
    have ha : conj (a : Carrier V) ∈ D.component (k-p) := by
      rw [← D.conjugate p, mem_conjSubmodule]
      simp only [conj_conj]; exact a.property
    have hb : conj (b : Carrier U) ∈ E.component (l-q) := by
      rw [← E.conjugate q, mem_conjSubmodule]
      simp only [conj_conj]; exact b.property
    exact ⟨(⟨conj a, ha⟩ ⊗ₜ[ℂ] ⟨conj b, hb⟩), rfl⟩
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb

private theorem tensorPairComponent_conj_le (D : HodgeDecomposition V k)
    (E : HodgeDecomposition U l) (p q : ℤ) :
    conjSubmodule (tensorPairComponent D E (p,q)) ≤ tensorPairComponent D E (k-p,l-q) := by
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨tensorConjugation z, tensorConjugation_mem D E p q hz, ?_⟩
  apply tensorComplexificationEquiv.injective
  change tensorComplexificationEquiv (tensorComplexificationEquiv.symm (tensorConjugation z)) =
    tensorComplexificationEquiv (conj (tensorComplexificationEquiv.symm z))
  rw [tensorComplexificationEquiv.apply_symm_apply, tensorComplexificationEquiv_conjugation,
    tensorComplexificationEquiv.apply_symm_apply]

theorem tensorPairComponent_conjugate (D : HodgeDecomposition V k)
    (E : HodgeDecomposition U l) (p q : ℤ) :
    conjSubmodule (tensorPairComponent D E (p,q)) = tensorPairComponent D E (k-p,l-q) := by
  apply le_antisymm (tensorPairComponent_conj_le D E p q)
  intro x hx
  have h := tensorPairComponent_conj_le D E (k-p) (l-q)
  have hx' : conj x ∈ conjSubmodule (tensorPairComponent D E (k-p,l-q)) := by
    simpa using hx
  have hh := h hx'
  simpa using (mem_conjSubmodule (tensorPairComponent D E (p,q)) x).mpr (by simpa using hh)

/-- Convolution of the first Hodge indices, on the genuine rational tensor product. -/
def tensorComponent (D : HodgeDecomposition V k) (E : HodgeDecomposition U l)
    (r : ℤ) : Submodule ℂ (Carrier (V ⊗[ℚ] U)) :=
  ⨆ i : ℤ × ℤ, ⨆ (_ : i.1 + i.2 = r), tensorPairComponent D E i

private theorem tensorComponent_conj_le (D : HodgeDecomposition V k)
    (E : HodgeDecomposition U l) (r : ℤ) :
    conjSubmodule (tensorComponent D E r) ≤ tensorComponent D E (k+l-r) := by
  unfold tensorComponent
  rw [conjSubmodule_iSup]
  refine iSup_le fun i => ?_
  rw [conjSubmodule_iSup]
  refine iSup_le fun hi => ?_
  rw [show i = (i.1,i.2) from rfl, tensorPairComponent_conjugate]
  exact le_iSup_of_le (k-i.1,l-i.2) (le_iSup_of_le (by dsimp; omega) le_rfl)

theorem tensorComponent_conjugate (D : HodgeDecomposition V k)
    (E : HodgeDecomposition U l) (r : ℤ) :
    conjSubmodule (tensorComponent D E r) = tensorComponent D E (k+l-r) := by
  apply le_antisymm (tensorComponent_conj_le D E r)
  have h := Submodule.map_mono (f := conj.toLinearMap) (tensorComponent_conj_le D E (k+l-r))
  change conjSubmodule (conjSubmodule (tensorComponent D E (k+l-r))) ≤
    conjSubmodule (tensorComponent D E (k+l-(k+l-r))) at h
  simpa only [show k+l-(k+l-r)=r by omega, conjSubmodule_conjSubmodule] using h

/-- Tensor product of rational Hodge decompositions; pure weight is a theorem of the construction. -/
def HodgeDecomposition.tensor (D : HodgeDecomposition V k) (E : HodgeDecomposition U l) :
    HodgeDecomposition (V ⊗[ℚ] U) (k+l) where
  component := tensorComponent D E
  internal := groupedFamily_isInternal (tensorPairComponent D E) (fun i => i.1+i.2)
    (tensorPairComponents_isInternal D E)
  conjugate := tensorComponent_conjugate D E

/-- The rational pure tensor product, obtained from the proved convolution decomposition. -/
def PureHodgeStructure.tensor (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) :
    PureHodgeStructure (V ⊗[ℚ] U) (k+l) :=
  (HodgeDecomposition.tensor (HodgeDecomposition.ofPure H) (HodgeDecomposition.ofPure G)).toPure

/-- On its weight, the pure tensor component is exactly the tensor convolution. -/
theorem PureHodgeStructure.tensor_component (H : PureHodgeStructure V k)
    (G : PureHodgeStructure U l) (r : ℤ) :
    (H.tensor G).component r (k+l-r) =
      ⨆ i : ℤ × ℤ, ⨆ (_ : i.1+i.2=r),
        (tensorSubspace (H.component i.1 (k-i.1)) (G.component i.2 (l-i.2))).map
          tensorComplexificationEquiv.symm.toLinearMap := by
  exact (HodgeDecomposition.tensor (HodgeDecomposition.ofPure H)
    (HodgeDecomposition.ofPure G)).toPure_component r

end PureTensor
end CodexAIGC.MixedHodge









