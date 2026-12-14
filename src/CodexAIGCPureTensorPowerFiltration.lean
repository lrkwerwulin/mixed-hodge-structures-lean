import CodexAIGCPureTensorPower
import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum

/-! Pure tensor generators and the intrinsic filtration on actual finite tensor powers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] in
private theorem append_last (n : ℕ) (f : Fin (n+1) → V) :
    Fin.append (fun i : Fin n => f (Fin.castAdd 1 i))
      (fun _ : Fin 1 => f (Fin.last n)) = f := by
  have hr : (fun j : Fin 1 => f (Fin.natAdd n j)) =
      (fun _ : Fin 1 => f (Fin.last n)) := by
    funext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [← hr]
  exact Fin.append_castAdd_natAdd

private theorem singleton_symm_tprod {K M : Type*} [CommSemiring K]
    [AddCommMonoid M] [Module K M] (v : M) :
    (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => M) 0).symm v =
      PiTensorProduct.tprod K (fun _ : Fin 1 => v) := by
  apply (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => M) 0).injective
  simp

omit [FiniteDimensional ℚ V] in
/-- The genuine rational-to-complex tensor-power equivalence on pure tensor generators. -/
theorem tensorPowerComplexificationEquiv_tprod (n : ℕ) (z : ℂ) (f : Fin n → V) :
    tensorPowerComplexificationEquiv n (z ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ f) =
      z • PiTensorProduct.tprod ℂ (fun i => (1 : ℂ) ⊗ₜ[ℚ] f i) := by
  induction n with
  | zero =>
    simp [tensorPowerComplexificationEquiv,PiTensorProduct.isEmptyEquiv,
      TensorProduct.AlgebraTensorModule.rid_tmul]
    congr 2
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have hf : PiTensorProduct.tprod ℚ f = tensorPowerSuccEquiv n
        ((PiTensorProduct.tprod ℚ (fun i : Fin n => f (Fin.castAdd 1 i))) ⊗ₜ[ℚ] f (Fin.last n)) := by
      rw [tensorPowerSuccEquiv_tprod,append_last]
    rw [hf,tensorPowerComplexificationEquiv_succ_tmul,ih,singleton_symm_tprod,
      ← TensorProduct.smul_tmul',map_smul]
    change z • TensorPower.mulEquiv
      ((PiTensorProduct.tprod ℂ (fun i : Fin n => (1 : ℂ) ⊗ₜ[ℚ] f (Fin.castAdd 1 i))) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ (fun _ : Fin 1 => (1 : ℂ) ⊗ₜ[ℚ] f (Fin.last n))) = _
    rw [← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
    exact congrArg (fun g => z • PiTensorProduct.tprod ℂ g)
      (append_last (V := Carrier V) n (fun i => (1 : ℂ) ⊗ₜ[ℚ] f i))

omit [FiniteDimensional ℚ V] in
/-- Actual scalar extension of a permutation agrees with permutation of the complex factors. -/
theorem tensorPowerComplexificationEquiv_reindex (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (tensorPowerComplexificationEquiv (V := V) n).toLinearMap.comp
      ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ) =
    (PiTensorProduct.reindex ℂ (fun _ : Fin n => Carrier V) e).toLinearMap.comp
      (tensorPowerComplexificationEquiv n).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  let L : TensorPower ℚ n V →ₗ[ℚ] TensorPower ℂ n (Carrier V) :=
    ((tensorPowerComplexificationEquiv n).toLinearMap.restrictScalars ℚ).comp
      (TensorProduct.mk ℚ ℂ (TensorPower ℚ n V) z)
  have hh : L.comp (PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap =
      ((PiTensorProduct.reindex ℂ (fun _ : Fin n => Carrier V) e).toLinearMap.restrictScalars ℚ).comp L := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp [L,PiTensorProduct.reindex_tprod,tensorPowerComplexificationEquiv_tprod]
  exact LinearMap.congr_fun hh x
omit [FiniteDimensional ℚ V] in
/-- Splitting a complex pure tensor into its actual final rational tensor factor. -/
theorem tensorPowerComplexificationEquiv_symm_append_tprod (n : ℕ)
    (f : Fin n → Carrier V) (x : Carrier V) :
    (tensorPowerComplexificationEquiv (V := V) (n+1)).symm
      (PiTensorProduct.tprod ℂ (Fin.append f (fun _ : Fin 1 => x))) =
      ((tensorPowerSuccEquiv (V := V) n).toLinearMap.baseChange ℂ)
        (tensorComplexificationEquiv.symm
          (((tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ f)) ⊗ₜ[ℂ] x)) := by
  apply (tensorPowerComplexificationEquiv (V := V) (n+1)).injective
  simp only [LinearEquiv.apply_symm_apply]
  change PiTensorProduct.tprod ℂ (Fin.append f (fun _ : Fin 1 => x)) =
    tensorPowerComplexificationEquiv (n+1)
      (((tensorPowerSuccEquiv (V := V) n).baseChange ℚ ℂ)
        (tensorComplexificationEquiv.symm
          (((tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ f)) ⊗ₜ[ℂ] x)))
  rw [tensorPowerComplexificationEquiv]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply,TensorProduct.congr_tmul,LinearEquiv.refl_apply,
    singleton_symm_tprod]
  exact (TensorPower.tprod_mul_tprod ℂ f (fun _ : Fin 1 => x)).symm
private theorem tensorComplexificationEquiv_symm_conjugation
    {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (t : Carrier A ⊗[ℂ] Carrier B) :
    conj (tensorComplexificationEquiv.symm t) = tensorComplexificationEquiv.symm (tensorConjugation t) := by
  apply tensorComplexificationEquiv.injective
  simp [tensorComplexificationEquiv_conjugation]

omit [FiniteDimensional ℚ V] in
/-- Conjugation of actual rational tensor powers acts factorwise on complex tensor generators. -/
theorem tensorPowerComplexificationEquiv_symm_conjugation_tprod (n : ℕ) (x : Fin n → Carrier V) :
    conj ((tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ x)) =
      (tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ (fun i => conj (x i))) := by
  induction n with
  | zero =>
    have he (f : Fin 0 → Carrier V) :
        (tensorPowerComplexificationEquiv 0).symm (PiTensorProduct.tprod ℂ f) =
          (1 : ℂ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (Fin.elim0 : Fin 0 → V) := by
      apply (tensorPowerComplexificationEquiv 0).injective
      rw [LinearEquiv.apply_symm_apply,tensorPowerComplexificationEquiv_tprod]
      simp only [one_smul]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he,he]
    simp
  | succ n ih =>
    rw [← append_last (V := Carrier V) n x,tensorPowerComplexificationEquiv_symm_append_tprod,
      ← baseChange_conj,tensorComplexificationEquiv_symm_conjugation]
    simp only [tensorConjugation,TensorProduct.congr_tmul]
    rw [ih]
    symm
    rw [append_last]
    rw [← append_last (V := Carrier V) n (fun i => conj (x i)),
      tensorPowerComplexificationEquiv_symm_append_tprod]
omit [FiniteDimensional ℚ V] in
theorem tensorPowerComplexificationEquiv_symm_reindex (n : ℕ)
    (e : Equiv.Perm (Fin n)) (t : TensorPower ℂ n (Carrier V)) :
    ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ)
      ((tensorPowerComplexificationEquiv n).symm t) =
      (tensorPowerComplexificationEquiv n).symm
        (PiTensorProduct.reindex ℂ (fun _ : Fin n => Carrier V) e t) := by
  apply (tensorPowerComplexificationEquiv n).injective
  have h := LinearMap.congr_fun (tensorPowerComplexificationEquiv_reindex (V := V) n e)
    ((tensorPowerComplexificationEquiv n).symm t)
  simpa only [LinearMap.comp_apply,LinearEquiv.apply_symm_apply,LinearEquiv.coe_coe] using h
namespace PiTensorFamilies
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Genuine image of the tensor product of a finite family of subspaces. -/
def subspace (n : ℕ) (P : Fin n → Submodule K M) : Submodule K (TensorPower K n M) :=
  LinearMap.range (PiTensorProduct.mapIncl P)

/-- Injectivity is proved by tensoring actual left inverses of the subspace inclusions. -/
theorem mapIncl_injective (n : ℕ) (P : Fin n → Submodule K M) :
    Function.Injective (PiTensorProduct.mapIncl P) := by
  classical
  choose g hg using fun i => (P i).subtype.exists_leftInverse_of_injective (P i).ker_subtype
  have h : (PiTensorProduct.map g).comp (PiTensorProduct.mapIncl P) = LinearMap.id := by
    unfold PiTensorProduct.mapIncl
    rw [← PiTensorProduct.map_comp]
    simp only [hg, PiTensorProduct.map_id]
  have hi : Function.LeftInverse (PiTensorProduct.map g) (PiTensorProduct.mapIncl P) := by
    intro x
    exact LinearMap.congr_fun h x
  exact hi.injective

/-- The image subspace is canonically the tensor product of the actual factors. -/
def subspaceEquiv (n : ℕ) (P : Fin n → Submodule K M) :
    (⨂[K] i : Fin n, P i) ≃ₗ[K] subspace n P :=
  LinearEquiv.ofInjective (PiTensorProduct.mapIncl P) (mapIncl_injective n P)

variable {κ : Type*} [DecidableEq κ]

/-- External finite tensor decomposition from an actual internal family. -/
def familyEquiv (A : κ → Submodule K M) (hA : DirectSum.IsInternal A) (n : ℕ) :
    (⨁ a : Fin n → κ, ⨂[K] i : Fin n, A (a i)) ≃ₗ[K] TensorPower K n M :=
  PiTensorProduct.ofDirectSumEquiv.symm.trans
    (PiTensorProduct.congr (fun _ : Fin n => LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA))

@[simp] theorem familyEquiv_lof_tprod (A : κ → Submodule K M)
    (hA : DirectSum.IsInternal A) (n : ℕ) (a : Fin n → κ) (x : (i : Fin n) → A (a i)) :
    familyEquiv A hA n
      (DirectSum.lof K (Fin n → κ) (fun b => ⨂[K] i : Fin n, A (b i)) a
        (PiTensorProduct.tprod K x)) = PiTensorProduct.tprod K (fun i => (x i : M)) := by
  simp [familyEquiv, PiTensorProduct.ofDirectSumEquiv_symm_lof_tprod]

/-- Finite tensor subspaces form an actual internal decomposition indexed by all factor indices. -/
theorem subspaces_isInternal (A : κ → Submodule K M)
    (hA : DirectSum.IsInternal A) (n : ℕ) :
    DirectSum.IsInternal (fun a : Fin n → κ => subspace n (fun i => A (a i))) := by
  let C := fun a : Fin n → κ => subspace n (fun i => A (a i))
  let u := DirectSum.congrLinearEquiv (fun a : Fin n → κ => subspaceEquiv n (fun i => A (a i)))
  let e := familyEquiv A hA n
  have hcomp : (DirectSum.coeLinearMap C).comp u.toLinearMap = e.toLinearMap := by
    ext a x
    change DirectSum.coeLinearMap C
      (u (DirectSum.lof K (Fin n → κ) (fun b => ⨂[K] i : Fin n, A (b i)) a
        (PiTensorProduct.tprod K x))) = _
    change DirectSum.coeLinearMap C
      (DirectSum.lmap (fun b => (subspaceEquiv n (fun i => A (b i))).toLinearMap)
        (DirectSum.lof K (Fin n → κ) (fun b => ⨂[K] i : Fin n, A (b i)) a
          (PiTensorProduct.tprod K x))) = _
    rw [DirectSum.lmap_lof,DirectSum.coeLinearMap_lof]
    change PiTensorProduct.mapIncl (fun i => A (a i)) (PiTensorProduct.tprod K x) = _
    rw [PiTensorProduct.mapIncl,PiTensorProduct.map_tprod]
    exact (familyEquiv_lof_tprod A hA n a x).symm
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
    rw [hfun,e.apply_symm_apply]
/-- A spanning family lying componentwise in an independent family is that family. -/
theorem family_eq_of_le_of_span {κ : Type*} [DecidableEq κ]
    (A B : κ → Submodule K M) (hA : iSupIndep A)
    (hBA : ∀ i,B i ≤ A i) (hB : (⨆ i,B i)=⊤) (i : κ) : B i = A i := by
  apply le_antisymm (hBA i)
  intro x hx
  have hs : B i ⊔ (⨆ j,⨆ (_ : j≠i),B j)=⊤ := by
    apply top_unique
    rw [← hB]
    refine iSup_le fun j => ?_
    by_cases hj : j=i
    · subst j
      exact le_sup_left
    · have hinc : B j ≤ (⨆ j,⨆ (_ : j≠i),B j) :=
        le_iSup_of_le j (le_iSup_of_le hj le_rfl)
      exact hinc.trans le_sup_right
  have hxt : x∈B i ⊔ (⨆ j,⨆ (_ : j≠i),B j) := by rw [hs];trivial
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hxt
  have hbA : b∈A i := by
    have he : b=x-a := by rw [← hab];abel
    rw [he]
    exact (A i).sub_mem hx (hBA i ha)
  have hbO : b∈⨆ j,⨆ (_ : j≠i),A j :=
    (iSup_mono fun j => iSup_mono fun _ => hBA j) hb
  have hz : b=0 := Submodule.disjoint_def.mp (iSupIndep_def.mp hA i) b hbA hbO
  rw [hz,add_zero] at hab
  exact hab ▸ ha
end PiTensorFamilies
namespace PureHodgeStructure
variable {k : ℤ}

private theorem tensorPower_zero_step (H : PureHodgeStructure V k) :
    (H.tensorPower 0).hodge.step 0 = ⊤ := by
  rw [tensorPower,reweight_hodge_step]
  change ((rationalTate 0).hodge.step 0).map _ = ⊤
  rw [rationalTate_hodge_step]
  simp only [neg_zero,le_refl,ite_true,Submodule.map_top]
  exact LinearMap.range_eq_top_of_surjective _
    ((PiTensorProduct.isEmptyEquiv (R := ℚ) (s := fun _ : Fin 0 => V) (Fin 0)).symm.baseChange ℚ ℂ).surjective

/-- Products of vectors in filtration degrees `rᵢ` lie in the sum filtration degree. -/
theorem tensorPower_tprod_mem_hodge (H : PureHodgeStructure V k) (n : ℕ)
    (r : Fin n → ℤ) (x : Fin n → Carrier V) (hx : ∀ i,x i∈H.hodge.step (r i)) :
    (tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ x) ∈
      (H.tensorPower n).hodge.step (∑ i,r i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,tensorPower_zero_step]
    trivial
  | succ n ih =>
    let a : ℤ := ∑ i : Fin n,r (Fin.castAdd 1 i)
    let y := (tensorPowerComplexificationEquiv n).symm
      (PiTensorProduct.tprod ℂ (fun i : Fin n => x (Fin.castAdd 1 i)))
    have hy : y∈(H.tensorPower n).hodge.step a := ih
      (fun i : Fin n => r (Fin.castAdd 1 i)) (fun i => x (Fin.castAdd 1 i))
      (fun i => hx (Fin.castAdd 1 i))
    have hs : (∑ i,r i)-a=r (Fin.last n) := by
      simp only [Fin.sum_univ_castSucc]
      change (∑ i : Fin n,r (Fin.castAdd 1 i))+r (Fin.last n)-a=r (Fin.last n)
      dsimp [a]
      abel
    have ht : y ⊗ₜ[ℂ] x (Fin.last n) ∈ tensorSubspace
        ((H.tensorPower n).hodge.step a) (H.hodge.step ((∑ i,r i)-a)) := by
      refine ⟨(⟨y,hy⟩ ⊗ₜ[ℂ] ⟨x (Fin.last n),?_⟩),rfl⟩
      rw [hs]
      exact hx (Fin.last n)
    have hinc : (tensorSubspace ((H.tensorPower n).hodge.step a)
        (H.hodge.step ((∑ i,r i)-a))).map tensorComplexificationEquiv.symm.toLinearMap ≤
        ((H.tensorPower n).tensor H).hodge.step (∑ i,r i) := by
      rw [tensor_hodge_step]
      exact le_iSup (fun b : ℤ => (tensorSubspace ((H.tensorPower n).hodge.step b)
        (H.hodge.step ((∑ i,r i)-b))).map tensorComplexificationEquiv.symm.toLinearMap) a
    have hmem := hinc (Submodule.mem_map_of_mem ht)
    rw [tensorPower,reweight_hodge_step]
    change _ ∈ (((H.tensorPower n).tensor H).hodge.step (∑ i,r i)).map _
    rw [← append_last (V := Carrier V) n x,tensorPowerComplexificationEquiv_symm_append_tprod]
    exact Submodule.mem_map_of_mem hmem

/-- Products of genuine Hodge components have their summed bidegree. -/
theorem tensorPower_tprod_mem_component (H : PureHodgeStructure V k) (n : ℕ)
    (r : Fin n → ℤ) (x : Fin n → Carrier V)
    (hx : ∀ i,x i∈H.component (r i) (k-r i)) :
    (tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ x) ∈
      (H.tensorPower n).component (∑ i,r i) ((n:ℤ)*k-(∑ i,r i)) := by
  rw [(H.tensorPower n).component_on_weight _ _ (by omega)]
  constructor
  · apply H.tensorPower_tprod_mem_hodge n r x
    intro i
    have hi := hx i
    rw [H.component_on_weight _ _ (by omega)] at hi
    exact hi.1
  · change (tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ x) ∈
      conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-(∑ i,r i)))
    rw [mem_conjSubmodule,tensorPowerComplexificationEquiv_symm_conjugation_tprod]
    have ht := H.tensorPower_tprod_mem_hodge n (fun i => k-r i) (fun i => conj (x i)) (by
      intro i
      have hi := hx i
      rw [H.component_on_weight _ _ (by omega)] at hi
      have hh : x i ∈ conjSubmodule (H.hodge.step (k-r i)) := hi.2
      rw [mem_conjSubmodule] at hh
      exact hh)
    have hs : (∑ i : Fin n, (k-r i))=(n:ℤ)*k-(∑ i,r i) := by
      simp [Finset.sum_sub_distrib,Finset.sum_const]
    rw [hs] at ht
    exact ht
/-- Actual tensor-power subspace attached to one Hodge index in each factor. -/
def tensorPowerMultiComponent (H : PureHodgeStructure V k) (n : ℕ) (r : Fin n → ℤ) :
    Submodule ℂ (Carrier (TensorPower ℚ n V)) :=
  (PiTensorFamilies.subspace n (fun i => H.component (r i) (k-r i))).map
    (tensorPowerComplexificationEquiv n).symm.toLinearMap

theorem tensorPowerMultiComponents_isInternal (H : PureHodgeStructure V k) (n : ℕ) :
    DirectSum.IsInternal (H.tensorPowerMultiComponent n) := by
  have h := PiTensorFamilies.subspaces_isInternal
    (fun r => H.component r (k-r)) H.components_isInternal n
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LinearMap.iSupIndep_map (tensorPowerComplexificationEquiv n).symm.toLinearMap
      (tensorPowerComplexificationEquiv n).symm.injective h.submodule_iSupIndep
  · unfold tensorPowerMultiComponent
    rw [← Submodule.map_iSup,h.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ (tensorPowerComplexificationEquiv n).symm.surjective

theorem tensorPowerMultiComponent_le_component (H : PureHodgeStructure V k) (n : ℕ)
    (r : Fin n → ℤ) :
    H.tensorPowerMultiComponent n r ≤
      (H.tensorPower n).component (∑ i,r i) ((n:ℤ)*k-(∑ i,r i)) := by
  rintro y ⟨t,⟨u,rfl⟩,rfl⟩
  induction u using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul,PiTensorProduct.mapIncl,PiTensorProduct.map_tprod]
    exact Submodule.smul_mem _ c
      (H.tensorPower_tprod_mem_component n r (fun i => (x i : Carrier V)) (fun i => (x i).property))
  | add u v hu hv =>
    simpa only [map_add] using Submodule.add_mem _ hu hv
/-- Actual tensor-power components are sums of tensor subspaces of the summed Hodge degree. -/
theorem tensorPower_component (H : PureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    (H.tensorPower n).component p ((n:ℤ)*k-p) =
      ⨆ r : Fin n → ℤ,⨆ (_ : (∑ i,r i)=p),H.tensorPowerMultiComponent n r := by
  let A := fun p : ℤ => (H.tensorPower n).component p ((n:ℤ)*k-p)
  let B := fun p : ℤ => ⨆ r : Fin n → ℤ,⨆ (_ : (∑ i,r i)=p),H.tensorPowerMultiComponent n r
  have hB := groupedFamily_isInternal (H.tensorPowerMultiComponent n)
    (fun r : Fin n → ℤ => ∑ i,r i) (H.tensorPowerMultiComponents_isInternal n)
  have hBA : ∀ p,B p ≤ A p := by
    intro p
    refine iSup_le fun r => iSup_le fun hr => ?_
    have h := H.tensorPowerMultiComponent_le_component n r
    simpa only [hr] using h
  exact (PiTensorFamilies.family_eq_of_le_of_span A B
    (H.tensorPower n).components_independent hBA hB.submodule_iSup_eq_top p).symm

/-- Intrinsic multidegree description of the actual tensor-power Hodge filtration. -/
theorem tensorPower_hodge_step (H : PureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    (H.tensorPower n).hodge.step p =
      ⨆ r : Fin n → ℤ,⨆ (_ : p≤∑ i,r i),H.tensorPowerMultiComponent n r := by
  rw [(H.tensorPower n).step_eq_iSup_components]
  apply le_antisymm
  · refine iSup_le fun q => ?_
    rw [H.tensorPower_component n q.val]
    refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le r (le_iSup_of_le (hr.symm ▸ q.property) le_rfl)
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le ⟨(∑ i,r i),hr⟩ (H.tensorPowerMultiComponent_le_component n r)
private theorem tensorPowerMultiComponent_reindex_le (H : PureHodgeStructure V k)
    (n : ℕ) (e : Equiv.Perm (Fin n)) (r : Fin n → ℤ) :
    (H.tensorPowerMultiComponent n r).map
      ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ) ≤
      (H.tensorPower n).hodge.step (∑ i,r i) := by
  rintro y ⟨t,⟨u,⟨v,rfl⟩,rfl⟩,rfl⟩
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul,PiTensorProduct.mapIncl,PiTensorProduct.map_tprod]
    apply Submodule.smul_mem _ c
    change ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap.baseChange ℂ)
      ((tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ (fun i => (x i : Carrier V)))) ∈ _
    rw [tensorPowerComplexificationEquiv_symm_reindex,PiTensorProduct.reindex_tprod]
    have ht := H.tensorPower_tprod_mem_hodge n (fun i => r (e.symm i))
      (fun i => (x (e.symm i) : Carrier V)) (by
        intro i
        exact H.component_le_step _ _ (x (e.symm i)).property)
    have hs : (∑ i,r (e.symm i))=(∑ i,r i) := e.symm.sum_comp r
    simpa only [hs] using ht
  | add u v hu hv =>
    simpa only [map_add] using Submodule.add_mem _ hu hv

/-- Every actual permutation of rational tensor factors is a pure Hodge morphism. -/
def tensorPowerPermutation (H : PureHodgeStructure V k) (n : ℕ) (e : Equiv.Perm (Fin n)) :
    PureHodgeMorphism (H.tensorPower n) (H.tensorPower n) where
  linear := (PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap
  preserves := by
    intro p
    nth_rw 1 [H.tensorPower_hodge_step n p]
    rw [Submodule.map_iSup]
    refine iSup_le fun r => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hr => ?_
    exact (H.tensorPowerMultiComponent_reindex_le n e r).trans
      ((H.tensorPower n).hodge.antitone hr)
end PureHodgeStructure
end CodexAIGC.MixedHodge