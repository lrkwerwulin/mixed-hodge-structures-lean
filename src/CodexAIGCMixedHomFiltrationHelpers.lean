import CodexAIGCMixedStrictness
import CodexAIGCPureTensor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite internal decompositions and the actual dual row spaces. -/
noncomputable section
open scoped DirectSum TensorProduct
namespace CodexAIGC.MixedHodge
namespace InternalDualRows
variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
  [Fintype ι] [DecidableEq ι]

def projection (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) (i : ι) : M →ₗ[K] A i :=
  (DirectSum.component K ι (fun i => A i) i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA).symm.toLinearMap

omit [Fintype ι] in
@[simp] theorem projection_self (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (i : ι) (x : A i) : projection A hA i x.val = x :=
  hA.ofBijective_coeLinearMap_same x

omit [Fintype ι] in
theorem projection_other (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (i j : ι) (hji : j ≠ i) (x : A j) : projection A hA i x.val = 0 :=
  hA.ofBijective_coeLinearMap_of_ne hji x

def row (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) (i : ι) :
    Submodule K (Module.Dual K M) := LinearMap.range (projection A hA i).dualMap

omit [Fintype ι] in
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module K N]
    (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) (f g : M →ₗ[K] N)
    (h : ∀ i (x : A i), f x.val = g x.val) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := hA.surjective x
  induction t using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i x => simpa only [DirectSum.coeAddMonoidHom_of] using h i x

theorem dual_sum_projection (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (a : Module.Dual K M) :
    ∑ i : ι, (a.comp (A i).subtype).comp (projection A hA i) = a := by
  apply linearMap_ext A hA
  intro j x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
  rw [Finset.sum_eq_single j]
  · rw [projection_self]
  · intro i _ hji
    rw [projection_other A hA i j (Ne.symm hji) x]
    simp
  · simp

theorem rows_iSup_eq_top (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) :
    ⨆ i, row A hA i = ⊤ := by
  apply top_unique
  intro a _
  rw [← dual_sum_projection A hA a]
  apply Submodule.sum_mem
  intro i _
  exact (le_iSup (row A hA) i) ⟨a.comp (A i).subtype, rfl⟩

omit [Fintype ι] in
theorem row_le_annihilator (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (i j : ι) (hij : i ≠ j) : row A hA i ≤ (A j).dualAnnihilator := by
  rintro a ⟨f, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro x hx
  change f (projection A hA i x) = 0
  rw [projection_other A hA i j (Ne.symm hij) ⟨x, hx⟩, map_zero]

omit [Fintype ι] in
theorem rows_iSupIndep (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) :
    iSupIndep (row A hA) := by
  rw [iSupIndep_def]
  intro i
  have hother : (⨆ j, ⨆ (_ : j ≠ i), row A hA j) ≤ (A i).dualAnnihilator :=
    iSup_le fun j => iSup_le fun hji => row_le_annihilator A hA j i hji
  apply Disjoint.mono_right hother
  rw [Submodule.disjoint_def]
  rintro a ⟨f, rfl⟩ ha
  have hf : f = 0 := by
    apply LinearMap.ext
    intro x
    have h := (Submodule.mem_dualAnnihilator _).mp ha x.val x.property
    change f (projection A hA i x.val) = 0 at h
    simpa only [projection_self, LinearMap.zero_apply] using h
  rw [hf, map_zero]

theorem rows_isInternal (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) :
    DirectSum.IsInternal (row A hA) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (rows_iSupIndep A hA) (rows_iSup_eq_top A hA)

theorem annihilator_subfamily (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (s : Set ι) : (⨆ i ∈ s, A i).dualAnnihilator = ⨆ i ∉ s, row A hA i := by
  apply le_antisymm
  · intro a ha
    rw [← dual_sum_projection A hA a]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · have hz : a.comp (A i).subtype = 0 := by
        apply LinearMap.ext
        intro x
        have hle : A i ≤ ⨆ j ∈ s, A j := le_iSup_of_le i (le_iSup_of_le hi le_rfl)
        exact (Submodule.mem_dualAnnihilator _).mp ha x.val
          (hle x.property)
      rw [hz, LinearMap.zero_comp]
      exact Submodule.zero_mem _
    · have hle : row A hA i ≤ ⨆ j ∉ s, row A hA j :=
        le_iSup_of_le i (le_iSup_of_le hi le_rfl)
      exact hle ⟨a.comp (A i).subtype, rfl⟩
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rw [Submodule.dualAnnihilator_iSup_eq]
    refine le_iInf fun j => ?_
    rw [Submodule.dualAnnihilator_iSup_eq]
    refine le_iInf fun hj => row_le_annihilator A hA i j ?_
    intro hij
    exact hi (hij ▸ hj)

variable {N : Type*} [AddCommGroup N] [Module K N]

theorem map_sum_projection (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (f : M →ₗ[K] N) : ∑ i : ι, (f.comp (A i).subtype).comp (projection A hA i) = f := by
  apply linearMap_ext A hA
  intro j x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
  rw [Finset.sum_eq_single j]
  · rw [projection_self]
  · intro i _ hji
    rw [projection_other A hA i j (Ne.symm hji) x]
    simp
  · simp

end InternalDualRows

section TensorFactorization
variable {K M N A B : Type*} [Field K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]

omit [FiniteDimensional K N] [FiniteDimensional K B] in
theorem tensorHom_naturality (q : M →ₗ[K] A) (f : B →ₗ[K] N) (t : Module.Dual K A ⊗[K] B) :
    dualTensorHomEquiv K M N (TensorProduct.map q.dualMap f t) =
      f.comp ((dualTensorHomEquiv K A B t).comp q) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, LinearMap.add_comp, LinearMap.comp_add]
  | tmul a b =>
    apply LinearMap.ext
    intro x
    simp [dualTensorHomEquiv, LinearMap.dualMap, Module.Dual.transpose, LinearMap.comp_apply]

omit [FiniteDimensional K N] in
theorem tensorHom_factor_mem (q : M →ₗ[K] A) (f : A →ₗ[K] N)
    (P : Submodule K M) (T : Submodule K N) (hq : P ≤ LinearMap.ker q)
    (hf : ∀ x, f x ∈ T) :
    (dualTensorHomEquiv K M N).symm (f.comp q) ∈ tensorSubspace P.dualAnnihilator T := by
  let qD : Module.Dual K A →ₗ[K] P.dualAnnihilator := q.dualMap.codRestrict _ (by
    intro a
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    change a (q x) = 0
    rw [hq hx, map_zero])
  let fT := f.codRestrict T hf
  let t := (dualTensorHomEquiv K A T).symm fT
  refine ⟨TensorProduct.map qD (LinearMap.id : T →ₗ[K] T) t, ?_⟩
  apply (dualTensorHomEquiv K M N).injective
  rw [LinearEquiv.apply_symm_apply]
  have he : TensorProduct.mapIncl P.dualAnnihilator T
      (TensorProduct.map qD (LinearMap.id : T →ₗ[K] T) t) =
        TensorProduct.map q.dualMap T.subtype t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  change dualTensorHomEquiv K M N (TensorProduct.mapIncl P.dualAnnihilator T
    (TensorProduct.map qD (LinearMap.id : T →ₗ[K] T) t)) = _
  rw [he, tensorHom_naturality, show dualTensorHomEquiv K A T t = fT from
    (dualTensorHomEquiv K A T).apply_symm_apply fT]
  rfl

end TensorFactorization

section FilteredFactorization
variable {K M N ι : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [AddCommGroup N] [Module K N]
  [Fintype ι] [DecidableEq ι]

theorem tensorHom_mem_iSup_of_factors (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (f : M →ₗ[K] N) (P : ι → Submodule K M) (T : ι → Submodule K N)
    (hq : ∀ i, P i ≤ LinearMap.ker (InternalDualRows.projection A hA i))
    (hf : ∀ i (x : A i), f x.val ∈ T i) :
    (dualTensorHomEquiv K M N).symm f ∈ ⨆ i, tensorSubspace (P i).dualAnnihilator (T i) := by
  rw [← InternalDualRows.map_sum_projection A hA f, map_sum]
  apply Submodule.sum_mem
  intro i _
  apply le_iSup (fun i => tensorSubspace (P i).dualAnnihilator (T i)) i
  exact tensorHom_factor_mem (InternalDualRows.projection A hA i) (f.comp (A i).subtype)
    (P i) (T i) (hq i) (hf i)

theorem tensorHom_decreasing_reverse (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (wt : ι → ℤ) (F : ℤ → Submodule K M) (G : ℤ → Submodule K N)
    (hF : ∀ s, F s = ⨆ i, ⨆ (_ : s ≤ wt i), A i) (r : ℤ) (f : M →ₗ[K] N)
    (hf : ∀ s x, x ∈ F s → f x ∈ G (s+r)) :
    (dualTensorHomEquiv K M N).symm f ∈
      ⨆ i : ℤ, tensorSubspace (F (1-i)).dualAnnihilator (G (r-i)) := by
  have hq : ∀ i, F (wt i+1) ≤ LinearMap.ker (InternalDualRows.projection A hA i) := by
    intro i
    rw [hF]
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    rw [LinearMap.mem_ker]
    exact InternalDualRows.projection_other A hA i j (by intro h; subst j; omega) ⟨x,hx⟩
  have hm := tensorHom_mem_iSup_of_factors A hA f (fun i => F (wt i+1))
    (fun i => G (wt i+r)) hq (by
      intro i x
      apply hf (wt i) x.val
      rw [hF]
      have hle : A i ≤ ⨆ j, ⨆ (_ : wt i ≤ wt j), A j :=
        le_iSup_of_le i (le_iSup_of_le le_rfl le_rfl)
      exact hle x.property)
  have hle : (⨆ i, tensorSubspace (F (wt i+1)).dualAnnihilator (G (wt i+r))) ≤
      ⨆ j : ℤ, tensorSubspace (F (1-j)).dualAnnihilator (G (r-j)) := by
    refine iSup_le fun i => ?_
    have h1 : 1-(-wt i)=wt i+1 := by omega
    have h2 : r-(-wt i)=wt i+r := by omega
    exact le_iSup_of_le (-wt i) (by rw [h1,h2])
  exact hle hm

theorem tensorHom_increasing_reverse (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (wt : ι → ℤ) (F : ℤ → Submodule K M) (G : ℤ → Submodule K N)
    (hF : ∀ s, F s = ⨆ i, ⨆ (_ : wt i ≤ s), A i) (r : ℤ) (f : M →ₗ[K] N)
    (hf : ∀ s x, x ∈ F s → f x ∈ G (s+r)) :
    (dualTensorHomEquiv K M N).symm f ∈
      ⨆ i : ℤ, tensorSubspace (F (-i-1)).dualAnnihilator (G (r-i)) := by
  have hq : ∀ i, F (wt i-1) ≤ LinearMap.ker (InternalDualRows.projection A hA i) := by
    intro i
    rw [hF]
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    rw [LinearMap.mem_ker]
    exact InternalDualRows.projection_other A hA i j (by intro h; subst j; omega) ⟨x,hx⟩
  have hm := tensorHom_mem_iSup_of_factors A hA f (fun i => F (wt i-1))
    (fun i => G (wt i+r)) hq (by
      intro i x
      apply hf (wt i) x.val
      rw [hF]
      have hle : A i ≤ ⨆ j, ⨆ (_ : wt j ≤ wt i), A j :=
        le_iSup_of_le i (le_iSup_of_le le_rfl le_rfl)
      exact hle x.property)
  have hle : (⨆ i, tensorSubspace (F (wt i-1)).dualAnnihilator (G (wt i+r))) ≤
      ⨆ j : ℤ, tensorSubspace (F (-j-1)).dualAnnihilator (G (r-j)) := by
    refine iSup_le fun i => ?_
    have h1 : -(-wt i)-1=wt i-1 := by omega
    have h2 : r-(-wt i)=wt i+r := by omega
    exact le_iSup_of_le (-wt i) (by rw [h1,h2])
  exact hle hm

end FilteredFactorization

section ArbitraryInternalFamily
variable {K M N ι : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [AddCommGroup N] [Module K N] [DecidableEq ι]

omit [FiniteDimensional K M] [DecidableEq ι] in
theorem nonzero_subfamily_iSup (A : ι → Submodule K M) (s : Set ι) :
    (⨆ i : {i // A i ≠ ⊥}, ⨆ (_ : i.val ∈ s), A i.val) = ⨆ i ∈ s, A i := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le i.val (le_iSup_of_le hi le_rfl)
  · refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases hz : A i = ⊥
    · rw [hz]; exact bot_le
    · exact le_iSup_of_le ⟨i,hz⟩ (le_iSup_of_le hi le_rfl)

theorem tensorHom_decreasing_reverse_internal (A : ι → Submodule K M)
    (hA : DirectSum.IsInternal A) (wt : ι → ℤ)
    (F : ℤ → Submodule K M) (G : ℤ → Submodule K N)
    (hF : ∀ s, F s = ⨆ i, ⨆ (_ : s ≤ wt i), A i) (r : ℤ) (f : M →ₗ[K] N)
    (hf : ∀ s x, x ∈ F s → f x ∈ G (s+r)) :
    (dualTensorHomEquiv K M N).symm f ∈
      ⨆ i : ℤ, tensorSubspace (F (1-i)).dualAnnihilator (G (r-i)) := by
  have hfin : {i | A i ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hA.submodule_iSupIndep
  letI : Fintype {i // A i ≠ ⊥} := hfin.fintype
  apply tensorHom_decreasing_reverse (fun i : {i // A i ≠ ⊥} => A i.val)
    (DirectSum.isInternal_ne_bot_iff.mpr hA) (fun i => wt i.val) F G ?_ r f hf
  intro s
  have h := nonzero_subfamily_iSup A {i | s ≤ wt i}
  simp only [Set.mem_setOf_eq] at h
  rw [h]
  exact hF s

theorem tensorHom_increasing_reverse_internal (A : ι → Submodule K M)
    (hA : DirectSum.IsInternal A) (wt : ι → ℤ)
    (F : ℤ → Submodule K M) (G : ℤ → Submodule K N)
    (hF : ∀ s, F s = ⨆ i, ⨆ (_ : wt i ≤ s), A i) (r : ℤ) (f : M →ₗ[K] N)
    (hf : ∀ s x, x ∈ F s → f x ∈ G (s+r)) :
    (dualTensorHomEquiv K M N).symm f ∈
      ⨆ i : ℤ, tensorSubspace (F (-i-1)).dualAnnihilator (G (r-i)) := by
  have hfin : {i | A i ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hA.submodule_iSupIndep
  letI : Fintype {i // A i ≠ ⊥} := hfin.fintype
  apply tensorHom_increasing_reverse (fun i : {i // A i ≠ ⊥} => A i.val)
    (DirectSum.isInternal_ne_bot_iff.mpr hA) (fun i => wt i.val) F G ?_ r f hf
  intro s
  have h := nonzero_subfamily_iSup A {i | wt i ≤ s}
  simp only [Set.mem_setOf_eq] at h
  rw [h]
  exact hF s

end ArbitraryInternalFamily

section TensorSubspaceMap
variable {K M N M' N' : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup M'] [Module K M']
  [AddCommGroup N'] [Module K N']

theorem tensorSubspace_map_le_of_preserves (P : Submodule K M) (Q : Submodule K N)
    (P' : Submodule K M') (Q' : Submodule K N') (f : M →ₗ[K] M') (g : N →ₗ[K] N')
    (hf : ∀ x, x ∈ P → f x ∈ P') (hg : ∀ x, x ∈ Q → g x ∈ Q') :
    (tensorSubspace P Q).map (TensorProduct.map f g) ≤ tensorSubspace P' Q' := by
  let fP : P →ₗ[K] P' := (f.domRestrict P).codRestrict P' (fun x => hf x.val x.property)
  let gQ : Q →ₗ[K] Q' := (g.domRestrict Q).codRestrict Q' (fun x => hg x.val x.property)
  rintro x ⟨t, ⟨u, rfl⟩, rfl⟩
  refine ⟨TensorProduct.map fP gQ u, ?_⟩
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rfl

end TensorSubspaceMap
end CodexAIGC.MixedHodge
