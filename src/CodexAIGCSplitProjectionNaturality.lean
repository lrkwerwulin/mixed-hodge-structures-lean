import Mathlib.Algebra.DirectSum.Decomposition

/-! Projections derived from genuine internal decompositions commute with
componentwise linear maps. Kernels and invariant images therefore respect
these decompositions; the projection relations are proved, not postulated. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.SplitProjection
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [DecidableEq ι]

def projection (A : ι → Submodule K V) (hA : DirectSum.IsInternal A) (i : ι) :
    Module.End K V := by
  letI := hA.chooseDecomposition
  exact {
    toFun := fun x => (DirectSum.decompose A x i : V)
    map_add' := fun x y => by simp [DirectSum.decompose_add]
    map_smul' := fun r x => by
      rw [DirectSum.decompose_smul]
      change ((r • (DirectSum.decompose A x i) : A i) : V) = r • (DirectSum.decompose A x i : V)
      rfl }

theorem projection_mem (A : ι → Submodule K V) (hA : DirectSum.IsInternal A)
    (i : ι) (x : V) : projection A hA i x ∈ A i := by
  letI := hA.chooseDecomposition
  exact (DirectSum.decompose A x i).property

theorem projection_of_mem (A : ι → Submodule K V) (hA : DirectSum.IsInternal A)
    (i : ι) {x : V} (hx : x ∈ A i) : projection A hA i x=x := by
  letI := hA.chooseDecomposition
  exact DirectSum.decompose_of_mem_same A hx

theorem projection_of_mem_ne (A : ι → Submodule K V) (hA : DirectSum.IsInternal A)
    (i j : ι) (hji : j≠i) {x : V} (hx : x ∈ A j) : projection A hA i x=0 := by
  letI := hA.chooseDecomposition
  exact DirectSum.decompose_of_mem_ne A hx hji

theorem naturality (A : ι → Submodule K V) (B : ι → Submodule K W)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : V →ₗ[K] W) (hf : ∀ i,∀ x ∈ A i,f x ∈ B i) (i : ι) :
    (projection B hB i).comp f = f.comp (projection A hA i) := by
  letI := hA.chooseDecomposition
  apply DirectSum.decompose_lhom_ext A
  intro j
  apply LinearMap.ext
  intro x
  change projection B hB i (f (x : V)) = f (projection A hA i (x : V))
  by_cases hji : j=i
  · subst j
    rw [projection_of_mem A hA i x.property,projection_of_mem B hB i (hf i x x.property)]
  · rw [projection_of_mem_ne A hA i j hji x.property,
      projection_of_mem_ne B hB i j hji (hf j x x.property),map_zero]

theorem kernel_stable_projection (A : ι → Submodule K V) (B : ι → Submodule K W)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : V →ₗ[K] W) (hf : ∀ i,∀ x ∈ A i,f x ∈ B i)
    (i : ι) {x : V} (hx : x ∈ LinearMap.ker f) :
    projection A hA i x ∈ LinearMap.ker f := by
  apply LinearMap.mem_ker.mpr
  have h := LinearMap.congr_fun (naturality A B hA hB f hf i) x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero] at h
  exact h.symm

theorem image_inf_eq (A : ι → Submodule K V) (B : ι → Submodule K W)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : V →ₗ[K] W) (hf : ∀ i,∀ x ∈ A i,f x ∈ B i)
    (P : Submodule K V) (hP : ∀ i,∀ x ∈ P,projection A hA i x ∈ P) (i : ι) :
    (P ⊓ A i).map f = P.map f ⊓ B i := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨Submodule.mem_map_of_mem hx.1,hf i x hx.2⟩
  · rintro y ⟨⟨x,hx,hxy⟩,hy⟩
    refine ⟨projection A hA i x,⟨hP i x hx,projection_mem A hA i x⟩,?_⟩
    have h := LinearMap.congr_fun (naturality A B hA hB f hf i) x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hxy,projection_of_mem B hB i hy] at h
    exact h.symm

end CodexAIGC.MixedHodge.SplitProjection