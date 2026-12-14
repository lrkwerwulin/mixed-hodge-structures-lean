import CodexAIGCRealHodgeCategories

noncomputable section
open scoped DirectSum
namespace CodexAIGC.MixedHodge.InternalFamily
variable {K M N ι : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [DecidableEq ι]

def equivalence (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) :
    (⨁ i,A i) ≃ₗ[K] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA

def projection (A : ι → Submodule K M) (hA : DirectSum.IsInternal A) (i : ι) : M →ₗ[K] M :=
  (A i).subtype.comp ((DirectSum.component K ι (fun i => A i) i).comp
    (equivalence A hA).symm.toLinearMap)

theorem projection_component (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (i j : ι) (x : A j) : projection A hA i x = if i=j then (x : M) else 0 := by
  classical
  have hx : (equivalence A hA).symm (x : M) = DirectSum.of (fun j => A j) j x := by
    apply (equivalence A hA).injective
    simp [equivalence,DirectSum.coeLinearMap_of]
  change (((equivalence A hA).symm (x : M)) i : M) = _
  rw [hx]
  change (((DFinsupp.single j x : ⨁ l,A l) i) : M) = _
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem linear_ext (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    {f g : M →ₗ[K] N} (h : ∀ i,∀ x : A i,f x=g x) : f=g := by
  have he : f.comp (equivalence A hA).toLinearMap = g.comp (equivalence A hA).toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simpa [equivalence,DirectSum.lof_eq_of] using h i x
  ext x
  obtain ⟨y,rfl⟩ := (equivalence A hA).surjective x
  exact congrArg (fun l : (⨁ i,A i) →ₗ[K] N => l y) he

theorem projection_map (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : M →ₗ[K] N) (hf : ∀ i,(A i).map f ≤ B i) (i : ι) :
    (projection B hB i).comp f = f.comp (projection A hA i) := by
  apply linear_ext A hA
  intro j x
  have hx : f x ∈ B j := hf j ⟨x,x.property,rfl⟩
  change projection B hB i (f x) = f (projection A hA i x)
  rw [projection_component A hA i j x,
    projection_component B hB i j ⟨f x,hx⟩]
  split_ifs <;> simp

theorem kernel_span (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : M →ₗ[K] N) (hf : ∀ i,(A i).map f ≤ B i) :
    (⨆ i,A i ⊓ LinearMap.ker f) = LinearMap.ker f := by
  classical
  apply le_antisymm (iSup_le fun i => inf_le_right)
  intro x hx
  let d := (equivalence A hA).symm x
  have hxsum : x = DFinsupp.sum d (fun i (y : A i) => (y : M)) := by
    rw [← DirectSum.coeLinearMap_eq_dfinsuppSum]
    exact ((equivalence A hA).apply_symm_apply x).symm
  rw [hxsum,DFinsupp.sum]
  apply Submodule.sum_mem
  intro i hi
  apply le_iSup (fun i => A i ⊓ LinearMap.ker f) i
  refine ⟨(d i).property,?_⟩
  change f (projection A hA i x)=0
  have he := congrArg (fun l : M →ₗ[K] N => l x) (projection_map A B hA hB f hf i)
  change projection B hB i (f x) = f (projection A hA i x) at he
  rw [show f x=0 from hx,map_zero] at he
  exact he.symm

theorem projection_span (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (P : Submodule K M) (hP : ∀ i,∀ x∈P,projection A hA i x∈P) :
    (⨆ i,A i ⊓ P)=P := by
  classical
  apply le_antisymm (iSup_le fun i => inf_le_right)
  intro x hx
  let d := (equivalence A hA).symm x
  have hxsum : x = DFinsupp.sum d (fun i (y : A i) => (y : M)) := by
    rw [← DirectSum.coeLinearMap_eq_dfinsuppSum]
    exact ((equivalence A hA).apply_symm_apply x).symm
  rw [hxsum,DFinsupp.sum]
  apply Submodule.sum_mem
  intro i hi
  exact le_iSup (fun i => A i ⊓ P) i ⟨(d i).property,hP i x hx⟩

theorem map_comap_range (j : N →ₗ[K] M) (P : Submodule K M) :
    (P.comap j).map j=P ⊓ LinearMap.range j := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨hy,⟨y,rfl⟩⟩
  · rintro ⟨hx,y,rfl⟩; exact ⟨y,hx,rfl⟩

theorem comap_isInternal (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (j : N →ₗ[K] M) (hj : Function.Injective j)
    (hspan : (⨆ i,A i ⊓ LinearMap.range j)=LinearMap.range j) :
    DirectSum.IsInternal (fun i => (A i).comap j) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    apply Submodule.disjoint_def.mpr
    intro x hx hxsum
    have hsum : (⨆ k,⨆ (_ : k≠i),(A k).comap j).map j ≤ ⨆ k,⨆ (_ : k≠i),A k := by
      simp only [Submodule.map_iSup]
      exact iSup₂_mono fun k _ => Submodule.map_comap_le _ _
    apply hj
    rw [map_zero]
    exact Submodule.disjoint_def.mp (hA.submodule_iSupIndep i) (j x) hx
      (hsum ⟨x,hxsum,rfl⟩)
  · apply Submodule.map_injective_of_injective hj
    rw [Submodule.map_iSup,Submodule.map_top]
    simpa only [map_comap_range] using hspan

theorem projection_mem (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (i : ι) (x : M) : projection A hA i x∈A i :=
  ((equivalence A hA).symm x i).property

theorem projection_other_sum (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (i : ι) {x : M} (hx : x ∈ ⨆ j,⨆ (_ : j≠i),A j) : projection A hA i x=0 := by
  have hle : (⨆ j,⨆ (_ : j≠i),A j) ≤ LinearMap.ker (projection A hA i) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro y hy
    change projection A hA i y=0
    simpa [hj,Ne.symm hj] using projection_component A hA i j ⟨y,hy⟩
  exact hle hx

theorem quotient_isInternal (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (q : M →ₗ[K] N) (hq : Function.Surjective q)
    (hker : ∀ i,∀ x∈LinearMap.ker q,projection A hA i x∈LinearMap.ker q) :
    DirectSum.IsInternal (fun i => (A i).map q) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    apply Submodule.disjoint_def.mpr
    rintro x ⟨a,ha,rfl⟩ hx
    have he : (⨆ j,⨆ (_ : j≠i),(A j).map q)=
        (⨆ j,⨆ (_ : j≠i),A j).map q := by simp only [Submodule.map_iSup]
    rw [he] at hx
    obtain ⟨b,hb,hab⟩ := hx
    have hk : a-b∈LinearMap.ker q := by change q (a-b)=0; rw [map_sub,hab,sub_self]
    have hp := hker i (a-b) hk
    have hai : projection A hA i a=a := by
      simpa using projection_component A hA i i ⟨a,ha⟩
    rw [map_sub,hai,projection_other_sum A hA i hb,sub_zero] at hp
    exact hp
  · rw [← Submodule.map_iSup,hA.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ hq

end CodexAIGC.MixedHodge.InternalFamily