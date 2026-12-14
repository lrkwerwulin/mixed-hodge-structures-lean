import CodexAIGCRealHodgeWeightParts
import CodexAIGCBifilteredStrictness

noncomputable section
namespace CodexAIGC.MixedHodge.RealHodgeStructure
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def weightComponent (H : RealHodgeStructure V) (k p : ℤ) :
    Submodule ℂ (Carrier (H.weightPart k)) :=
  (H.component (p,k-p)).comap ((H.weightPart k).subtype.baseChange ℂ)

theorem weightPartComplexEquiv_val (H : RealHodgeStructure V) (k : ℤ)
    (x : Carrier (H.weightPart k)) :
    (H.weightPartComplexEquiv k x : Carrier V) =
      (H.weightPart k).subtype.baseChange ℂ x := rfl

private theorem restrictedWeight_isInternal (H : RealHodgeStructure V) (k : ℤ) :
    DirectSum.IsInternal (fun p : ℤ =>
      (H.component (p,k-p)).comap (H.complexWeight k).subtype) := by
  have hs := DirectSum.isInternal_biSup_submodule_of_iSupIndep
    {i : ℤ × ℤ | i.1 + i.2 = k}
    (H.components_independent.comp Subtype.val_injective)
  change DirectSum.IsInternal (fun i : {i : ℤ × ℤ // i.1 + i.2 = k} =>
    (H.component i.val).comap (H.complexWeight k).subtype) at hs
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact hs.submodule_iSupIndep.comp (f := fun p : ℤ =>
      (⟨(p,k-p),by simp⟩ : {i : ℤ × ℤ // i.1 + i.2 = k}))
      (by intro p q h; exact congrArg (fun i => i.val.1) h)
  · apply top_unique
    rw [← hs.submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    obtain ⟨⟨p,q⟩,hi⟩ := i
    have hq : q=k-p := by change p+q=k at hi; omega
    subst q
    exact le_iSup (fun r : ℤ => (H.component (r,k-r)).comap (H.complexWeight k).subtype) p
theorem weightComponents_isInternal (H : RealHodgeStructure V) (k : ℤ) :
    DirectSum.IsInternal (H.weightComponent k) := by
  have h := H.restrictedWeight_isInternal k
  have he : H.weightComponent k = fun p =>
      ((H.component (p,k-p)).comap (H.complexWeight k).subtype).map
        (H.weightPartComplexEquiv k).symm.toLinearMap := by
    funext p
    rw [← Submodule.comap_equiv_eq_map_symm]
    ext x
    rfl
  rw [he]
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LinearMap.iSupIndep_map _ (H.weightPartComplexEquiv k).symm.injective
      h.submodule_iSupIndep
  · rw [← Submodule.map_iSup,h.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ (H.weightPartComplexEquiv k).symm.surjective

theorem weightComponent_conjugate (H : RealHodgeStructure V) (k p : ℤ) :
    conjSubmodule (H.weightComponent k p) = H.weightComponent k (k-p) := by
  ext x
  rw [mem_conjSubmodule]
  change ((H.weightPart k).subtype.baseChange ℂ) (conj x) ∈ H.component (p,k-p) ↔
    ((H.weightPart k).subtype.baseChange ℂ) x ∈ H.component (k-p,k-(k-p))
  rw [baseChange_conj]
  have h := H.conjugate (k-p) p
  have hh : k-(k-p)=p := by omega
  rw [hh,← h,mem_conjSubmodule]
  simp

def weightPureDecomposition (H : RealHodgeStructure V) (k : ℤ) :
    RealHodgeDecomposition (H.weightPart k) k where
  component := H.weightComponent k
  internal := H.weightComponents_isInternal k
  conjugate := H.weightComponent_conjugate k

def weightPure (H : RealHodgeStructure V) (k : ℤ) :
    RealPureHodgeStructure (H.weightPart k) k := (H.weightPureDecomposition k).toPure

theorem weightComponent_map (H : RealHodgeStructure V) (k p : ℤ) :
    (H.weightComponent k p).map ((H.weightPart k).subtype.baseChange ℂ) =
      H.component (p,k-p) := by
  apply le_antisymm (Submodule.map_comap_le _ _)
  intro x hx
  have hc : H.component (p,k-p) ≤ H.complexWeight k :=
    le_iSup_of_le (p,k-p) (le_iSup_of_le (by simp) le_rfl)
  have hw : x ∈ H.complexWeight k := hc hx
  rw [← H.weightPart_complexification k] at hw
  obtain ⟨y,hy⟩ := hw
  exact ⟨y,by change ((H.weightPart k).subtype.baseChange ℂ) y ∈ H.component (p,k-p); simpa [hy] using hx,hy⟩

theorem weightPure_component (H : RealHodgeStructure V) (k p : ℤ) :
    (H.weightPure k).component p (k-p) = H.weightComponent k p :=
  (H.weightPureDecomposition k).toPure_component p

theorem weightPure_hodge_map (H : RealHodgeStructure V) (k p : ℤ) :
    ((H.weightPure k).hodge.step p).map ((H.weightPart k).subtype.baseChange ℂ) =
      H.hodge.step p ⊓ H.complexWeight k := by
  change (⨆ r : ℤ,⨆ (_ : p ≤ r),H.weightComponent k r).map _ = _
  simp only [Submodule.map_iSup,H.weightComponent_map]
  change _ = (⨆ i : ℤ × ℤ,⨆ (_ : p ≤ i.1),H.component i) ⊓
    (⨆ i : ℤ × ℤ,⨆ (_ : i.1 + i.2 = k),H.component i)
  have hs := splitFamily_biSup_inf H.component H.components_independent
    {i | p ≤ i.1} {i | i.1 + i.2 = k}
  change (⨆ i : ℤ × ℤ,⨆ (_ : p ≤ i.1),H.component i) ⊓
    (⨆ i : ℤ × ℤ,⨆ (_ : i.1 + i.2 = k),H.component i) = _ at hs
  rw [hs]
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup_of_le (r,k-r) (le_iSup_of_le ⟨hr,by simp⟩ le_rfl)
  · refine iSup_le fun i => iSup_le fun hi => ?_
    have hq : i.2=k-i.1 := by
      have hk : i.1 + i.2 = k := hi.2
      omega
    rw [show i=(i.1,k-i.1) by ext <;> simp [hq]]
    exact le_iSup_of_le i.1 (le_iSup_of_le hi.1 le_rfl)

theorem weightPure_hodge_step (H : RealHodgeStructure V) (k p : ℤ) :
    (H.weightPure k).hodge.step p =
      (H.hodge.step p).comap ((H.weightPart k).subtype.baseChange ℂ) := by
  have hi : Function.Injective ((H.weightPart k).subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (H.weightPart k).subtype
      Subtype.val_injective
  rw [← Submodule.comap_map_eq_of_injective hi ((H.weightPure k).hodge.step p),
    H.weightPure_hodge_map,Submodule.comap_inf]
  have hw : (H.complexWeight k).comap ((H.weightPart k).subtype.baseChange ℂ)=⊤ := by
    rw [← H.weightPart_complexification k]
    apply top_unique
    intro x _
    exact ⟨x,rfl⟩
  rw [hw,inf_top_eq]

def weightInclusion (H : RealHodgeStructure V) (k : ℤ) :
    RealHodgeMorphism (ofPure (H.weightPure k)) H where
  linear := (H.weightPart k).subtype
  preserves := by
    intro i
    change ((H.weightPure k).component i.1 i.2).map _ ≤ H.component i
    by_cases hi : i.1 + i.2 = k
    · have hq : i.2=k-i.1 := by omega
      have he : i=(i.1,k-i.1) := by ext <;> simp [hq]
      rw [he,H.weightPure_component,H.weightComponent_map]
    · rw [(H.weightPure k).component_off_weight _ _ hi,Submodule.map_bot]
      exact bot_le

end CodexAIGC.MixedHodge.RealHodgeStructure