import CodexAIGCGradedDetection

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem filteredGradedMap_range (W : IncreasingFiltration K V)
    (T : IncreasingFiltration K U) (f : V →ₗ[K] U)
    (h : ∀ n, (W.step n).map f ≤ T.step n) (n : ℤ) :
    LinearMap.range (filteredGradedMap W T f h n) =
      (((W.step n).map f).comap (T.step n).subtype).map
        (gradedClass (T.step n) (T.step (n-1))) := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := (relativeSubspace (W.step n) (W.step (n-1))).mkQ_surjective x
    refine ⟨⟨f v.val,h n ⟨v.val,v.property,rfl⟩⟩,⟨v.val,v.property,rfl⟩,rfl⟩
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨v,hv,he⟩ := hx
    refine ⟨gradedClass (W.step n) (W.step (n-1)) ⟨v,hv⟩,?_⟩
    change gradedClass (T.step n) (T.step (n-1)) ⟨f v,_⟩ =
      gradedClass (T.step n) (T.step (n-1)) x
    congr 1
    exact Subtype.ext he

end CodexAIGC.MixedHodge