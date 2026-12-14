import CodexAIGCSheafSupportExtension

/-! A locally finite family of global sections can be summed using sheaf
gluing. Local finiteness is expressed by an open cover and finite sets of
indices outside which the restricted sections vanish. No global sum is
part of that input. -/
noncomputable section
open CategoryTheory TopCat TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SheafLocallyFiniteSum
universe u
variable {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
variable {ι κ : Type u}

theorem finite_sum_eq_of_vanishing [DecidableEq ι]
    {A : Type u} [AddCommGroup A] (a : ι → A) (s t : Finset ι)
    (hs : ∀ i ∉ s, a i = 0) (ht : ∀ i ∉ t, a i = 0) :
    ∑ i ∈ s, a i = ∑ i ∈ t, a i := by
  have hsu : ∑ i ∈ s, a i = ∑ i ∈ s ∪ t, a i := by
    apply Finset.sum_subset (Finset.subset_union_left)
    intro i _ hi
    exact hs i hi
  have htu : ∑ i ∈ t, a i = ∑ i ∈ s ∪ t, a i := by
    apply Finset.sum_subset (Finset.subset_union_right)
    intro i _ hi
    exact ht i hi
  exact hsu.trans htu.symm

theorem restriction_comp {U V W : Opens X} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : F.obj.obj (op W)) :
    F.obj.map (homOfLE hUV).op (F.obj.map (homOfLE hVW).op s) =
      F.obj.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

theorem exists_locally_finite_sum [DecidableEq ι]
    (s : ι → F.obj.obj (op (⊤ : Opens X)))
    (U : κ → Opens X) (hcover : (⊤ : Opens X) ≤ iSup U)
    (indices : κ → Finset ι)
    (hvanish : ∀ k i, i ∉ indices k →
      F.obj.map (homOfLE (le_top : U k ≤ ⊤)).op (s i) = 0) :
    ∃! total : F.obj.obj (op (⊤ : Opens X)),
      ∀ k, F.obj.map (homOfLE (le_top : U k ≤ ⊤)).op total =
        ∑ i ∈ indices k, F.obj.map (homOfLE (le_top : U k ≤ ⊤)).op (s i) := by
  let a : ∀ k, F.obj.obj (op (U k)) := fun k =>
    ∑ i ∈ indices k, F.obj.map (homOfLE (le_top : U k ≤ ⊤)).op (s i)
  have hc : TopCat.Presheaf.IsCompatible F.obj U a := by
    intro k l
    change F.obj.map (homOfLE inf_le_left).op (a k) =
      F.obj.map (homOfLE inf_le_right).op (a l)
    simp only [a,map_sum]
    simp only [restriction_comp]
    apply finite_sum_eq_of_vanishing
    · intro i hi
      rw [← restriction_comp F inf_le_left le_top]
      rw [hvanish k i hi]
      exact map_zero _
    · intro i hi
      rw [← restriction_comp F inf_le_right le_top]
      rw [hvanish l i hi]
      exact map_zero _
  exact F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hcover a hc

end CodexAIGC.MixedHodge.SheafLocallyFiniteSum

