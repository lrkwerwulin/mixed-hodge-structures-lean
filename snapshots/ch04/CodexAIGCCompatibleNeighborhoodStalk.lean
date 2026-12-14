import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! A compatible family of isomorphisms on a cofinal neighborhood basis
computes the actual module-valued presheaf stalk. -/
noncomputable section
set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.CompatibleNeighborhoodStalk

variable {R : Type} [Ring R] {X : TopCat}
variable (F : TopCat.Presheaf (ModuleCat R) X) (x : X)

/-- The resulting stalk map sends an element to the germ of its image in
any of the specified neighborhoods. -/
theorem exists_iso {I : Type} [Nonempty I] [Preorder I]
    (U : I → Opens X) (hx : ∀ i, x ∈ U i) (hm : Monotone U)
    (common : ∀ i j : I, ∃ k ≤ i, k ≤ j)
    (cofinal : ∀ (i : I) (V : Opens X), x ∈ V → ∃ j ≤ i, U j ≤ V)
    (A : ModuleCat R) (e : ∀ i, A ≅ F.obj (op (U i)))
    (compatible : ∀ {i j} (h : i ≤ j), (e j).hom ≫ F.map (homOfLE (hm h)).op = (e i).hom) :
    ∃ s : A ≅ F.stalk x, ∀ i, s.hom = (e i).hom ≫ F.germ (U i) x (hx i) := by
  let i₀ : I := Classical.choice inferInstance
  let germ (i : I) := (e i).hom ≫ F.germ (U i) x (hx i)
  have restrict {i j : I} (h : i ≤ j) : germ i = germ j := by
    dsimp only [germ]
    rw [← compatible h, Category.assoc, F.germ_res]
  have hg (i : I) : germ i₀ = germ i := by
    obtain ⟨k, hk₀, hki⟩ := common i₀ i
    exact (restrict hk₀).symm.trans (restrict hki)
  have hinj : Function.Injective (germ i₀).hom := by
    intro a b hab
    change F.germ (U i₀) x (hx i₀) ((e i₀).hom a) =
      F.germ (U i₀) x (hx i₀) ((e i₀).hom b) at hab
    obtain ⟨V, hV, va, vb, heq⟩ := F.germ_eq x (hx i₀) (hx i₀) _ _ hab
    obtain ⟨j, hj, hjV⟩ := cofinal i₀ V hV
    have hrestrict (v : V ⟶ U i₀) :
        ((e i₀).hom ≫ F.map v.op) ≫ F.map (homOfLE hjV).op = (e j).hom := by
      rw [Category.assoc, ← F.map_comp, ← op_comp]
      have he : homOfLE hjV ≫ v = homOfLE (hm hj) := Subsingleton.elim _ _
      rw [he, compatible hj]
    have hr := congrArg (fun z => F.map (homOfLE hjV).op z) heq
    simp only [← ConcreteCategory.comp_apply, hrestrict] at hr
    exact ((ConcreteCategory.isIso_iff_bijective (e j).hom).mp inferInstance).1 hr
  have hsurj : Function.Surjective (germ i₀).hom := by
    intro z
    obtain ⟨V, hV, a, rfl⟩ := F.exists_germ_eq z
    obtain ⟨j, _, hjV⟩ := cofinal i₀ V hV
    obtain ⟨b, hb⟩ := ((ConcreteCategory.isIso_iff_bijective (e j).hom).mp inferInstance).2
      (F.map (homOfLE hjV).op a)
    refine ⟨b, ?_⟩
    rw [hg j]
    change F.germ (U j) x (hx j) ((e j).hom b) = _
    rw [hb]
    exact F.germ_res_apply (homOfLE hjV) x (hx j) a
  letI : IsIso (germ i₀) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
  exact ⟨asIso (germ i₀), hg⟩

end CodexAIGC.CompatibleNeighborhoodStalk

#print axioms CodexAIGC.CompatibleNeighborhoodStalk.exists_iso
