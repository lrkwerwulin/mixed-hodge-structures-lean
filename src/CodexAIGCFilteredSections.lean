import CodexAIGCFiltrationSplitting
import CodexAIGCFilteredLinearMap
import Mathlib.Algebra.Module.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.DecreasingFiltration
open scoped DirectSum
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]
variable (F : DecreasingFiltration K V) (G : DecreasingFiltration K U)
  (f : V →ₗ[K] U) (hs : Function.Surjective f)
  (ht : ∀ p, CodexAIGC.FilteredLinearMap.Strict f (F.step p) (G.step p))

def restrictedMap (p : ℤ) : F.step p →ₗ[K] G.step p where
  toFun x := ⟨f x, (ht p).preserves x.property⟩
  map_add' x y := Subtype.ext (f.map_add x y)
  map_smul' c x := Subtype.ext (f.map_smul c x)

include hs in
theorem restrictedMap_surjective (p : ℤ) :
    Function.Surjective (restrictedMap F G f ht p) := by
  intro y
  obtain ⟨x,hx,hxy⟩ := (ht p).lift (show y.val ∈ LinearMap.range f from hs y.val) y.property
  exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

def stepSection (p : ℤ) : G.step p →ₗ[K] F.step p :=
  Classical.choose ((restrictedMap F G f ht p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (restrictedMap_surjective F G f hs ht p)))

theorem stepSection_rightInverse (p : ℤ) :
    (restrictedMap F G f ht p).comp (stepSection F G f hs ht p)=LinearMap.id :=
  Classical.choose_spec ((restrictedMap F G f ht p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (restrictedMap_surjective F G f hs ht p)))

def layerSection (p : ℤ) : G.layer p →ₗ[K] V :=
  (F.step p).subtype.comp ((stepSection F G f hs ht p).comp
    (show G.layer p →ₗ[K] G.step p from
      { toFun := fun x => ⟨x.val,G.layer_le_step p x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }))

theorem layerSection_rightInverse (p : ℤ) (x : G.layer p) :
    f (layerSection F G f hs ht p x)=x.val := by
  exact congrArg Subtype.val (LinearMap.congr_fun
    (stepSection_rightInverse F G f hs ht p) ⟨x.val,G.layer_le_step p x.property⟩)

theorem layerSection_mem (p : ℤ) (x : G.layer p) :
    layerSection F G f hs ht p x ∈ F.step p :=
  (stepSection F G f hs ht p ⟨x.val,G.layer_le_step p x.property⟩).property

def filteredSection : U →ₗ[K] V :=
  (DirectSum.toModule K ℤ V (layerSection F G f hs ht)).comp G.decompositionEquiv.symm.toLinearMap

@[simp] theorem filteredSection_layer (p : ℤ) (x : G.layer p) :
    filteredSection F G f hs ht x.val=layerSection F G f hs ht p x := by
  have hx : G.decompositionEquiv.symm x.val=DirectSum.of (fun p : ℤ => G.layer p) p x := by
    apply G.decompositionEquiv.injective
    simp
  change DirectSum.toModule K ℤ V (layerSection F G f hs ht)
    (G.decompositionEquiv.symm x.val)=_
  rw [hx]
  simpa only [DirectSum.lof_eq_of] using
    (DirectSum.toModule_lof (M := fun p : ℤ => G.layer p)
      (φ := layerSection F G f hs ht) K p x)

theorem filteredSection_rightInverse :
    f.comp (filteredSection F G f hs ht)=LinearMap.id := by
  have hh : (⨆ p : ℤ, G.layer p) ≤
      LinearMap.ker (f.comp (filteredSection F G f hs ht)-LinearMap.id) := by
    apply iSup_le
    intro p x hx
    change f (filteredSection F G f hs ht x)-x=0
    rw [filteredSection_layer F G f hs ht p ⟨x,hx⟩,
      layerSection_rightInverse F G f hs ht p ⟨x,hx⟩,sub_self]
  rw [G.layers_span] at hh
  ext x
  exact sub_eq_zero.mp (hh (Submodule.mem_top : x ∈ (⊤ : Submodule K U)))

theorem filteredSection_preserves (p : ℤ) :
    (G.step p).map (filteredSection F G f hs ht) ≤ F.step p := by
  rw [G.step_eq_iSup_layers p,Submodule.map_iSup]
  apply iSup_le
  intro r y hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [filteredSection_layer F G f hs ht r.val ⟨x,hx⟩]
  exact F.antitone r.property (layerSection_mem F G f hs ht r.val ⟨x,hx⟩)
end CodexAIGC.MixedHodge.DecreasingFiltration




