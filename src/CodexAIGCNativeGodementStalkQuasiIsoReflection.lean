import CodexAIGCNativeGodementStalkSplitting
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso

/-! Actual: all actual stalks jointly reflect quasi-isomorphisms
of short complexes.  Individual stalk functors are not assumed conservative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma stalks_reflect_shortComplex_quasiIso
    {S T : ShortComplex (SheafCategory R X)} (f : S ⟶ T)
    (h : ∀ x : X, ShortComplex.QuasiIso
      ((godementStalkFunctor R X x).mapShortComplex.map f)) :
    ShortComplex.QuasiIso f := by
  letI : IsIso (ShortComplex.homologyMap f) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso
      (ShortComplex.homologyMap f)).mpr
    intro x
    let F := godementStalkFunctor R X x
    letI : ShortComplex.QuasiIso (F.mapShortComplex.map f) := h x
    have hi : IsIso ((S.mapHomologyIso F).hom ≫
        F.map (ShortComplex.homologyMap f)) := by
      rw [← ShortComplex.mapHomologyIso_hom_naturality f F]
      infer_instance
    have hj : IsIso (F.map (ShortComplex.homologyMap f)) :=
      (isIso_comp_left_iff (S.mapHomologyIso F).hom _).mp hi
    exact hj
  exact ⟨inferInstance⟩

end CodexAIGC.MixedHodge.NativeGodement


