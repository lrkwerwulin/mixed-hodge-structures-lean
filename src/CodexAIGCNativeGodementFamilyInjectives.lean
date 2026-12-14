import CodexAIGCNativeGodementFamilyAdjunction
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! Actual: discrete module families have enough actual injectives,
constructed component by component. This supplies genuine resolutions
to the product-skyscraper acyclicity criterion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u v

instance discreteFunctor_injective {C : Type v} [Category C] [Abelian C]
    {ι : Type u} (J : ι → C) [∀ i, Injective (J i)] :
    Injective (Discrete.functor J) where
  factors g f hf := by
    letI := hf
    letI (i : Discrete ι) : Injective ((Discrete.functor J).obj i) := by
      change Injective (J i.as)
      infer_instance
    let h := Discrete.natTrans (fun i => Injective.factorThru (g.app i) (f.app i))
    refine ⟨h, ?_⟩
    ext i
    exact Injective.comp_factorThru (g.app i) (f.app i)

def discreteInjectivePresentation {C : Type v} [Category C] [Abelian C]
    [EnoughInjectives C] {ι : Type u} (A : Discrete ι ⥤ C) :
    InjectivePresentation A := by
  let P (i : ι) : InjectivePresentation (A.obj (Discrete.mk i)) :=
    (EnoughInjectives.presentation (A.obj (Discrete.mk i))).some
  refine
    { J := Discrete.functor (fun i => (P i).J)
      injective := by
        letI : ∀ i, Injective ((P i).J) := fun i => (P i).injective
        infer_instance
      f := Discrete.natTrans (fun i => (P i.as).f)
      mono := ?_ }
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro i
  exact (P i.as).mono

instance discreteFunctorCategory_enoughInjectives {C : Type v} [Category C] [Abelian C]
    [EnoughInjectives C] (ι : Type u) : EnoughInjectives (Discrete ι ⥤ C) where
  presentation A := ⟨discreteInjectivePresentation A⟩

instance moduleFamily_hasInjectiveResolutions (R : Type u) [Ring R] (X : TopCat.{u}) :
    HasInjectiveResolutions (ModuleFamily R X) := by
  infer_instance

end CodexAIGC.MixedHodge.NativeGodement

