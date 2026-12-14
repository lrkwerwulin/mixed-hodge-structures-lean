import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCNativeGodementAugmentationMono
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.FieldGodementInjective
open MixedHodge.NativeGodement MixedHodge.NativeModuleSheaves
open MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [Field R] (S : TopCat)

private theorem module_injective (M : ModuleCat R) : Injective M where
  factors g f hf := by
    have hinj := (ModuleCat.mono_iff_injective f).mp hf
    obtain ⟨s, hs⟩ := f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨ModuleCat.ofHom (g.hom ∘ₗ s), ?_⟩
    ext x
    exact congrArg g.hom (LinearMap.congr_fun hs x)

private theorem degree_zero_injective (A : ModuleSheaf R S) :
    Injective ((degreeZeroFunctor R S).obj A) := by
  let B (x : S) := (pointFunctor R S x).obj A
  letI (x : S) : Injective (B x) := by
    let M := (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).obj A.obj
    change Injective ((skyscraperSheafFunctor (C := ModuleCat R) x).obj M)
    letI : Injective M := module_injective R M
    letI := skyscraper_preservesInjectives R S x
    exact Functor.injective_obj (skyscraperSheafFunctor (C := ModuleCat R) x) M
  apply Injective.of_iso (piObjIso (pointFunctor R S) A).symm
  change Injective (∏ᶜ B)
  constructor
  intro X Y g f hf
  letI := hf
  refine ⟨Pi.lift (fun x => Injective.factorThru (g ≫ Pi.π B x) f), ?_⟩
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, Pi.lift_π, Injective.comp_factorThru]

theorem isKInjective (A : ModuleSheaf R S) :
    (extendNat ((resolutionFunctor R S).obj A)).IsKInjective := by
  let C := (resolutionFunctor R S).obj A
  let E := extendNat C
  letI : E.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff E 0).mpr (fun i hi => C.isZero_extend_X
      ComplexShape.embeddingUpNat i (fun n h => by
        change (n : ℤ) = i at h
        omega))
  letI (i : ℤ) : Injective (E.X i) := by
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      apply Injective.of_iso (C.extendXIso ComplexShape.embeddingUpNat rfl).symm
      change Injective ((degreeZeroFunctor R S).obj ((quotientIterFunctor R S n).obj A))
      exact degree_zero_injective R S _
    · exact ((CochainComplex.isStrictlyGE_iff E 0).mp inferInstance i (by omega)).injective
  exact CochainComplex.isKInjective_of_injective E 0

end CodexAIGC.FieldGodementInjective

#print axioms CodexAIGC.FieldGodementInjective.isKInjective
