import CodexAIGCCh04ModuleSheafStalk
import CodexAIGCFiniteClosedPushforwardRational
import CodexAIGCFiniteSigmaClosedCover
import CodexAIGCNativeFlatSheafExtension
import CodexAIGCNativeScalarExtensionTensor
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Rat
import CodexAIGCKoszulConstructionBase
import CodexAIGCPetersSteenbrinkCh04Sec04LocalAlgebra

/-! The unnumbered Koszul cohomology formula in the proof of Theorem 4.15,
with actual kernels, cokernels, stalks, symmetric powers and exterior powers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

def exponentialRationalSheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  (extend X.space (Int.castRingHom ℚ)).map (exponentialSheaf D)

def rationalSymmetricExteriorModule (A B : ModuleCat ℚ) (a q : ℕ) : ModuleCat ℚ := by
  let M := SymmetricPower ℚ (Fin a) A ⊗[ℚ] ↥(⋀[ℚ]^q B)
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℚ
  exact ModuleCat.of ℚ M

theorem exponentialRational_kernel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (kernel (exponentialRationalSheaf D) ≅ constantSheaf ℚ X.space) := by
  let T := X.space
  let J := Opens.grothendieckTopology T
  let f := Int.castRingHom ℚ
  let hT : IsTerminal (⊤ : Opens T) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  let a := (constantSheafAdj J (ModuleCat ℤ) hT).comp (adjunction T f)
  let b := (ModuleCat.extendRestrictScalarsAdj f).comp (constantSheafAdj J (ModuleCat ℚ) hT)
  let e := (a.leftAdjointUniq b).app (ModuleCat.of ℤ ℤ)
  let u : (ModuleCat.extendScalars f).obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    ((NativeScalarExtension.tensorEquiv (S := ℚ) (ModuleCat.of ℤ ℤ)).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)).toModuleIso
  have hc : (extend T f).obj (constantSheaf ℤ T) ≅ constantSheaf ℚ T :=
    e ≪≫ (CategoryTheory.constantSheaf J (ModuleCat ℚ)).mapIso u
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hflat : f.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  letI := nativeFlatExtension_preservesFiniteLimits T f hflat
  obtain ⟨h⟩ := exponential_kernel D
  exact ⟨(PreservesKernel.iso (extend T f) (exponentialSheaf D)).symm ≪≫
    (extend T f).mapIso h ≪≫ hc⟩

theorem exponentialRational_cokernel {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (cokernel (exponentialRationalSheaf D) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D 1).map).obj
        (constantSheaf ℚ (multipleIntersectionModel D 1).analytic.space)) := by
  let A := multipleIntersectionModel D 1
  let U := FiniteSigmaClosedCover.piece A.underlying
  let E := extend X.space (Int.castRingHom ℚ)
  have hclosed (I : IntersectionIndex D 1) :
      Topology.IsClosedEmbedding (ModuleSheafOpenPieces.inclusion (U I) ≫ A.map).hom :=
    FiniteSigmaClosedCover.closed_restriction A.underlying A.map
      (fun J : IntersectionIndex D 1 => (intersectionInclusion D J.val).hom)
      (fun J => (intersectionSet_closed D J.val).isClosedEmbedding_subtypeVal)
      (by
        intro J z
        change multipleIntersectionMap D 1 (A.underlying (A.underlying.symm ⟨J,z⟩)) = z.val
        rw [A.underlying.apply_symm_apply]
        rfl) I
  obtain ⟨e⟩ := exponential_cokernel D
  obtain ⟨c⟩ := divisorialCharacteristic_iso D
  exact ⟨(PreservesCokernel.iso E (exponentialSheaf D)).symm ≪≫ E.mapIso (e ≪≫ c) ≪≫
    finiteClosedPushforwardConstantRational A.map U
      (FiniteSigmaClosedCover.disjoint A.underlying)
      (FiniteSigmaClosedCover.cover A.underlying) hclosed⟩



end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

