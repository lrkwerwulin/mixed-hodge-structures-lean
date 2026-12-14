import CodexAIGCKoszulExponentialRaw
import CodexAIGCRationalModuleTensor
import CodexAIGCNativeScalarExtensionTensor
import CodexAIGCNativeFlatSheafExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.KoszulRationalExponential

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeModuleSheaves MixedHodge.NativeScalarExtension

variable {X : AnalyticManifold}

private abbrev coefficients : ModuleCat ℤ ⥤ ModuleCat ℚ := ModuleCat.extendScalars (Int.castRingHom ℚ)

private def holomorphicIso (X : AnalyticManifold) :
    holomorphicIntegerPresheaf X ⋙ coefficients ≅ koszulHolomorphicRational X := by
  refine NatIso.ofComponents (fun V =>
    ((tensorEquiv (S := ℚ) ((holomorphicIntegerPresheaf X).obj V)).trans
      (RationalModuleTensor.iso (M := HolomorphicFunction X V.unop))).toModuleIso) ?_
  intro U V j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let A := holomorphicIntegerPresheaf X
  let eU := tensorEquiv (S := ℚ) (A.obj U)
  let eV := tensorEquiv (S := ℚ) (A.obj V)
  change RationalModuleTensor.iso (M := HolomorphicFunction X V.unop)
      (eV (coefficients.map (A.map j) z)) =
    (koszulHolomorphicRational X).map j
      (RationalModuleTensor.iso (M := HolomorphicFunction X U.unop) (eU z))
  have h := tensorEquiv_naturality (S := ℚ) (A.map j) z
  change eV (coefficients.map (A.map j) z) = (A.map j).hom.baseChange ℚ (eU z) at h
  rw [h]
  let b := (A.map j).hom.baseChange ℚ
  let u := ((koszulHolomorphicRational X).map j).hom
  let c₀ := RationalModuleTensor.iso (M := HolomorphicFunction X U.unop)
  let c₁ := RationalModuleTensor.iso (M := HolomorphicFunction X V.unop)
  have hL : c₁.toLinearMap.comp b = u.comp c₀.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r f
    change c₁ ((A.map j).hom.baseChange ℚ (r ⊗ₜ[ℤ] f)) = u (c₀ (r ⊗ₜ[ℤ] f))
    simp only [c₀, c₁, LinearMap.baseChange_tmul, RationalModuleTensor.iso_tmul]
    exact (u.map_smul r f).symm
  exact LinearMap.congr_fun hL (eU z)

private def divisorialIso (D : SimpleNormalCrossingDivisor X) :
    groupCompletionPresheaf (divisorialMonoidSheaf D) ⋙ coefficients ≅
      koszulDivisorialRational D := by
  let A := groupCompletionPresheaf (divisorialMonoidSheaf D)
  refine NatIso.ofComponents (fun V => (tensorEquiv (S := ℚ) (A.obj V)).toModuleIso) ?_
  intro U V j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact tensorEquiv_naturality (S := ℚ) (A.map j) z

private theorem presheaf_comm (D : SimpleNormalCrossingDivisor X) :
    (holomorphicIso X).hom ≫ raw D =
      Functor.whiskerRight (exponentialPresheaf D) coefficients ≫ (divisorialIso D).hom := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let A := holomorphicIntegerPresheaf X
  let B := groupCompletionPresheaf (divisorialMonoidSheaf D)
  let eU := tensorEquiv (S := ℚ) (A.obj V)
  let eV := tensorEquiv (S := ℚ) (B.obj V)
  let u := (exponentialPresheaf D).app V
  change exponentialRationalRaw D V.unop
      (RationalModuleTensor.iso (M := HolomorphicFunction X V.unop) (eU z)) =
    eV (coefficients.map u z)
  have h := tensorEquiv_naturality (S := ℚ) u z
  change eV (coefficients.map u z) = u.hom.baseChange ℚ (eU z) at h
  rw [h]
  let c := RationalModuleTensor.iso (M := HolomorphicFunction X V.unop)
  have hL : (exponentialRationalRaw D V.unop).comp c.toLinearMap = u.hom.baseChange ℚ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r f
    change exponentialRationalRaw D V.unop (c (r ⊗ₜ[ℤ] f)) = u.hom.baseChange ℚ (r ⊗ₜ[ℤ] f)
    simp only [c, RationalModuleTensor.iso_tmul, LinearMap.baseChange_tmul, map_smul]
    change r • ((1 : ℚ) ⊗ₜ[ℤ] exponentialRaw D V.unop f) =
      r ⊗ₜ[ℤ] exponentialRaw D V.unop f
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact LinearMap.congr_fun hL (eU z)

private abbrev J (X : AnalyticManifold) := Opens.grothendieckTopology X.space

private def extensionSheafIso (A : X.space.Presheaf (ModuleCat ℤ)) :
    (extend X.space (Int.castRingHom ℚ)).obj ((presheafToSheaf (J X) (ModuleCat ℤ)).obj A) ≅
      (presheafToSheaf (J X) (ModuleCat ℚ)).obj (A ⋙ coefficients) :=
  (presheafToSheafCompComposeAndSheafifyIso (J X) coefficients).app A

def holomorphicSheafIso (X : AnalyticManifold) :
    (extend X.space (Int.castRingHom ℚ)).obj (holomorphicIntegerSheaf X) ≅
      (presheafToSheaf (J X) (ModuleCat ℚ)).obj (koszulHolomorphicRational X) :=
  extensionSheafIso (holomorphicIntegerPresheaf X) ≪≫
    (presheafToSheaf (J X) (ModuleCat ℚ)).mapIso (holomorphicIso X)

def divisorialSheafIso (D : SimpleNormalCrossingDivisor X) :
    (extend X.space (Int.castRingHom ℚ)).obj (groupCompletionSheaf (divisorialMonoidSheaf D)) ≅
      (presheafToSheaf (J X) (ModuleCat ℚ)).obj (koszulDivisorialRational D) :=
  extensionSheafIso (groupCompletionPresheaf (divisorialMonoidSheaf D)) ≪≫
    (presheafToSheaf (J X) (ModuleCat ℚ)).mapIso (divisorialIso D)

/-- The normalized presheaf exponential sheafifies to the original scalar-extended exponential. -/
theorem sheaf_comm (D : SimpleNormalCrossingDivisor X) :
    (holomorphicSheafIso X).hom ≫ (presheafToSheaf (J X) (ModuleCat ℚ)).map (raw D) =
      (extend X.space (Int.castRingHom ℚ)).map (exponentialSheaf D) ≫ (divisorialSheafIso D).hom := by
  let H := presheafToSheaf (J X) (ModuleCat ℚ)
  let u := exponentialPresheaf D
  let A := holomorphicIntegerPresheaf X
  let B := groupCompletionPresheaf (divisorialMonoidSheaf D)
  have n :
      (extend X.space (Int.castRingHom ℚ)).map (exponentialSheaf D) ≫
        (extensionSheafIso B).hom =
      (extensionSheafIso A).hom ≫ H.map (Functor.whiskerRight u coefficients) :=
    (presheafToSheafCompComposeAndSheafifyIso (J X) coefficients).hom.naturality u
  change ((extensionSheafIso A).hom ≫ H.map (holomorphicIso X).hom) ≫ H.map (raw D) =
    (extend X.space (Int.castRingHom ℚ)).map (exponentialSheaf D) ≫
      ((extensionSheafIso B).hom ≫ H.map (divisorialIso D).hom)
  rw [Category.assoc, ← H.map_comp, presheaf_comm D, H.map_comp, ← Category.assoc, ← n,
    Category.assoc]

end CodexAIGC.KoszulRationalExponential

#print axioms CodexAIGC.KoszulRationalExponential.sheaf_comm
