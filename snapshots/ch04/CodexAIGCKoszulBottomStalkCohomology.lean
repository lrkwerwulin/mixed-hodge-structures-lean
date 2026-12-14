import CodexAIGCKoszulIntegerStalk
import CodexAIGCKoszulStalkCokernel
import CodexAIGCKoszulInteriorHomology
import CodexAIGCKoszulTopExteriorExact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulBottomStalkCohomology

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves KoszulIntegerStalk

variable {X : AnalyticManifold}

private def homologyKernel {C : Type*} [Category C] [Abelian C] (S : ShortComplex C)
    (h : S.f = 0) : S.homology ≅ kernel S.g := by
  haveI : IsIso (cokernel.π S.f) := by rw [h]; infer_instance
  exact S.homologyIsoKernelDesc ≪≫
    kernel.mapIso _ S.g (asIso (cokernel.π S.f)).symm (Iso.refl _) (by
      apply (cancel_epi (cokernel.π S.f)).1
      simp)

private theorem belowZero (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    IsZero ((koszulComplex D p).X (-1)) :=
  (koszulModel D p).complex.isZero_extend_X ComplexShape.embeddingUpNat (-1)
    (fun n h => by change (n : ℤ) = -1 at h; omega)

private def unitTerm (A B : ModuleCat ℚ) :
    rationalSymmetricExteriorModule A B 0 0 ≅ ModuleCat.of ℚ ℚ :=
  ((TensorProduct.congr (KoszulTopExteriorExact.degreeZeroEquiv (R := ℚ) (M := A))
    (exteriorPower.zeroEquiv (R := ℚ) (M := B))).trans (TensorProduct.lid ℚ ℚ)).toModuleIso

set_option maxHeartbeats 750000 in
/-- The zero-degree cohomology of the original stalk complex in
positive symmetric degree. -/
theorem positive (D : SimpleNormalCrossingDivisor X) (a : ℕ) (x : X.space) :
    Nonempty (
      moduleSheafStalk ℚ
        ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) 0).obj
          (koszulComplex D (a+1))) x ≅
      rationalSymmetricExteriorModule
        (moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x)
        (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) (a+1) 0) := by
  let G := stalk (X := X) x
  letI : G.Additive := by dsimp only [G, stalk]; infer_instance
  letI : G.IsLeftAdjoint := by dsimp only [G, stalk]; infer_instance
  letI : PreservesFiniteLimits G := by dsimp only [G, stalk]; infer_instance
  haveI : G.PreservesHomology :=
    ((Functor.exact_tfae G).out 3 2).mp
      (show PreservesFiniteLimits G ∧ PreservesFiniteColimits G from ⟨inferInstance, inferInstance⟩)
  let K := koszulComplex D (a+1)
  let S := K.sc' (-1) 0 1
  let R := S.map G
  have hS : S.f = 0 := (belowZero D (a+1)).eq_of_src _ _
  have hR : R.f = 0 := by change G.map S.f = 0; rw [hS, G.map_zero]
  let f := (KoszulRationalExponential.stalk D x).hom
  let d := ModuleCat.ofHom (SymmetricExteriorDifferential.d f a 0)
  let e₀ := integerTermStalk D (a+1) 0 (a+1) (by omega) (by omega) x
  let e₁ := integerTermStalk D (a+1) 1 a (by omega) (by omega) x
  have hw : R.g ≫ e₁.hom = e₀.hom ≫ d :=
    integerDifferential D (a+1) 0 a (by omega) x
  obtain ⟨l⟩ := KoszulInteriorHomology.bottomKernel f a
  let k := KoszulRationalExponential.kernelStalkIso D x
  let c := KoszulRationalExponential.cokernelStalkIso D x
  let n := tensorIso ((SymmetricPowerStalk.power (a+1)).mapIso k.symm)
    ((ExteriorPowerStalk.power 0).mapIso c.symm)
  refine ⟨?_⟩
  change G.obj (K.homology 0) ≅ _
  exact G.mapIso (K.homologyIsoSc' _ _ _ (by simp) (by simp)) ≪≫ (S.mapHomologyIso G).symm ≪≫
    homologyKernel R hR ≪≫ kernel.mapIso R.g d e₀ e₁ hw ≪≫ ModuleCat.kernelIsoKer d ≪≫
    l ≪≫ n

set_option maxHeartbeats 750000 in
/-- At total degree zero the original complex has only its empty tensor term. -/
theorem zero (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    Nonempty (
      moduleSheafStalk ℚ
        ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) 0).obj
          (koszulComplex D 0)) x ≅
      rationalSymmetricExteriorModule
        (moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x)
        (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) 0 0) := by
  let G := stalk (X := X) x
  letI : G.Additive := by dsimp only [G, stalk]; infer_instance
  letI : G.IsLeftAdjoint := by dsimp only [G, stalk]; infer_instance
  letI : PreservesFiniteLimits G := by dsimp only [G, stalk]; infer_instance
  haveI : G.PreservesHomology :=
    ((Functor.exact_tfae G).out 3 2).mp
      (show PreservesFiniteLimits G ∧ PreservesFiniteColimits G from ⟨inferInstance, inferInstance⟩)
  let K := koszulComplex D 0
  let S := K.sc' (-1) 0 1
  let R := S.map G
  have hS : S.f = 0 := (belowZero D 0).eq_of_src _ _
  have hR : R.f = 0 := by change G.map S.f = 0; rw [hS, G.map_zero]
  have hX : IsZero (K.X 1) :=
    ((koszulModel D 0).above 1 (by omega)).of_iso
      ((koszulModel D 0).complex.extendXIso ComplexShape.embeddingUpNat rfl)
  have hS' : S.g = 0 := hX.eq_of_tgt _ _
  have hR' : R.g = 0 := by change G.map S.g = 0; rw [hS', G.map_zero]
  haveI : IsIso (kernel.ι R.g) := by rw [hR']; infer_instance
  let e := integerTermStalk D 0 0 0 (by omega) (by omega) x
  let A := (koszulHolomorphicRational X).stalk x
  let B := (koszulDivisorialRational D).stalk x
  let H := moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x
  let C := moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x
  refine ⟨?_⟩
  change G.obj (K.homology 0) ≅ _
  exact G.mapIso (K.homologyIsoSc' _ _ _ (by simp) (by simp)) ≪≫ (S.mapHomologyIso G).symm ≪≫
    homologyKernel R hR ≪≫ asIso (kernel.ι R.g) ≪≫ e ≪≫ unitTerm A B ≪≫ (unitTerm H C).symm

end CodexAIGC.KoszulBottomStalkCohomology

#print axioms CodexAIGC.KoszulBottomStalkCohomology.positive
#print axioms CodexAIGC.KoszulBottomStalkCohomology.zero
