import CodexAIGCKoszulStalkCokernel
import CodexAIGCKoszulIntegerStalk
import CodexAIGCKoszulInteriorHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory

namespace CodexAIGC.KoszulInteriorStalkCohomology

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves KoszulIntegerStalk

variable {X : AnalyticManifold}

set_option maxHeartbeats 750000 in
/-- The cohomology of the original Koszul complex on a stalk in every positive
degree strictly below its highest degree. -/
theorem interior (D : SimpleNormalCrossingDivisor X) (a q : ℕ) (x : X.space) :
    Nonempty (
      moduleSheafStalk ℚ
        ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) (q+1 : ℕ)).obj
          (koszulComplex D (q+a+2))) x ≅
      rationalSymmetricExteriorModule
        (moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x)
        (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) (a+1) (q+1)) := by
  let G := stalk (X := X) x
  letI : G.Additive := by dsimp only [G, stalk]; infer_instance
  letI : G.IsLeftAdjoint := by dsimp only [G, stalk]; infer_instance
  letI : PreservesFiniteLimits G := by dsimp only [G, stalk]; infer_instance
  haveI : G.PreservesHomology :=
    ((Functor.exact_tfae G).out 3 2).mp
      (show PreservesFiniteLimits G ∧ PreservesFiniteColimits G from ⟨inferInstance, inferInstance⟩)
  let p := q+a+2
  let K := koszulComplex D p
  let S := K.sc' (q : ℤ) ((q+1 : ℕ) : ℤ) ((q+2 : ℕ) : ℤ)
  let R := S.map G
  let f := (KoszulRationalExponential.stalk D x).hom
  let T := KoszulInteriorHomology.shortComplex f a q
  let e₀ : R.X₁ ≅ T.X₁ := integerTermStalk D p q (a+1+1) (by dsimp [p]; omega) (by dsimp [p]; omega) x
  let e₁ : R.X₂ ≅ T.X₂ := integerTermStalk D p (q+1) (a+1) (by dsimp [p]; omega) (by dsimp [p]; omega) x
  let e₂ : R.X₃ ≅ T.X₃ := integerTermStalk D p (q+2) a (by dsimp [p]; omega) (by dsimp [p]; omega) x
  let e : R ≅ T := ShortComplex.isoMk e₀ e₁ e₂
    (integerDifferential D p q (a+1) (by dsimp [p]; omega) x).symm
    (integerDifferential D p (q+1) a (by dsimp [p]; omega) x).symm
  have h₀ : (ComplexShape.up ℤ).prev ((q+1 : ℕ) : ℤ) = (q : ℤ) := by simp
  have h₁ : (ComplexShape.up ℤ).next ((q+1 : ℕ) : ℤ) = ((q+2 : ℕ) : ℤ) := by
    simp [Nat.cast_add, add_assoc]
  obtain ⟨l⟩ := KoszulInteriorHomology.homology f a q
  let k := KoszulRationalExponential.kernelStalkIso D x
  let c := KoszulRationalExponential.cokernelStalkIso D x
  let n := tensorIso ((SymmetricPowerStalk.power (a+1)).mapIso k.symm)
    ((ExteriorPowerStalk.power (q+1)).mapIso c.symm)
  refine ⟨?_⟩
  change G.obj (K.homology ((q+1 : ℕ) : ℤ)) ≅ _
  exact G.mapIso (K.homologyIsoSc' _ _ _ h₀ h₁) ≪≫ (S.mapHomologyIso G).symm ≪≫
    ShortComplex.homologyMapIso e ≪≫ l ≪≫ n

end CodexAIGC.KoszulInteriorStalkCohomology

#print axioms CodexAIGC.KoszulInteriorStalkCohomology.interior
