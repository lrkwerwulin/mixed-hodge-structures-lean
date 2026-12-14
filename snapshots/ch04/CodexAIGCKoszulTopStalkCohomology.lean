import CodexAIGCKoszulStalkCokernel
import CodexAIGCKoszulIntegerStalk
import CodexAIGCKoszulTopExteriorExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulTopStalkCohomology

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves KoszulIntegerStalk

variable {X : AnalyticManifold}

private def homologyCokernel {C : Type*} [Category C] [Abelian C] (S : ShortComplex C)
    (h : S.g = 0) : S.homology ≅ cokernel S.f := by
  haveI : IsIso (kernel.ι S.g) := by rw [h]; infer_instance
  exact S.homologyIsoCokernelLift ≪≫
    cokernel.mapIso _ S.f (Iso.refl _) (asIso (kernel.ι S.g)) (by simp)

set_option maxHeartbeats 650000 in
/-- The original rational Koszul complex has the claimed stalk cohomology
in its highest positive degree. -/
theorem top (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    Nonempty (
      moduleSheafStalk ℚ
        ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) (q+1 : ℕ)).obj
          (koszulComplex D (q+1))) x ≅
      rationalSymmetricExteriorModule
        (moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x)
        (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) 0 (q+1)) := by
  let G := stalk (X := X) x
  let K := koszulComplex D (q+1)
  let S := K.sc' (q : ℤ) ((q+1 : ℕ) : ℤ) ((q+2 : ℕ) : ℤ)
  letI : G.Additive := by dsimp only [G, stalk]; infer_instance
  letI : G.IsLeftAdjoint := by dsimp only [G, stalk]; infer_instance
  letI : PreservesFiniteLimits G := by dsimp only [G, stalk]; infer_instance
  let R := S.map G
  have h₀ : (ComplexShape.up ℤ).prev ((q+1 : ℕ) : ℤ) = (q : ℤ) := by simp
  have h₁ : (ComplexShape.up ℤ).next ((q+1 : ℕ) : ℤ) = ((q+2 : ℕ) : ℤ) := by
    simp [Nat.cast_add, add_assoc]
  have hz : IsZero (K.X ((q+2 : ℕ) : ℤ)) :=
    ((koszulModel D (q+1)).above (q+2) (by omega)).of_iso
      ((koszulModel D (q+1)).complex.extendXIso ComplexShape.embeddingUpNat rfl)
  have hS : S.g = 0 := hz.eq_of_tgt _ _
  have hR : R.g = 0 := by
    change G.map S.g = 0
    rw [hS, G.map_zero]
  haveI : G.PreservesHomology :=
    ((Functor.exact_tfae G).out 3 2).mp
      (show PreservesFiniteLimits G ∧ PreservesFiniteColimits G from ⟨inferInstance, inferInstance⟩)
  let A := (koszulHolomorphicRational X).stalk x
  let B := (koszulDivisorialRational D).stalk x
  let C := moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x
  let H := moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x
  let f := (KoszulRationalExponential.stalk D x).hom
  let d := SymmetricExteriorDifferential.d f 0 q
  let e₀ := integerTermStalk D (q+1) q 1 (by omega) (by omega) x
  let e₁ := integerTermStalk D (q+1) (q+1) 0 (by omega) (by omega) x
  let n := (KoszulTopExteriorExact.topTerm (R := ℚ) (M := A) (N := B) q).toModuleIso
  let n' := (KoszulTopExteriorExact.topTerm (R := ℚ) (M := H) (N := C) q).toModuleIso
  let d' := ModuleCat.ofHom ((KoszulTopExteriorExact.topTerm q).toLinearMap.comp d)
  have hw : R.f ≫ (e₁ ≪≫ n).hom = e₀.hom ≫ d' := by
    change G.map (K.d (q : ℤ) ((q+1 : ℕ) : ℤ)) ≫ e₁.hom ≫ n.hom = e₀.hom ≫ d'
    rw [← Category.assoc, integerDifferential D (q+1) q 0 (by omega) x, Category.assoc]
    rfl
  let g := ModuleCat.ofHom (exteriorPower.map (q+1) f.range.mkQ)
  let hc := ModuleCat.isColimitCokernelCofork d' g
    (KoszulTopExteriorExact.exact_top f q)
    (exteriorPower.map_surjective (n := q+1) f.range.mkQ_surjective)
  refine ⟨?_⟩
  change G.obj (K.homology ((q+1 : ℕ) : ℤ)) ≅ _
  exact G.mapIso (K.homologyIsoSc' _ _ _ h₀ h₁) ≪≫ (S.mapHomologyIso G).symm ≪≫
    homologyCokernel R hR ≪≫ cokernel.mapIso R.f d' e₀ (e₁ ≪≫ n) hw ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit (parallelPair d' 0)) hc ≪≫
    (ExteriorPowerStalk.power (q+1)).mapIso (KoszulRationalExponential.cokernelStalkIso D x).symm ≪≫
    n'.symm

end CodexAIGC.KoszulTopStalkCohomology

#print axioms CodexAIGC.KoszulTopStalkCohomology.top
