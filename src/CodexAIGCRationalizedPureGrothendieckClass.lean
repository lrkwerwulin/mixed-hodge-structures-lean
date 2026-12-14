import CodexAIGCFieldGradedPureGrothendieck
import CodexAIGCRationalizedMixedAbelian
import CodexAIGCRationalizedMixedHodgeNumbers

/-! The actual rationalization functor of retained coefficient mixed Hodge
modules and its canonical pure Grothendieck class over the coefficient field.
The target here is hs_K for K=R tensor_Z Q. No equivalence with hs_R is
asserted and no field quotient is silently restricted to a finite R-module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable (R : Subring ℝ) [IsNoetherianRing R]
  (K : Type v) [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] (e : K ≃ₐ[R] R ⊗[ℤ] ℚ)

namespace RationalizedMixedHodgeCat

/-- Short exactness retains the original finite R-modules and their torsion. -/
structure ShortExactData {X Y Z : RationalizedMixedHodgeCat.{u} R K e}
    (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  injective : Function.Injective f.linear
  exact : Function.Exact f.linear g.linear
  surjective : Function.Surjective g.linear

def fieldFunctor : RationalizedMixedHodgeCat.{u} R K e ⥤ FieldMixedHodgeCat.{max u v} K where
  obj := fieldObject R K e
  map f := f.fieldMorphism
  map_id X := by
    apply FieldMixedHodgeMorphism.linear_ext
    exact LinearMap.baseChange_id
  map_comp f g := by
    apply FieldMixedHodgeMorphism.linear_ext
    exact LinearMap.baseChange_comp f.linear g.linear

omit [IsNoetherianRing R] [IsScalarTower R K ℂ] in
theorem fieldFunctor_shortExact {X Y Z : RationalizedMixedHodgeCat.{u} R K e}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : ShortExactData R K e f g) :
    FieldMixedHodgeCat.ShortExactData
      ((fieldFunctor R K e).map f) ((fieldFunctor R K e).map g) :=
  ⟨Coefficient.baseChange_injective (K := K) f.linear h.injective,
    Coefficient.baseChange_exact (K := K) h.exact, LinearMap.lTensor_surjective K h.surjective⟩

def fieldPureGrothendieckClass (X : RationalizedMixedHodgeCat.{u} R K e) :
    CoefficientPureGrothendieckGroup.{max u v} K :=
  FieldMixedHodgeCat.pureGrothendieckClass (fieldObject R K e X)

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem fieldPureGrothendieckClass_iso {X Y : RationalizedMixedHodgeCat.{u} R K e}
    (i : X ≅ Y) :
    fieldPureGrothendieckClass R K e X = fieldPureGrothendieckClass R K e Y :=
  FieldMixedHodgeCat.pureGrothendieckClass_iso ((fieldFunctor R K e).mapIso i)

omit [IsNoetherianRing R] [IsScalarTower R K ℂ] in
/-- Actual III-6 after scalar rationalization, retaining arbitrary R exact sequences. -/
theorem fieldPureGrothendieckClass_shortExact
    {X Y Z : RationalizedMixedHodgeCat.{u} R K e} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ShortExactData R K e f g) :
    fieldPureGrothendieckClass R K e Y =
      fieldPureGrothendieckClass R K e X + fieldPureGrothendieckClass R K e Z :=
  FieldMixedHodgeCat.pureGrothendieckClass_shortExact _ _
    (fieldFunctor_shortExact R K e f g h)

end RationalizedMixedHodgeCat
end CodexAIGC.MixedHodge
