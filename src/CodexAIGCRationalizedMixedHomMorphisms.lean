import CodexAIGCRationalizedMixedHomEvaluation
import CodexAIGCFieldMixedHomMorphisms
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
variable {V U V' U' : Type*}
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup V'] [Module R V'] [Module.Finite R V']
  [AddCommGroup U'] [Module R U'] [Module.Finite R U']

def retainedHomMap (f : V' →ₗ[R] V) (g : U →ₗ[R] U') :
    (V →ₗ[R] U) →ₗ[R] (V' →ₗ[R] U') where
  toFun a := g.comp (a.comp f)
  map_add' a b := by ext x; simp
  map_smul' z a := by ext x; simp

omit [IsNoetherianRing R] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower R K ℂ]
  [Module.Finite R V] [Module.Finite R U] [Module.Finite R V'] [Module.Finite R U'] in
theorem retainedHomMap_field_naturality
    [Module.FinitePresentation R V] [Module.FinitePresentation R V']
    (f : V' →ₗ[R] V) (g : U →ₗ[R] U') (a : K ⊗[R] (V →ₗ[R] U)) :
    Coefficient.fieldHomBaseChangeEquiv ((retainedHomMap f g).baseChange K a) =
      fieldHomMap (f.baseChange K) (g.baseChange K)
        (Coefficient.fieldHomBaseChangeEquiv a) := by
  apply LinearMap.ext
  intro x
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul z a =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w x =>
      simp [LinearMap.baseChange_tmul, Coefficient.fieldHomBaseChangeEquiv_tmul_apply,
        retainedHomMap, fieldHomMap]

namespace RationalizedCoefficientMixedHodgeMorphism
variable {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
  {H' : RationalizedCoefficientMixedHodgeStructure R K e V'}
  {G' : RationalizedCoefficientMixedHodgeStructure R K e U'}

def homMap (f : RationalizedCoefficientMixedHodgeMorphism H' H)
    (g : RationalizedCoefficientMixedHodgeMorphism G G') :
    RationalizedCoefficientMixedHodgeMorphism (H.hom G) (H'.hom G') := by
  letI : Module.FinitePresentation R V := Module.finitePresentation_of_finite R V
  letI : Module.FinitePresentation R V' := Module.finitePresentation_of_finite R V'
  let es := Coefficient.fieldHomBaseChangeEquiv (R := R) (K := K) (V := V) (U := U)
  let et := Coefficient.fieldHomBaseChangeEquiv (R := R) (K := K) (V := V') (U := U')
  let t := ((H'.fieldHodge.hom G'.fieldHodge).transportInv et).comp
    ((FieldMixedHodgeMorphism.homMap f.fieldMorphism g.fieldMorphism).comp
      ((H.fieldHodge.hom G.fieldHodge).transportMap es))
  apply ofFieldMap (retainedHomMap f.linear g.linear) t
  apply LinearMap.ext
  intro x
  apply et.injective
  change et (et.symm (fieldHomMap (f.linear.baseChange K) (g.linear.baseChange K) (es x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (retainedHomMap_field_naturality f.linear g.linear x).symm

omit [IsScalarTower R K ℂ] in
@[simp] theorem homMap_linear (f : RationalizedCoefficientMixedHodgeMorphism H' H)
    (g : RationalizedCoefficientMixedHodgeMorphism G G') :
    (homMap f g).linear = retainedHomMap f.linear g.linear := rfl

omit [IsScalarTower R K ℂ] in
@[simp] theorem homMap_id (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (G : RationalizedCoefficientMixedHodgeStructure R K e U) :
    homMap (id H) (id G) = id (H.hom G) := by
  apply linear_ext
  apply LinearMap.ext
  intro a
  rfl

variable {V'' U'' : Type*} [AddCommGroup V''] [Module R V''] [Module.Finite R V'']
  [AddCommGroup U''] [Module R U''] [Module.Finite R U'']
  {H'' : RationalizedCoefficientMixedHodgeStructure R K e V''}
  {G'' : RationalizedCoefficientMixedHodgeStructure R K e U''}

omit [IsScalarTower R K ℂ] in
@[simp] theorem homMap_comp (f : RationalizedCoefficientMixedHodgeMorphism H' H)
    (f' : RationalizedCoefficientMixedHodgeMorphism H'' H')
    (g : RationalizedCoefficientMixedHodgeMorphism G G')
    (g' : RationalizedCoefficientMixedHodgeMorphism G' G'') :
    homMap (f.comp f') (g'.comp g) = (homMap f' g').comp (homMap f g) := by
  apply linear_ext
  apply LinearMap.ext
  intro a
  rfl
end RationalizedCoefficientMixedHodgeMorphism
end CodexAIGC.MixedHodge