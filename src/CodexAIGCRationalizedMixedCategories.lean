import CodexAIGCRationalizedMixedMorphisms
import CodexAIGCFieldHodgeLinearCategory
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable (R : Subring ℝ) [IsNoetherianRing R]
  (K : Type*) [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] (e : K ≃ₐ[R] R ⊗[ℤ] ℚ)
namespace RationalizedCoefficientMixedHodgeMorphism
variable {R K e} {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem linear_ext {f g : RationalizedCoefficientMixedHodgeMorphism H G}
    (h : f.linear=g.linear) : f=g := by
  cases f; cases g; cases h; rfl
instance : Zero (RationalizedCoefficientMixedHodgeMorphism H G) where
  zero := {
    linear := 0
    weight_preserves := by intro n; simp
    hodge_preserves := by intro p; simp }
instance : Add (RationalizedCoefficientMixedHodgeMorphism H G) where
  add f g := {
    linear := f.linear+g.linear
    weight_preserves := by
      intro n
      simpa only [FieldMixedHodgeMorphism.linear_add,fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,LinearMap.baseChange_add]
        using (f.fieldMorphism+g.fieldMorphism).weight_preserves n
    hodge_preserves := by
      intro p
      simpa only [FieldMixedHodgeMorphism.linear_add,fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,LinearMap.baseChange_add]
        using (f.fieldMorphism+g.fieldMorphism).hodge_preserves p }
instance : Neg (RationalizedCoefficientMixedHodgeMorphism H G) where
  neg f := {
    linear := -f.linear
    weight_preserves := by
      intro n
      have h := (-f.fieldMorphism).weight_preserves n
      change (H.fieldHodge.weight.step n).map (-f.linear.baseChange K) ≤ G.fieldHodge.weight.step n at h
      simpa only [fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,LinearMap.baseChange_neg] using h
    hodge_preserves := by
      intro p
      have h := (-f.fieldMorphism).hodge_preserves p
      change (H.fieldHodge.hodge.step p).map ((-f.linear.baseChange K).baseChange ℂ) ≤ G.fieldHodge.hodge.step p at h
      simpa only [fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,LinearMap.baseChange_neg] using h }
instance : Sub (RationalizedCoefficientMixedHodgeMorphism H G) where
  sub f g := {
    linear := f.linear-g.linear
    weight_preserves := by
      intro n
      have h := (f.fieldMorphism-g.fieldMorphism).weight_preserves n
      change (H.fieldHodge.weight.step n).map (f.linear.baseChange K-g.linear.baseChange K) ≤ G.fieldHodge.weight.step n at h
      simpa only [fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,LinearMap.baseChange_sub] using h
    hodge_preserves := by
      intro p
      have h := (f.fieldMorphism-g.fieldMorphism).hodge_preserves p
      change (H.fieldHodge.hodge.step p).map ((f.linear.baseChange K-g.linear.baseChange K).baseChange ℂ) ≤ G.fieldHodge.hodge.step p at h
      simpa only [fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,LinearMap.baseChange_sub] using h }
instance : SMul ℕ (RationalizedCoefficientMixedHodgeMorphism H G) where
  smul n f := {
    linear := n • f.linear
    weight_preserves := by
      intro j
      have h1 : (n • f.linear).baseChange K=n • f.linear.baseChange K :=
        map_nsmul (LinearMap.baseChangeHom R K V U) n f.linear
      have h := (n • f.fieldMorphism).weight_preserves j
      change (H.fieldHodge.weight.step j).map (n • f.linear.baseChange K) ≤ G.fieldHodge.weight.step j at h
      simpa only [RationalizedCoefficientMixedHodgeStructure.weight,h1] using h
    hodge_preserves := by
      intro p
      have h1 : (n • f.linear).baseChange K=n • f.linear.baseChange K :=
        map_nsmul (LinearMap.baseChangeHom R K V U) n f.linear
      have h := (n • f.fieldMorphism).hodge_preserves p
      change (H.fieldHodge.hodge.step p).map ((n • f.linear.baseChange K).baseChange ℂ) ≤ G.fieldHodge.hodge.step p at h
      simpa only [h1] using h }
instance : SMul ℤ (RationalizedCoefficientMixedHodgeMorphism H G) where
  smul n f := {
    linear := n • f.linear
    weight_preserves := by
      intro j
      have h1 : (n • f.linear).baseChange K=n • f.linear.baseChange K :=
        map_zsmul (LinearMap.baseChangeHom R K V U) n f.linear
      have h := (n • f.fieldMorphism).weight_preserves j
      change (H.fieldHodge.weight.step j).map (n • f.linear.baseChange K) ≤ G.fieldHodge.weight.step j at h
      simpa only [RationalizedCoefficientMixedHodgeStructure.weight,h1] using h
    hodge_preserves := by
      intro p
      have h1 : (n • f.linear).baseChange K=n • f.linear.baseChange K :=
        map_zsmul (LinearMap.baseChangeHom R K V U) n f.linear
      have h := (n • f.fieldMorphism).hodge_preserves p
      change (H.fieldHodge.hodge.step p).map ((n • f.linear.baseChange K).baseChange ℂ) ≤ G.fieldHodge.hodge.step p at h
      simpa only [h1] using h }
instance : AddCommGroup (RationalizedCoefficientMixedHodgeMorphism H G) :=
  Function.Injective.addCommGroup RationalizedCoefficientMixedHodgeMorphism.linear
    (fun _ _ h => linear_ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance : SMul R (RationalizedCoefficientMixedHodgeMorphism H G) where
  smul r f := {
    linear := r • f.linear
    weight_preserves := by
      intro n
      have h1 : (r • f.linear).baseChange K=(algebraMap R K r) • f.linear.baseChange K := by
        rw [LinearMap.baseChange_smul,← algebraMap_smul K r]
      simpa only [FieldMixedHodgeMorphism.linear_field_smul,fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,h1]
        using ((algebraMap R K r) • f.fieldMorphism).weight_preserves n
    hodge_preserves := by
      intro p
      have h1 : (r • f.linear).baseChange K=(algebraMap R K r) • f.linear.baseChange K := by
        rw [LinearMap.baseChange_smul,← algebraMap_smul K r]
      simpa only [FieldMixedHodgeMorphism.linear_field_smul,fieldMorphism,RationalizedCoefficientMixedHodgeStructure.weight,h1]
        using ((algebraMap R K r) • f.fieldMorphism).hodge_preserves p }
def linearAddHom : RationalizedCoefficientMixedHodgeMorphism H G →+ (V →ₗ[R] U) where
  toFun := RationalizedCoefficientMixedHodgeMorphism.linear
  map_zero' := rfl
  map_add' _ _ := rfl
instance : Module R (RationalizedCoefficientMixedHodgeMorphism H G) :=
  Function.Injective.module R linearAddHom (fun _ _ h => linear_ext h) (fun _ _ => rfl)
end RationalizedCoefficientMixedHodgeMorphism

/-- Original finite coefficient modules, including torsion, with actual rationalized mixed data. -/
structure RationalizedMixedHodgeCat where
  carrier : ModuleCat.{u} R
  [finite : Module.Finite R carrier]
  hodge : RationalizedCoefficientMixedHodgeStructure R K e carrier
attribute [instance] RationalizedMixedHodgeCat.finite
namespace RationalizedMixedHodgeCat
instance : Category (RationalizedMixedHodgeCat.{u} R K e) where
  Hom X Y := RationalizedCoefficientMixedHodgeMorphism X.hodge Y.hodge
  id X := RationalizedCoefficientMixedHodgeMorphism.id X.hodge
  comp f g := RationalizedCoefficientMixedHodgeMorphism.comp g f
  id_comp f := by apply RationalizedCoefficientMixedHodgeMorphism.linear_ext; ext x; rfl
  comp_id f := by apply RationalizedCoefficientMixedHodgeMorphism.linear_ext; ext x; rfl
  assoc f g h := by apply RationalizedCoefficientMixedHodgeMorphism.linear_ext; ext x; rfl
def forget : RationalizedMixedHodgeCat.{u} R K e ⥤ ModuleCat.{u} R where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.linear
instance : (forget R K e).Faithful where
  map_injective := by
    intro X Y f g h
    apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
    exact congrArg (fun (a : X.carrier ⟶ Y.carrier) => a.hom) h
instance : Preadditive (RationalizedMixedHodgeCat.{u} R K e) where
  homGroup X Y := inferInstanceAs (AddCommGroup (RationalizedCoefficientMixedHodgeMorphism X.hodge Y.hodge))
  add_comp := by
    intro X Y Z f g h
    apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
    ext x
    exact h.linear.map_add (f.linear x) (g.linear x)
  comp_add := by
    intro X Y Z f g h
    apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
    ext x
    rfl
instance : Linear R (RationalizedMixedHodgeCat.{u} R K e) where
  homModule X Y := inferInstanceAs (Module R (RationalizedCoefficientMixedHodgeMorphism X.hodge Y.hodge))
  smul_comp X Y Z r f g := by
    apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
    exact LinearMap.comp_smul g.linear r f.linear
  comp_smul X Y Z f r g := by
    apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
    exact LinearMap.smul_comp r g.linear f.linear
end RationalizedMixedHodgeCat
end CodexAIGC.MixedHodge