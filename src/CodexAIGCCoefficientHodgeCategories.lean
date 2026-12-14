import CodexAIGCCoefficientHodgeStructure
import CodexAIGCCoefficientFlatness
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic

noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable (R : Type*) [CommRing R] [Algebra R ℝ]
namespace CoefficientHodgeMorphism
variable {R} {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}

theorem linear_ext {f g : CoefficientHodgeMorphism H G} (h : f.linear=g.linear) : f=g := by
  cases f; cases g; cases h; rfl
instance : Zero (CoefficientHodgeMorphism H G) where
  zero := { linear := 0, preserves := by intro i; simp }
instance : Add (CoefficientHodgeMorphism H G) where
  add f g := {
    linear := f.linear+g.linear
    preserves := by
      intro i
      simpa only [RealHodgeMorphism.linear_add,realify,LinearMap.baseChange_add] using
        (f.realify+g.realify).preserves i }
instance : Neg (CoefficientHodgeMorphism H G) where
  neg f := {
    linear := -f.linear
    preserves := by
      intro i
      have hh := (-f.realify).preserves i
      change (H.realHodge.component i).map ((-f.linear.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i at hh
      simpa only [LinearMap.baseChange_neg] using hh }
instance : Sub (CoefficientHodgeMorphism H G) where
  sub f g := {
    linear := f.linear-g.linear
    preserves := by
      intro i
      have hh := (f.realify-g.realify).preserves i
      change (H.realHodge.component i).map ((f.linear.baseChange ℝ-g.linear.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i at hh
      simpa only [LinearMap.baseChange_sub] using hh }
instance : SMul ℕ (CoefficientHodgeMorphism H G) where
  smul n f := {
    linear := n • f.linear
    preserves := by
      intro i
      have h1 : (n • f.linear).baseChange ℝ=n • f.linear.baseChange ℝ :=
        map_nsmul (LinearMap.baseChangeHom R ℝ V U) n f.linear
      have h2 : (n • f.linear.baseChange ℝ).baseChange ℂ=n • (f.linear.baseChange ℝ).baseChange ℂ :=
        map_nsmul (LinearMap.baseChangeHom ℝ ℂ _ _) n (f.linear.baseChange ℝ)
      have hh := (n • f.realify).preserves i
      change (H.realHodge.component i).map ((n • f.linear.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i at hh
      simpa only [h1,h2] using hh }
instance : SMul ℤ (CoefficientHodgeMorphism H G) where
  smul n f := {
    linear := n • f.linear
    preserves := by
      intro i
      have h1 : (n • f.linear).baseChange ℝ=n • f.linear.baseChange ℝ :=
        map_zsmul (LinearMap.baseChangeHom R ℝ V U) n f.linear
      have h2 : (n • f.linear.baseChange ℝ).baseChange ℂ=n • (f.linear.baseChange ℝ).baseChange ℂ :=
        map_zsmul (LinearMap.baseChangeHom ℝ ℂ _ _) n (f.linear.baseChange ℝ)
      have hh := (n • f.realify).preserves i
      change (H.realHodge.component i).map ((n • f.linear.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i at hh
      simpa only [h1,h2] using hh }
instance : AddCommGroup (CoefficientHodgeMorphism H G) :=
  Function.Injective.addCommGroup CoefficientHodgeMorphism.linear
    (fun _ _ h => linear_ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance : SMul R (CoefficientHodgeMorphism H G) where
  smul r f := {
    linear := r • f.linear
    preserves := by
      intro i
      have hh := ((algebraMap R ℝ r) • f.realify).preserves i
      change (H.realHodge.component i).map
        (((algebraMap R ℝ r) • f.linear.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i at hh
      have hfirst : (r • f.linear).baseChange ℝ=(algebraMap R ℝ r) • f.linear.baseChange ℝ := by
        rw [LinearMap.baseChange_smul,algebraMap_smul]
      rw [hfirst]
      exact hh }

def linearAddHom : CoefficientHodgeMorphism H G →+ (V →ₗ[R] U) where
  toFun := CoefficientHodgeMorphism.linear
  map_zero' := rfl
  map_add' _ _ := rfl
instance : Module R (CoefficientHodgeMorphism H G) :=
  Function.Injective.module R linearAddHom
    (fun _ _ h => linear_ext h) (fun _ _ => rfl)end CoefficientHodgeMorphism

/-- Finite coefficient modules are retained, including all torsion. -/
structure CoefficientHodgeCat where
  carrier : ModuleCat.{u} R
  [finite : Module.Finite R carrier]
  hodge : CoefficientHodgeStructure R carrier
attribute [instance] CoefficientHodgeCat.finite

namespace CoefficientHodgeCat
instance : Category (CoefficientHodgeCat.{u} R) where
  Hom X Y := CoefficientHodgeMorphism X.hodge Y.hodge
  id X := CoefficientHodgeMorphism.id X.hodge
  comp f g := CoefficientHodgeMorphism.comp g f
  id_comp f := by apply CoefficientHodgeMorphism.linear_ext; ext x; rfl
  comp_id f := by apply CoefficientHodgeMorphism.linear_ext; ext x; rfl
  assoc f g h := by apply CoefficientHodgeMorphism.linear_ext; ext x; rfl

def forget : CoefficientHodgeCat.{u} R ⥤ ModuleCat.{u} R where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.linear
instance : (forget R).Faithful where
  map_injective := by
    intro X Y f g h
    apply CoefficientHodgeMorphism.linear_ext
    exact congrArg (fun (a : X.carrier ⟶ Y.carrier) => a.hom) h
instance : Preadditive (CoefficientHodgeCat.{u} R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (CoefficientHodgeMorphism X.hodge Y.hodge))
  add_comp := by
    intro X Y Z f g h
    apply CoefficientHodgeMorphism.linear_ext
    ext x
    exact h.linear.map_add (f.linear x) (g.linear x)
  comp_add := by
    intro X Y Z f g h
    apply CoefficientHodgeMorphism.linear_ext
    ext x
    rfl
instance : Linear R (CoefficientHodgeCat.{u} R) where
  homModule X Y := inferInstanceAs (Module R (CoefficientHodgeMorphism X.hodge Y.hodge))
  smul_comp X Y Z r f g := by
    apply CoefficientHodgeMorphism.linear_ext
    exact LinearMap.comp_smul g.linear r f.linear
  comp_smul X Y Z f r g := by
    apply CoefficientHodgeMorphism.linear_ext
    exact LinearMap.smul_comp r g.linear f.linear
end CoefficientHodgeCat
end CodexAIGC.MixedHodge