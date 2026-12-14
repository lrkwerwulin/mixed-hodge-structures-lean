import CodexAIGCFieldPolarizedSplitting
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! Project field correction of Corollary 2.12: ordinary Hodge morphisms
between polarizable fixed-weight structures. Forms are not required to be
preserved by morphisms. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits

structure FieldPolarizablePureHodgeCat (K : Type*) [Field K] [Algebra K ℝ]
    [Algebra K ℂ] [IsScalarTower K ℝ ℂ] (k : ℤ) where
  carrier : ModuleCat.{u} K
  [finite : FiniteDimensional K carrier]
  hodge : FieldPureHodgeStructure K carrier k
  polarizable : Nonempty (FieldPolarization hodge)
attribute [instance] FieldPolarizablePureHodgeCat.finite

namespace FieldPolarizablePureHodgeCat
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {k : ℤ}
instance : Category (FieldPolarizablePureHodgeCat.{u} K k) where
  Hom X Y := FieldPureHodgeMorphism X.hodge Y.hodge
  id X := FieldPureHodgeMorphism.id X.hodge
  comp f g := FieldPureHodgeMorphism.comp g f
  id_comp f := by apply FieldPureHodgeMorphism.linear_ext; ext x; rfl
  comp_id f := by apply FieldPureHodgeMorphism.linear_ext; ext x; rfl
  assoc f g h := by apply FieldPureHodgeMorphism.linear_ext; ext x; rfl

instance (X Y : FieldPolarizablePureHodgeCat.{u} K k) : Zero (X ⟶ Y) where
  zero := by
    refine ⟨0,?_⟩
    intro p
    rw [LinearMap.baseChange_zero,Submodule.map_zero]
    exact bot_le

@[simp] theorem zero_linear (X Y : FieldPolarizablePureHodgeCat.{u} K k) :
    (0 : X ⟶ Y).linear=0 := rfl

instance : HasZeroMorphisms (FieldPolarizablePureHodgeCat.{u} K k) where
  comp_zero := by intro X Y Z f; apply FieldPureHodgeMorphism.linear_ext; ext x; rfl
  zero_comp := by
    intro X Y Z f
    apply FieldPureHodgeMorphism.linear_ext
    ext x
    change f.linear (0 : Y.carrier) = 0
    exact map_zero _

def polarization (X : FieldPolarizablePureHodgeCat.{u} K k) : FieldPolarization X.hodge :=
  Classical.choice X.polarizable

def forget : FieldPolarizablePureHodgeCat.{u} K k ⥤ ModuleCat.{u} K where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.linear
instance : (forget (K:=K) (k:=k)).Faithful where
  map_injective := by
    intro X Y f g h
    apply FieldPureHodgeMorphism.linear_ext
    exact congrArg (fun (a : X.carrier ⟶ Y.carrier) => a.hom) h

def kernelObject {X Y : FieldPolarizablePureHodgeCat.{u} K k} (f : X ⟶ Y) :
    FieldPolarizablePureHodgeCat.{u} K k where
  carrier := ModuleCat.of K (LinearMap.ker f.linear)
  hodge := f.kernel
  polarizable := ⟨X.polarization.restrict f.kernelInclusion Subtype.val_injective⟩

def kernelArrow {X Y : FieldPolarizablePureHodgeCat.{u} K k} (f : X ⟶ Y) :
    kernelObject f ⟶ X := f.kernelInclusion

theorem kernelArrow_condition {X Y : FieldPolarizablePureHodgeCat.{u} K k} (f : X ⟶ Y) :
    kernelArrow f ≫ f=0 := by
  apply FieldPureHodgeMorphism.linear_ext
  exact f.kernelInclusion_comp_linear

theorem linear_injective_of_mono {X Y : FieldPolarizablePureHodgeCat.{u} K k}
    (f : X ⟶ Y) [Mono f] : Function.Injective f.linear := by
  have hk : kernelArrow f=0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition,zero_comp]
  have hkl : (kernelArrow f).linear=0 := congrArg FieldPureHodgeMorphism.linear hk
  intro a b hab
  have hsub : a-b∈LinearMap.ker f.linear := by
    change f.linear (a-b)=0
    rw [map_sub,hab,sub_self]
  have heq : a-b=0 := congrArg
    (fun t : (LinearMap.ker f.linear) →ₗ[K] X.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

def retraction {X Y : FieldPolarizablePureHodgeCat.{u} K k} (f : X ⟶ Y)
    (hi : Function.Injective f.linear) : Y ⟶ X := Y.polarization.retraction f hi

theorem retraction_comp {X Y : FieldPolarizablePureHodgeCat.{u} K k} (f : X ⟶ Y)
    (hi : Function.Injective f.linear) : f ≫ retraction f hi=𝟙 X :=
  Y.polarization.retraction_comp f hi

def splitMono {X Y : FieldPolarizablePureHodgeCat.{u} K k} (f : X ⟶ Y) [Mono f] : SplitMono f where
  retraction := retraction f (linear_injective_of_mono f)
  id := retraction_comp f (linear_injective_of_mono f)
instance {X Y : FieldPolarizablePureHodgeCat.{u} K k} (f : X ⟶ Y) [Mono f] : IsSplitMono f where
  exists_splitMono := ⟨splitMono f⟩
instance : SplitMonoCategory (FieldPolarizablePureHodgeCat.{u} K k) where
  isSplitMono_of_mono _ := inferInstance
end FieldPolarizablePureHodgeCat
end CodexAIGC.MixedHodge
