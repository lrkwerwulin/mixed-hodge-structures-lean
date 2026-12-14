import Mathlib.Topology.LocallyConstant.Algebra
import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Sites.LocallyBijective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04 CodexAIGC.MixedHodge.NativeModuleSheaves

namespace CodexAIGC.LocallyConstantModuleSheaf

variable (R : Type) [CommRing R]


private def restrict {T : TopCat.{0}} {U V : Opens T} (h : V ≤ U) :
    LocallyConstant U R →ₗ[R] LocallyConstant V R where
  toFun f := f.comap ⟨fun y => ⟨y.val, h y.property⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩
  map_add' _ _ := LocallyConstant.ext fun _ => rfl
  map_smul' _ _ := LocallyConstant.ext fun _ => rfl

def presheaf (T : TopCat.{0}) : TopCat.Presheaf (ModuleCat R) T where
  obj U := ModuleCat.of R (LocallyConstant U.unop R)
  map f := ModuleCat.ofHom (restrict R (leOfHom f.unop))
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact LocallyConstant.ext fun _ => rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact LocallyConstant.ext fun _ => rfl

private theorem isSheaf (T : TopCat.{0}) : (presheaf R T).IsSheaf := by
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  let G := TopCat.sheafToTop (X := T) (TopCat.of R)
  let eqv (U : (Opens T)ᵒᵖ) :
      ((Opens.toTopCat T).obj U.unop ⟶ TopCat.of R) ≃ LocallyConstant U.unop R :=
    { toFun := fun f => ⟨f, (IsLocallyConstant.iff_continuous f).mpr f.hom.continuous⟩
      invFun := fun f => TopCat.ofHom ⟨f, f.isLocallyConstant.continuous⟩
      left_inv := fun _ => TopCat.hom_ext (ContinuousMap.ext (fun _ => rfl))
      right_inv := fun _ => LocallyConstant.ext fun _ => rfl }
  have e : G.obj ≅ (presheaf R T) ⋙ forget (ModuleCat R) :=
    NatIso.ofComponents (fun U => by exact (eqv U).toIso) (by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro f
      exact LocallyConstant.ext fun _ => rfl)
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat R)) (presheaf R T)).mpr
  exact TopCat.Presheaf.isSheaf_of_iso e G.property

def sheaf (T : TopCat.{0}) : ModuleSheaf R T := ⟨presheaf R T, isSheaf R T⟩

def constMap (T : TopCat.{0}) :
    ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R)) ⟶ presheaf R T where
  app U := ModuleCat.ofHom {
    toFun := LocallyConstant.const U.unop
    map_add' := fun _ _ => LocallyConstant.ext fun _ => rfl
    map_smul' := fun _ _ => LocallyConstant.ext fun _ => rfl }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact LocallyConstant.ext fun _ => rfl

private instance locallyInjective (T : TopCat.{0}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) (constMap R T) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    have hab : a = b := congrArg (fun f : LocallyConstant U.unop R => f ⟨x,hx⟩) h
    refine ⟨U.unop, 𝟙 U.unop, ?_, hx⟩
    change a = b
    exact hab

private instance locallySurjective (T : TopCat.{0}) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) (constMap R T) where
  imageSieve_mem {U} s := by
    let f : LocallyConstant U R := s
    intro x hx
    let V : Opens T := ⟨Subtype.val '' {y : U | f y = f ⟨x,hx⟩},
      U.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber _)⟩
    have hVU : V ≤ U := by
      rintro y ⟨z,_,rfl⟩
      exact z.property
    refine ⟨V, homOfLE hVU, ⟨f ⟨x,hx⟩, ?_⟩, ⟨⟨x,hx⟩, rfl, rfl⟩⟩
    apply LocallyConstant.ext
    intro y
    obtain ⟨z,hz,hzy⟩ := y.property
    change f ⟨x,hx⟩ = f ⟨y.val,hVU y.property⟩
    have h : (⟨y.val,hVU y.property⟩ : U) = z := Subtype.ext hzy.symm
    rw [h]
    exact hz.symm

def constantIso (T : TopCat.{0}) : constantSheaf R T ≅ sheaf R T := by
  let J := Opens.grothendieckTopology T
  letI : IsIso ((presheafToSheaf J (ModuleCat R)).map (constMap R T)) :=
    (J.W_iff _).mp (J.W_of_isLocallyBijective (constMap R T))
  exact asIso ((presheafToSheaf J (ModuleCat R)).map (constMap R T)) ≪≫
    asIso ((sheafificationAdjunction J (ModuleCat R)).counit.app (sheaf R T))

end CodexAIGC.LocallyConstantModuleSheaf

#print axioms CodexAIGC.LocallyConstantModuleSheaf.constantIso
