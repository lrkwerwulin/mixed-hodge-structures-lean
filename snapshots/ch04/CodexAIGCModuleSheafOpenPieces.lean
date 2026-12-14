import CodexAIGCStacksClosedModuleExact
import Mathlib.Topology.Sheaves.Functors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
attribute [local instance] reflectsLimits_of_reflectsIsomorphisms
universe u
namespace CodexAIGC.ModuleSheafOpenPieces
variable (R : Type u) [Ring R] {X : TopCat.{u}}

def inclusion (U : Opens X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem inclusion_open (U : Opens X) : IsOpenEmbedding (inclusion U).hom :=
  U.isOpen.isOpenEmbedding_subtypeVal

def restriction (U : Opens X) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of U) :=
  (inclusion_open U).sheafPullback (ModuleCat.{u} R)

def piece (U : Opens X) : TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) X :=
  restriction R U ⋙ TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion U)

def imageOpen (U W : Opens X) : Opens X :=
  (inclusion_open U).functor.obj ((Opens.map (inclusion U)).obj W)

theorem imageOpen_eq (U W : Opens X) : imageOpen U W = W ⊓ U := by
  ext x
  change (∃ y : U, y.val ∈ W ∧ y.val = x) ↔ x ∈ W ∧ x ∈ U
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,y.property⟩
  · rintro ⟨hx,hu⟩
    exact ⟨⟨x,hu⟩,hx,rfl⟩

theorem imageOpen_le (U W : Opens X) : imageOpen U W ≤ W := by
  rw [imageOpen_eq]
  exact inf_le_left

def toPiece (U : Opens X) : 𝟭 (TopCat.Sheaf (ModuleCat.{u} R) X) ⟶ piece R U where
  app F := ⟨{
    app W := F.obj.map (homOfLE (imageOpen_le U W.unop)).op
    naturality := by
      intro V W f
      change F.obj.map f ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
      rw [← F.obj.map_comp,← F.obj.map_comp]
      rfl }⟩
  naturality := by
    intro F G f
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext W
    exact (f.hom.naturality (homOfLE (imageOpen_le U W.unop)).op).symm

theorem restriction_bijective_of_eq (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    {V W : Opens X} (h : V ≤ W) (heq : V = W) :
    Function.Bijective (F.obj.map (homOfLE h).op) := by
  haveI : IsIso (homOfLE h) := homOfLE_isIso_of_eq h heq
  exact ConcreteCategory.bijective_of_isIso _

theorem piece_restrict_bijective (U : Opens X) (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (W : Opens X) : Function.Bijective
      (((piece R U).obj F).obj.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op) := by
  change Function.Bijective (F.obj.map (homOfLE
    (show imageOpen U (W ⊓ U) ≤ imageOpen U W from
      leOfHom ((inclusion_open U).functor.map
        ((Opens.map (inclusion U)).map (homOfLE (inf_le_left : W ⊓ U ≤ W)))))).op)
  apply restriction_bijective_of_eq
  simp only [imageOpen_eq,inf_assoc,inf_idem]

theorem toPiece_bijective (U : Opens X) (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (W : Opens X) (h : W ≤ U) :
    Function.Bijective (((toPiece R U).app F).hom.app (op W)) := by
  apply restriction_bijective_of_eq
  rw [imageOpen_eq,inf_eq_left.mpr h]

theorem restriction_preservesFinite (U : Opens X) :
    PreservesFiniteLimits (restriction R U) ∧ PreservesFiniteColimits (restriction R U) := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{u} R) (inclusion U)
  haveI : RepresentablyFlat (Opens.map (inclusion U)) := by
    refine ⟨fun O => ?_⟩
    refine {
      nonempty := ⟨StructuredArrow.mk (homOfLE
        (show O ≤ (Opens.map (inclusion U)).obj ⊤ from le_top))⟩
      cone_objs := ?_
      cone_maps := ?_ }
    · intro V W
      let A : StructuredArrow O (Opens.map (inclusion U)) :=
        StructuredArrow.mk (homOfLE
          (show O ≤ (Opens.map (inclusion U)).obj (V.right ⊓ W.right) from
            fun x hx => ⟨leOfHom V.hom hx,leOfHom W.hom hx⟩))
      exact ⟨A,StructuredArrow.homMk (homOfLE inf_le_left),
        StructuredArrow.homMk (homOfLE inf_le_right),trivial⟩
    · intro V W a b
      exact ⟨V,𝟙 V,by ext;exact Subsingleton.elim _ _⟩
  haveI : ReflectsLimits (CategoryTheory.forget (ModuleCat.{u} R)) :=
    reflectsLimits_of_reflectsIsomorphisms
  haveI : (Opens.map (inclusion U)).IsContinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of U)) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map (inclusion U)
    · exact coverPreserving_opens_map (inclusion U)
  haveI : PreservesFiniteLimits F := by
    dsimp [F,TopCat.Sheaf.pullback]
    exact Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map (inclusion U))
      (ModuleCat.{u} R) (Opens.grothendieckTopology X) (Opens.grothendieckTopology (TopCat.of U))
  exact ⟨preservesFiniteLimits_of_natIso ((inclusion_open U).sheafPullbackIso (ModuleCat.{u} R)),
    preservesFiniteColimits_of_natIso ((inclusion_open U).sheafPullbackIso (ModuleCat.{u} R))⟩

end CodexAIGC.ModuleSheafOpenPieces
