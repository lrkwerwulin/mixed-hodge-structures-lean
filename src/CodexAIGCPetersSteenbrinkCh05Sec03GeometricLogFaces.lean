import CodexAIGCPetersSteenbrinkCh05Sec03SimplicialLogHodge
import CodexAIGCPetersSteenbrinkCh04Sec03Functoriality
import CodexAIGCPetersSteenbrinkCh04Sec05Geometry

/-!
# Actual geometric faces for the Chapter-V logarithmic levels

The old semisimplicial level data fixes continuous maps between the ambient
spaces. A geometric enhancement supplies algebraic maps realizing precisely
those maps, with the boundary condition required by the existing Chapter-IV
logarithmic pullback. Algebraic identity and composition are explicit data;
they are not inferred merely from agreement on complex points.

No existence of such an enhancement for arbitrary continuous level data is
asserted. This interface retains the existing scope of good compactifications
and strict inverse-image equality of boundary supports. Totalization, derived
descent, and mixed-Hodge-complex comparison remain separate constructions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace SemiSimplicialLogPair

/-- The face on the actual ambient spaces, conjugating the pre-existing
semisimplicial-space map by the prescribed level isomorphisms. -/
def ambientFace {Y : TopCat} (L : SemiSimplicialLogPair Y)
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (L.level r).compactification.ambient.analytic.space ⟶
      (L.level q).compactification.ambient.analytic.space :=
  (L.levelIso r).inv ≫ L.spaces.map f.op ≫ (L.levelIso q).hom

@[simp] theorem ambientFace_id {Y : TopCat} (L : SemiSimplicialLogPair Y)
    (q : SemiSimplexCategory) : L.ambientFace (𝟙 q) = 𝟙 _ := by
  change (L.levelIso q).inv ≫ L.spaces.map (𝟙 (op q)) ≫
    (L.levelIso q).hom = 𝟙 _
  rw [L.spaces.map_id]
  simp only [Category.id_comp, Iso.inv_hom_id]

/-- The reversal is the contravariant direction of the original spaces. -/
theorem ambientFace_comp {Y : TopCat} (L : SemiSimplicialLogPair Y)
    {q r s : SemiSimplexCategory} (f : q ⟶ r) (g : r ⟶ s) :
    L.ambientFace (f ≫ g) = L.ambientFace g ≫ L.ambientFace f := by
  change (L.levelIso s).inv ≫ L.spaces.map (g.op ≫ f.op) ≫
    (L.levelIso q).hom = _
  rw [L.spaces.map_comp]
  simp only [ambientFace, Category.assoc, Iso.hom_inv_id_assoc]

theorem ambientFace_augmentation {Y : TopCat} (L : SemiSimplicialLogPair Y)
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    L.ambientFace f ≫ (L.level q).augmentation = (L.level r).augmentation := by
  have hq : L.augmented q = (L.levelIso q).hom ≫ (L.level q).augmentation := by
    simpa only [Category.comp_id] using L.augmented_eq q
  have hr : L.augmented r = (L.levelIso r).hom ≫ (L.level r).augmentation := by
    simpa only [Category.comp_id] using L.augmented_eq r
  calc
    L.ambientFace f ≫ (L.level q).augmentation =
        (L.levelIso r).inv ≫ (L.spaces.map f.op ≫ L.augmented q) := by
      simp only [ambientFace, hq, Category.assoc]
    _ = (L.levelIso r).inv ≫ L.augmented r := by
      rw [L.augmented_naturality f]
    _ = (L.level r).augmentation := by
      rw [hr]
      simp only [Iso.inv_hom_id_assoc]

end SemiSimplicialLogPair

/-- A genuine algebraic enhancement of the fixed continuous faces.
The boundary equality is exactly the hypothesis of CompactLogPairMap. -/
structure GeometricLogFaces {Y : TopCat} (L : SemiSimplicialLogPair Y) where
  face : ∀ {q r : SemiSimplexCategory}, (q ⟶ r) →
    VarietyMorphism (L.level r).compactification.ambient
      (L.level q).compactification.ambient
  face_analytic : ∀ {q r : SemiSimplexCategory} (f : q ⟶ r),
    (face f).analyticMap = L.ambientFace f
  boundary : ∀ {q r : SemiSimplexCategory} (f : q ⟶ r),
    (face f).analyticMap ⁻¹' (L.level q).compactification.divisor.analytic.support =
      (L.level r).compactification.divisor.analytic.support
  face_algebraic_id : ∀ q : SemiSimplexCategory,
    (face (𝟙 q)).algebraic = 𝟙 _
  face_algebraic_comp : ∀ {q r s : SemiSimplexCategory} (f : q ⟶ r) (g : r ⟶ s),
    (face (f ≫ g)).algebraic = (face g).algebraic ≫ (face f).algebraic

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The existing Chapter-IV log-pair map attached to the actual algebraic
face. Its direction is ambient r to ambient q for a simplex arrow q to r. -/
def logFace {q r : SemiSimplexCategory} (f : q ⟶ r) :
    CompactLogPairMap (L.level q).compactification (L.level r).compactification where
  map := (G.face f).analyticMap
  holomorphic := varietyMorphism_holomorphic (G.face f)
  boundary := G.boundary f

theorem logFace_map_eq {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (G.logFace f).map = L.ambientFace f :=
  G.face_analytic f

@[simp] theorem logFace_map_id (q : SemiSimplexCategory) :
    (G.logFace (𝟙 q)).map = 𝟙 _ := by
  rw [G.logFace_map_eq, L.ambientFace_id]

theorem logFace_map_comp {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    (G.logFace (f ≫ g)).map = (G.logFace g).map ≫ (G.logFace f).map := by
  simp only [G.logFace_map_eq, L.ambientFace_comp]

theorem logFace_augmentation {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (G.logFace f).map ≫ (L.level q).augmentation = (L.level r).augmentation := by
  rw [G.logFace_map_eq]
  exact L.ambientFace_augmentation f

/-- The actual continuous face on the open complements, obtained by
restricting the same geometric map through its boundary condition. -/
def openFace {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (openComplementManifold (L.level r).compactification.divisor.analytic).space ⟶
      (openComplementManifold (L.level q).compactification.divisor.analytic).space :=
  (G.logFace f).openMap

theorem openFace_holomorphic {q r : SemiSimplexCategory} (f : q ⟶ r) :
    IsHolomorphicMap
      (openComplementManifold (L.level r).compactification.divisor.analytic)
      (openComplementManifold (L.level q).compactification.divisor.analytic)
      (G.openFace f) :=
  (G.logFace f).openMap_holomorphic

@[simp] theorem openFace_id (q : SemiSimplexCategory) :
    G.openFace (𝟙 q) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (G.logFace (𝟙 q)).map x.val = x.val
  exact ConcreteCategory.congr_hom (G.logFace_map_id q) x.val

theorem openFace_comp {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    G.openFace (f ≫ g) = G.openFace g ≫ G.openFace f := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (G.logFace (f ≫ g)).map x.val =
    (G.logFace f).map ((G.logFace g).map x.val)
  exact ConcreteCategory.congr_hom (G.logFace_map_comp f g) x.val

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
