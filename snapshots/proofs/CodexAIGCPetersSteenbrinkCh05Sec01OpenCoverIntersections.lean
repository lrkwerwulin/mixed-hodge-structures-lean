import CodexAIGCPetersSteenbrinkCh05Sec01OpenCoverNerve
import CodexAIGCPetersSteenbrinkCh05Sec01RealizationAugmentation
import Mathlib.Topology.Category.TopCat.Opens

/-! The open intersections indexed by the ordered Čech complex are the
actual components of the Chapter V open-cover nerve. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite Topology TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

universe u

variable {X : TopCat.{u}} {A : Type u} [LinearOrder A] (U : A → Opens X)

def openCoverIntersection {n : ℕ} (v : Fin (n + 1) ↪o A) : Opens X :=
  ⨅ i, U (v i)

@[simp]
theorem mem_openCoverIntersection {n : ℕ} (v : Fin (n + 1) ↪o A) (x : X) :
    x ∈ openCoverIntersection U v ↔ ∀ i, x ∈ U (v i) := by
  constructor
  · intro hx i
    exact (iInf_le (fun k => U (v k)) i) hx
  · intro hx
    let V : Opens X :=
      ⟨⋂ i, (U (v i) : Set X), isOpen_iInter_of_finite (fun i => (U (v i)).isOpen)⟩
    have h : V ≤ openCoverIntersection U v :=
      le_iInf (fun i => Set.iInter_subset (fun k => (U (v k) : Set X)) i)
    exact h (Set.mem_iInter.mpr hx)

def openCoverIntersectionHomeomorph {n : ℕ} (v : Fin (n + 1) ↪o A) :
    openCoverIntersection U v ≃ₜ {x : X // ∀ i, x ∈ U (v i)} :=
  Homeomorph.setCongr (Set.ext (mem_openCoverIntersection U v))

/-- The inclusion of a single ordered intersection into the nerve. -/
def openCoverNerveComponent {n : ℕ} (v : Fin (n + 1) ↪o A) :
    TopCat.of (openCoverIntersection U v) ⟶
      (openCoverNerve U).obj (op (SemiSimplexCategory.mk n)) :=
  let e := openCoverIntersectionHomeomorph U v
  TopCat.ofHom ⟨fun x => ⟨v, e x⟩, (continuous_sigmaMk (i := v)).comp e.continuous⟩

theorem openCoverNerveComponent_isOpenEmbedding {n : ℕ} (v : Fin (n + 1) ↪o A) :
    IsOpenEmbedding (openCoverNerveComponent U v) :=
  IsOpenEmbedding.sigmaMk.comp (openCoverIntersectionHomeomorph U v).isOpenEmbedding

theorem openCoverNerveComponent_covers {n : ℕ} (x : OpenCoverNerveLevel U n) :
    ∃ v : Fin (n + 1) ↪o A, x ∈ Set.range (openCoverNerveComponent U v) := by
  obtain ⟨v, x⟩ := x
  let e := openCoverIntersectionHomeomorph U v
  refine ⟨v, e.symm x, ?_⟩
  exact congrArg (fun y => Sigma.mk v y) (e.apply_symm_apply x)

theorem openCoverIntersection_le_face {n m : ℕ}
    (f : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk m) (v : Fin (m + 1) ↪o A) :
    openCoverIntersection U v ≤
      openCoverIntersection U ((SemiSimplexCategory.homEquiv f).trans v) := by
  let e := SemiSimplexCategory.homEquiv f
  exact le_iInf fun k => iInf_le (fun i => U (v i)) (e k)

/-- The face map on a component is inclusion into the larger intersection. -/
def openCoverIntersectionFace {n m : ℕ}
    (f : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk m) (v : Fin (m + 1) ↪o A) :
    TopCat.of (openCoverIntersection U v) ⟶
      TopCat.of (openCoverIntersection U ((SemiSimplexCategory.homEquiv f).trans v)) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, openCoverIntersection_le_face U f v x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem openCoverNerveComponent_face {n m : ℕ}
    (f : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk m) (v : Fin (m + 1) ↪o A) :
    openCoverNerveComponent U v ≫ (openCoverNerve U).map f.op =
      openCoverIntersectionFace U f v ≫
        openCoverNerveComponent U ((SemiSimplexCategory.homEquiv f).trans v) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

/-- The open-cover nerve with its canonical augmentation in the form
used for the Godement direct image. -/
def openCoverNerveGeometricAugmentation : SemiSimplicialAugmentation (openCoverNerve U) X where
  ε n := (openCoverNerveAugmentation U).app (op n)
  naturality f :=
    ((openCoverNerveAugmentation U).naturality f.op).trans (Category.comp_id _)

theorem openCoverNerveComponent_augmentation {n : ℕ} (v : Fin (n + 1) ↪o A) :
    openCoverNerveComponent U v ≫
      (openCoverNerveGeometricAugmentation U).ε (SemiSimplexCategory.mk n) =
        (openCoverIntersection U v).inclusion' := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
