import CodexAIGCAnalyticImmersionAtlas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.SigmaImmersionPatch
open MixedHodge.PetersSteenbrink.Ch04 AnalyticImmersionAtlas
variable {X : AnalyticManifold}

def reindex {A : TopCat} {f : A ⟶ X.space} {a b : ℕ} (P : Patch f a) (h : a = b) : Patch f b := h ▸ P

theorem reindex_source {A : TopCat} {f : A ⟶ X.space} {a b : ℕ} (P : Patch f a) (h : a = b) :
    (reindex P h).chart.source = P.chart.source := by cases h; rfl

variable {ι : Type} (T : ι → TopCat) (maps : ∀ i, T i ⟶ X.space)

abbrev Space := TopCat.of (Σ i, T i)

def map : Space T ⟶ X.space := TopCat.ofHom ⟨fun y => maps y.1 y.2,by
  apply continuous_sigma
  intro i
  exact (maps i).hom.continuous⟩

def lift {m : ℕ} (i : ι) (P : Patch (maps i) m) : Patch (map T maps) m where
  chart := P.chart.lift_openEmbedding (Topology.IsOpenEmbedding.sigmaMk (i := i) (σ := fun j => T j))
  ambient := P.ambient
  embed := P.embed
  project := P.project
  embed_injective := P.embed_injective
  source_image := by
    rintro y ⟨z,hz,rfl⟩
    exact P.source_image z hz
  coordinate := by
    rintro y ⟨z,hz,rfl⟩
    change P.ambient.val (maps i z) = P.embed
      ((P.chart.lift_openEmbedding (Topology.IsOpenEmbedding.sigmaMk (i := i) (σ := fun j => T j))) ⟨i,z⟩)
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact P.coordinate z hz
  inverse_coordinate := by
    rintro y ⟨z,hz,rfl⟩
    change (P.chart.lift_openEmbedding
      (Topology.IsOpenEmbedding.sigmaMk (i := i) (σ := fun j => T j))) ⟨i,z⟩ =
        P.project (P.ambient.val (maps i z))
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact P.inverse_coordinate z hz

theorem covers {m : ℕ} (i : ι) (P : Patch (maps i) m) (y : T i) (hy : y ∈ P.chart.source) :
    (⟨i,y⟩ : Space T) ∈ (lift T maps i P).chart.source := ⟨y,hy,rfl⟩

end CodexAIGC.SigmaImmersionPatch
