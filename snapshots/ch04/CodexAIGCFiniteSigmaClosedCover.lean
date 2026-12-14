import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace Topology CategoryTheory
universe u
namespace CodexAIGC.FiniteSigmaClosedCover
variable {T : Type u} [TopologicalSpace T] {ι : Type} {Z : ι → Type u}
  [∀ i,TopologicalSpace (Z i)] (e : T ≃ₜ Σ i,Z i)

def piece (i : ι) : Opens T :=
  ⟨e ⁻¹' Set.range (Sigma.mk i),isOpen_range_sigmaMk.preimage e.continuous⟩

theorem disjoint (i j : ι) (hij : i ≠ j) : Disjoint (piece e i) (piece e j) := by
  apply disjoint_iff_inf_le.mpr
  intro x hx
  obtain ⟨a,ha⟩ := hx.1
  obtain ⟨b,hb⟩ := hx.2
  exact hij (congrArg Sigma.fst (ha.trans hb.symm))

theorem cover : (⨆ i,piece e i)=⊤ := by
  apply top_unique
  intro x _
  apply Opens.mem_iSup.mpr
  exact ⟨(e x).fst,(e x).snd,rfl⟩

theorem range_eq (i : ι) :
    Set.range (fun z : Z i => e.symm ⟨i,z⟩) = (piece e i : Set T) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,(e.apply_symm_apply ⟨i,z⟩).symm⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    change e.symm ⟨i,z⟩ = x
    rw [hz,e.symm_apply_apply]

def pieceHomeomorph (i : ι) : Z i ≃ₜ piece e i :=
  ((e.symm.isEmbedding.comp IsEmbedding.sigmaMk).toHomeomorph).trans
    (Homeomorph.setCongr (range_eq e i))

theorem pieceHomeomorph_val (i : ι) (z : Z i) :
    (pieceHomeomorph e i z).val = e.symm ⟨i,z⟩ := rfl

theorem closed_restriction {Y : Type u} [TopologicalSpace Y]
    (f : T → Y) (g : ∀ i,Z i → Y)
    (hg : ∀ i,IsClosedEmbedding (g i))
    (hf : ∀ i z,f (e.symm ⟨i,z⟩)=g i z) (i : ι) :
    IsClosedEmbedding (fun x : piece e i => f x.val) := by
  have heq : (fun x : piece e i => f x.val) = g i ∘ (pieceHomeomorph e i).symm := by
    funext x
    have hx := congrArg Subtype.val ((pieceHomeomorph e i).apply_symm_apply x)
    rw [pieceHomeomorph_val] at hx
    rw [← hx,hf]
    rfl
  rw [heq]
  exact (hg i).comp (pieceHomeomorph e i).symm.isClosedEmbedding

end CodexAIGC.FiniteSigmaClosedCover
