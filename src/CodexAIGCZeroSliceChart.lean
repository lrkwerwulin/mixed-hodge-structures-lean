import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Set
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.ZeroSliceChart
variable {X E F : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F] [Zero E]
  (e : OpenPartialHomeomorph X (E × F)) (S : Set X) (x0 : S)
  (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).1 = 0)

def inverse (z : F) : S :=
  if hz : (0,z) ∈ e.target then
    ⟨e.symm (0,z),(hS _ (e.map_target hz)).mpr (by rw [e.right_inv hz])⟩ else x0

theorem inverse_val (z : F) (hz : (0,z) ∈ e.target) :
    (inverse e S x0 hS z).val = e.symm (0,z) := by rw [inverse,dif_pos hz]

def chart : OpenPartialHomeomorph S F where
  toFun y := (e y.val).2
  invFun := inverse e S x0 hS
  source := Subtype.val ⁻¹' e.source
  target := (fun z : F => ((0 : E),z)) ⁻¹' e.target
  map_source' := by
    intro y hy
    have he : ((0 : E),(e y.val).2) = e y.val := by
      exact Prod.ext ((hS y.val hy).mp y.property).symm rfl
    change ((0 : E),(e y.val).2) ∈ e.target
    rw [he]
    exact e.map_source hy
  map_target' := by
    intro z hz
    change (inverse e S x0 hS z).val ∈ e.source
    rw [inverse_val e S x0 hS z hz]
    exact e.map_target hz
  left_inv' := by
    intro y hy
    apply Subtype.ext
    have he : ((0 : E),(e y.val).2) = e y.val :=
      Prod.ext ((hS y.val hy).mp y.property).symm rfl
    have ht : ((0 : E),(e y.val).2) ∈ e.target := by rw [he]; exact e.map_source hy
    rw [inverse_val e S x0 hS _ ht,he,e.left_inv hy]
  right_inv' := by
    intro z hz
    change (e (inverse e S x0 hS z).val).2 = z
    rw [inverse_val e S x0 hS z hz,e.right_inv hz]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := by
    exact (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy => hy)).snd
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.2
    have hc : ContinuousOn (fun z : F => e.symm ((0 : E),z))
        ((fun z : F => ((0 : E),z)) ⁻¹' e.target) :=
      e.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => hz)
    apply hc.restrict.congr
    intro z
    exact (inverse_val e S x0 hS z.val z.property).symm

theorem source : (chart e S x0 hS).source = Subtype.val ⁻¹' e.source := rfl

theorem target : (chart e S x0 hS).target = (fun z : F => ((0 : E),z)) ⁻¹' e.target := rfl

theorem apply_eq (y : S) : chart e S x0 hS y = (e y.val).2 := rfl

theorem symm_apply_val (z : F) (hz : z ∈ (chart e S x0 hS).target) :
    ((chart e S x0 hS).symm z).val = e.symm ((0 : E),z) := inverse_val e S x0 hS z hz

end CodexAIGC.ZeroSliceChart
