import CodexAIGCAddCircleTwoArcCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith

/-! The two-arc cover on the product of a circle with a space. All homotopy
comparisons use the original second projection. -/
noncomputable section
set_option autoImplicit false

open TopologicalSpace Set ContinuousMap

namespace CodexAIGC.AddCircleTwoArcCover

variable (Y : Type) [TopologicalSpace Y]

def rectangle (U : Opens Circle) : Opens (Circle × Y) :=
  ⟨Prod.fst ⁻¹' (U : Set Circle), U.isOpen.preimage continuous_fst⟩

theorem rectangle_cover : rectangle Y (arc 0) ⊔ rectangle Y (arc (1 / 2)) = ⊤ := by
  ext z
  change z.1 ∈ arc 0 ∨ z.1 ∈ arc (1 / 2) ↔ True
  have h : z.1 ∈ arc 0 ⊔ arc (1 / 2) := by rw [cover]; trivial
  exact ⟨fun _ => trivial, fun _ => h⟩

def rectangleIso (U : Opens Circle) : rectangle Y U ≃ₜ (U × Y) :=
  (Homeomorph.setCongr (show (rectangle Y U : Set (Circle × Y)) =
    (U : Set Circle) ×ˢ (univ : Set Y) by
      ext z
      change z.1 ∈ U ↔ z.1 ∈ U ∧ True
      exact ⟨fun hz => ⟨hz, trivial⟩, fun hz => hz.1⟩)).trans
    ((Homeomorph.Set.prod (U : Set Circle) (univ : Set Y)).trans
      ((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ Y)))

theorem arcContractible (a : ℝ) : ContractibleSpace (arc a) :=
  (arcChart a).contractibleSpace_iff.mp
    ((convex_Ioo a (a + 1)).contractibleSpace
      ⟨a + 1 / 2, ⟨by linarith, by linarith⟩⟩)

/-- The map from an actual open rectangle to its second factor is a homotopy
equivalence since its arc is contractible. -/
def rectangleProjection (a : ℝ) : rectangle Y (arc a) ≃ₕ Y := by
  letI := arcContractible a
  let e := Classical.choice (ContractibleSpace.hequiv_unit (arc a))
  exact (rectangleIso Y (arc a)).toHomotopyEquiv.trans
    ((e.prodCongr (HomotopyEquiv.refl Y)).trans (Homeomorph.uniqueProd Unit Y).toHomotopyEquiv)

theorem rectangleProjection_apply (a : ℝ) (z : rectangle Y (arc a)) :
    rectangleProjection Y a z = z.val.2 :=
  rfl

private abbrev LeftInterval := ↥(Ioo (0 : ℝ) (1 / 2))
private abbrev RightInterval := ↥(Ioo (1 / 2 : ℝ) 1)

/-- The actual intersection splits into the two interval rectangles. -/
def rectangleOverlap :
    (rectangle Y (arc 0) ⊓ rectangle Y (arc (1 / 2)) : Opens (Circle × Y)) ≃ₜ
      ((LeftInterval × Y) ⊕ (RightInterval × Y)) :=
  (rectangleIso Y (arc 0 ⊓ arc (1 / 2))).trans
    ((overlap.prodCongr (Homeomorph.refl Y)).trans Homeomorph.sumProdDistrib)

theorem rectangleOverlap_snd
    (z : (rectangle Y (arc 0) ⊓ rectangle Y (arc (1 / 2)) : Opens (Circle × Y))) :
    Sum.elim Prod.snd Prod.snd (rectangleOverlap Y z) = z.val.2 := by
  change Sum.elim Prod.snd Prod.snd
    (Homeomorph.sumProdDistrib (overlap (rectangleIso Y (arc 0 ⊓ arc (1 / 2)) z).1,
      z.val.2)) = z.val.2
  cases overlap (rectangleIso Y (arc 0 ⊓ arc (1 / 2)) z).1 <;> rfl

end CodexAIGC.AddCircleTwoArcCover

#print axioms CodexAIGC.AddCircleTwoArcCover.rectangle_cover
#print axioms CodexAIGC.AddCircleTwoArcCover.rectangleProjection_apply
#print axioms CodexAIGC.AddCircleTwoArcCover.rectangleOverlap_snd
