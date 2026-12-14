import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Complex.Basic

/-! The complex base scheme and its points, shared by Chapters IV and V. -/

noncomputable section
open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The base scheme over the complex numbers. -/
abbrev complexBase : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of ℂ)

/-- The points of a complex scheme over its base. -/
abbrev ComplexPoint {S : AlgebraicGeometry.Scheme} (s : S ⟶ complexBase) :=
  {p : complexBase ⟶ S // p ≫ s = 𝟙 complexBase}

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
