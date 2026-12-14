import CodexAIGCStacksFinitePresentationPointSupport431
import CodexAIGCStacksFibreDimensionAffine431
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
The original module-fibre support dimension becomes the actual section-ring
relative dimension of its finite-presentation closed support, at a point above
the very same original x.  Neither an ambient fibre dimension bound nor a
desired dimension comparison is added as a premise.

Source-only draft.  The affine-fibre comparison parent must be independently
reviewed before this consumer is frozen.  Lean/kernel validation is pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open CodexAIGC.Stacks.AffineModules
universe u

namespace CodexAIGC.Stacks.ElementaryDevissage431

/-- The actual 057Q closed support preserves the original module-support local
dimension as the actual algebraic relative dimension on its global sections.
The original point x, the point z above it, the closed immersion and the module
pushforward isomorphism are all retained. -/
theorem exists_closedSupport_point_sectionRing_relativeDimension
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (G : Z.Modules)
      (_ : (Scheme.Modules.pushforward i).obj G ≅ F),
      IsClosedImmersion i ∧ FinitePresentation i ∧ G.IsQuasicoherent ∧ G.IsFiniteType ∧
      ∃ z : Z, i z = x ∧ ∃ (_ : IsAffine Z) (hV : IsAffineOpen (⊤ : Z.Opens)),
        letI := ((i ≫ f).appLE (⊤ : S.Opens) (⊤ : Z.Opens) (by simp)).hom.toAlgebra
        RelativeDimension431.relativeDimensionAt Γ(S, ⊤)
            (hV.primeIdealOf ⟨z, by trivial⟩).asIdeal =
          topologicalKrullDimAt
            (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
            ⟨f.asFiber x, hx⟩ := by
  obtain ⟨Z, i, G, eG, hi, hfp, hqc, hft, z, hz, hdim⟩ :=
    exists_finitePresentation_closedSubscheme_point_dimension f F x hx
  letI : IsClosedImmersion i := hi
  letI : IsAffine Z := isAffine_of_isAffineHom i
  let hV : IsAffineOpen (⊤ : Z.Opens) := isAffineOpen_top Z
  let hU : IsAffineOpen (⊤ : S.Opens) := isAffineOpen_top S
  let hVU : (⊤ : Z.Opens) ≤ (i ≫ f) ⁻¹ᵁ (⊤ : S.Opens) := by simp
  refine ⟨Z, i, G, eG, hi, hfp, hqc, hft, z, hz, inferInstance, hV, ?_⟩
  letI := ((i ≫ f).appLE (⊤ : S.Opens) (⊤ : Z.Opens) hVU).hom.toAlgebra
  have hchart :=
    CodexAIGC.Stacks.Flatness.topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt
      (i ≫ f) hU hV hVU (show z ∈ (⊤ : Z.Opens) from by trivial)
  exact hchart.symm.trans hdim

end CodexAIGC.Stacks.ElementaryDevissage431

#print axioms CodexAIGC.Stacks.ElementaryDevissage431.exists_closedSupport_point_sectionRing_relativeDimension

