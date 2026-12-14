import CodexAIGCStacksFinitePresentationFibreSupport431

/-!
The actual057Q closed support can be chosen with a point over the original
point x, preserving the local dimension of the original fibre support.
No global support equality or desired closed-point existence is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open CodexAIGC.Stacks.AffineModules
universe u

namespace CodexAIGC.Stacks.ElementaryDevissage431

/-- The finite-presentation closed support has an actual point over the
original x and exactly the local dimension of the original module's fibre
support there. Only membership of that original fibre support is input. -/
theorem exists_finitePresentation_closedSubscheme_point_dimension
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (G : Z.Modules)
      (_ : (Scheme.Modules.pushforward i).obj G ≅ F),
      IsClosedImmersion i ∧ FinitePresentation i ∧ G.IsQuasicoherent ∧ G.IsFiniteType ∧
      ∃ z : Z, i z = x ∧
        topologicalKrullDimAt ((i ≫ f).fiber ((i ≫ f) z)) ((i ≫ f).asFiber z) =
          topologicalKrullDimAt
            (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
            ⟨f.asFiber x, hx⟩ := by
  obtain ⟨Z, i, G, eG, hi, hfp, hqc, hft, himage⟩ :=
    exists_finitePresentation_closedSubscheme_fiber_eq_supp f F (f x)
  letI : IsClosedImmersion i := hi
  have hximage : x ∈ Set.range (fun w : (i ≫ f).fiber (f x) =>
      i ((i ≫ f).fiberι (f x) w)) := by
    rw [himage]
    exact ⟨f.asFiber x, hx, f.fiberι_asFiber x⟩
  have hxrange : x ∈ Set.range i := by
    obtain ⟨w, hw⟩ := hximage
    exact ⟨(i ≫ f).fiberι (f x) w, hw⟩
  obtain ⟨z, hz⟩ := hxrange
  refine ⟨Z, i, G, eG, hi, hfp, hqc, hft, z, hz, ?_⟩
  subst x
  exact (topologicalKrullDimAt_fibreSupport_eq_of_fibreImage i f F z himage hx).symm

end CodexAIGC.Stacks.ElementaryDevissage431

#print axioms CodexAIGC.Stacks.ElementaryDevissage431.exists_finitePresentation_closedSubscheme_point_dimension
