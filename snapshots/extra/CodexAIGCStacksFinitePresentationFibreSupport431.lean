import CodexAIGCStacksFiniteTypeModuleClosedSupport057Q431
import CodexAIGCStacksStrictTransformComposition
import CodexAIGCStacksTopologicalKrullDimensionAt0055
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
The finite-presentation closed subscheme supplied by actual057Q only has
the required support on the prescribed fibre. This file obtains the actual
fibre homeomorphism and local dimension comparison from exactly that
fibre-image equality. Global equality with the support is not required.
The final existence theorem obtains its image equality from actual057Q.
-/

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open CodexAIGC.Stacks.Blowup
open CodexAIGC.Stacks.AffineModules
universe u

namespace CodexAIGC.Stacks.ElementaryDevissage431

/-- The actual source-change map has the prescribed support as its range,
using only the equality of images on this particular fibre. -/
theorem range_fibreSourceMap_eq_support_of_fibreImage
    {Z X S : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ S) (F : X.Modules) (s : S)
    (himage : Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
      f.fiberι s '' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F)) :
    Set.range (baseChangeSourceMap i f (S.fromSpecResidueField s)).base =
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
  let j := baseChangeSourceMap i f (S.fromSpecResidueField s)
  have hcomm (z : (i ≫ f).fiber s) :
      f.fiberι s (j z) = i ((i ≫ f).fiberι s z) :=
    congrArg (fun k : (i ≫ f).fiber s ⟶ X => k z)
      (baseChangeSourceMap_fst i f (S.fromSpecResidueField s))
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    have hm : f.fiberι s (j z) ∈
        f.fiberι s '' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
      rw [← himage]
      exact ⟨z, (hcomm z).symm⟩
    obtain ⟨y, hy, heq⟩ := hm
    exact (f.fiberι s).isEmbedding.injective heq ▸ hy
  · intro hy
    have hm : f.fiberι s y ∈
        Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) := by
      rw [himage]
      exact ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := hm
    exact ⟨z, (f.fiberι s).isEmbedding.injective ((hcomm z).trans hz)⟩

/-- The closed fibre itself is homeomorphic to the intrinsic support of
the original module on the prescribed fibre. -/
def closedFibreSupportHomeo_of_fibreImage
    {Z X S : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (F : X.Modules) (s : S)
    (himage : Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
      f.fiberι s '' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F)) :
    (i ≫ f).fiber s ≃ₜ
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
  let b := S.fromSpecResidueField s
  let j : (i ≫ f).fiber s ⟶ f.fiber s := baseChangeSourceMap i f b
  let r := (i ≫ f).fiberι s
  have hp : IsPullback j r (f.fiberι s) i := isPullback_baseChangeSourceMap i f b
  letI : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp.flip inferInstance
  exact j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_fibreSourceMap_eq_support_of_fibreImage i f F s himage))

/-- The homeomorphism preserves the projections to the original X. -/
theorem closedFibreSupportHomeo_of_fibreImage_apply
    {Z X S : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (F : X.Modules) (s : S)
    (himage : Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
      f.fiberι s '' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F))
    (z : (i ≫ f).fiber s) :
    f.fiberι s ((closedFibreSupportHomeo_of_fibreImage i f F s himage z).1) =
      i ((i ≫ f).fiberι s z) := by
  change f.fiberι s (baseChangeSourceMap i f (S.fromSpecResidueField s) z) =
    i ((i ≫ f).fiberι s z)
  exact congrArg (fun k : (i ≫ f).fiber s ⟶ X => k z)
    (baseChangeSourceMap_fst i f (S.fromSpecResidueField s))

/-- Local dimension at the original distinguished point needs the
fibre-image equality only at its image in S. -/
theorem topologicalKrullDimAt_fibreSupport_eq_of_fibreImage
    {Z X S : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (F : X.Modules) (z : Z)
    (himage : Set.range (fun w : (i ≫ f).fiber (f (i z)) =>
        i ((i ≫ f).fiberι (f (i z)) w)) =
      f.fiberι (f (i z)) ''
        SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (i z)))).obj F))
    (hz : f.asFiber (i z) ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (i z)))).obj F)) :
    topologicalKrullDimAt
      (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (i z)))).obj F))
      ⟨f.asFiber (i z), hz⟩ =
    topologicalKrullDimAt ((i ≫ f).fiber ((i ≫ f) z)) ((i ≫ f).asFiber z) := by
  let s := f (i z)
  let e := closedFibreSupportHomeo_of_fibreImage i f F s himage
  let w := (i ≫ f).asFiber z
  have he : e w = ⟨f.asFiber (i z), hz⟩ := by
    apply Subtype.ext
    apply (f.fiberι s).isEmbedding.injective
    change f.fiberι s (e w).1 = f.fiberι s (f.asFiber (i z))
    rw [f.fiberι_asFiber, closedFibreSupportHomeo_of_fibreImage_apply i f F s himage w]
    rw [show (i ≫ f).fiberι s w = z from (i ≫ f).fiberι_asFiber z]
  rw [← he]
  exact topologicalKrullDimAt_eq_of_isOpenEmbedding e.isOpenEmbedding w

/-- Actual057Q produces the finite-presentation closed support and its
projection-preserving fibre homeomorphism together. -/
theorem exists_finitePresentation_closedSubscheme_fibreHomeo
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (s : S) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (G : Z.Modules)
      (_ : (Scheme.Modules.pushforward i).obj G ≅ F),
      IsClosedImmersion i ∧ FinitePresentation i ∧ G.IsQuasicoherent ∧ G.IsFiniteType ∧
      ∃ e : (i ≫ f).fiber s ≃ₜ
          SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F),
        ∀ z, f.fiberι s (e z).1 = i ((i ≫ f).fiberι s z) := by
  obtain ⟨Z, i, G, eG, hi, hfp, hqc, hft, himage⟩ :=
    exists_finitePresentation_closedSubscheme_fiber_eq_supp f F s
  letI : IsClosedImmersion i := hi
  exact ⟨Z, i, G, eG, hi, hfp, hqc, hft,
    closedFibreSupportHomeo_of_fibreImage i f F s himage,
    closedFibreSupportHomeo_of_fibreImage_apply i f F s himage⟩

end CodexAIGC.Stacks.ElementaryDevissage431

#print axioms CodexAIGC.Stacks.ElementaryDevissage431.range_fibreSourceMap_eq_support_of_fibreImage
#print axioms CodexAIGC.Stacks.ElementaryDevissage431.closedFibreSupportHomeo_of_fibreImage
#print axioms CodexAIGC.Stacks.ElementaryDevissage431.closedFibreSupportHomeo_of_fibreImage_apply
#print axioms CodexAIGC.Stacks.ElementaryDevissage431.topologicalKrullDimAt_fibreSupport_eq_of_fibreImage
#print axioms CodexAIGC.Stacks.ElementaryDevissage431.exists_finitePresentation_closedSubscheme_fibreHomeo
