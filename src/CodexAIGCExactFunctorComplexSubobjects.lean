import CodexAIGCExactFunctorSubquotientIso
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Prepared and unverified: actual exact functors act on actual subcomplexes.
The zero terms and invertible inclusion components of a mapped subcomplex
are derived from the original terms through the canonical subobject iso. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D ι : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesMonomorphisms]
  (c : ComplexShape ι)

local instance : PreservesFiniteLimits F :=
  Functor.preservesFiniteLimits_of_preservesHomology F

local instance : PreservesFiniteColimits F :=
  Functor.preservesFiniteColimits_of_preservesHomology F

instance mappedComplex_preservesMonomorphisms :
    (F.mapHomologicalComplex c).PreservesMonomorphisms where
  preserves f := by
    intro hf
    letI := hf
    apply HomologicalComplex.mono_of_mono_f
    intro i
    change Mono (F.map (f.f i))
    infer_instance

instance mappedComplex_preservesHomology :
    (F.mapHomologicalComplex c).PreservesHomology := by
  apply ((F.mapHomologicalComplex c).exact_tfae.out 1 2).mp
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro i
  change ((S.map (HomologicalComplex.eval C c i)).map F).Exact
  exact (hS.map (HomologicalComplex.eval C c i)).map F

def mappedSubcomplexTermIso {K : HomologicalComplex C c} (P : Subobject K) (i : ι) :
    (mappedSubobject (F.mapHomologicalComplex c) P : HomologicalComplex D c).X i ≅
      F.obj ((P : HomologicalComplex C c).X i) :=
  (HomologicalComplex.eval D c i).mapIso
    (mappedSubobjectIso (F.mapHomologicalComplex c) P)

omit [F.PreservesHomology] in
theorem mappedSubcomplexTerm_isZero {K : HomologicalComplex C c}
    (P : Subobject K) (i : ι) (h : IsZero ((P : HomologicalComplex C c).X i)) :
    IsZero ((mappedSubobject (F.mapHomologicalComplex c) P :
      HomologicalComplex D c).X i) :=
  IsZero.of_iso (F.map_isZero h) (mappedSubcomplexTermIso F c P i)

omit [F.PreservesHomology] in
theorem mappedSubcomplexArrow_isIso {K : HomologicalComplex C c}
    (P : Subobject K) (i : ι) [IsIso (P.arrow.f i)] :
    IsIso ((mappedSubobject (F.mapHomologicalComplex c) P).arrow.f i) := by
  have h := congrArg (fun f => f.f i)
    (mappedSubobjectIso_hom_arrow (F.mapHomologicalComplex c) P)
  change (mappedSubcomplexTermIso F c P i).hom ≫ F.map (P.arrow.f i) =
    (mappedSubobject (F.mapHomologicalComplex c) P).arrow.f i at h
  rw [← h]
  infer_instance

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
