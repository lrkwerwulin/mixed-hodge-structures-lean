import CodexAIGCPetersSteenbrinkCh03Sec05MarkingStatements
import CodexAIGCFilteredMixedCone
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.Functor

/-! Lemma 3.36 with the triangulated structure on the bounded derived
categories and the functorial comparison with Beilinson marking. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

open CategoryTheory CategoryTheory.Limits Pretriangulated

universe u

/-- Take the derived category of the abelian subcategory of graded-polarizable
MHSs. Its morphisms between complexes and its Ext groups are computed there. -/
def polarizableMhsProperty : ObjectProperty MixedHodgeCat.{u} :=
  GradedPolarizableMHS

abbrev GradedPolarizableMHSCat := (polarizableMhsProperty.{u}).FullSubcategory

instance polarizableMhsProperty_containsZero : (polarizableMhsProperty.{u}).ContainsZero := by
  sorry

instance polarizableMhsProperty_closedUnderKernels :
    (polarizableMhsProperty.{u}).IsClosedUnderKernels := by
  sorry

instance polarizableMhsProperty_closedUnderCokernels :
    (polarizableMhsProperty.{u}).IsClosedUnderCokernels := by
  sorry

instance polarizableMhsProperty_closedUnderFiniteProducts :
    (polarizableMhsProperty.{u}).IsClosedUnderFiniteProducts := by
  sorry

instance gradedPolarizableMhsHasDerivedCategory : HasDerivedCategory (GradedPolarizableMHSCat.{u}) :=
  HasDerivedCategory.standard GradedPolarizableMHSCat.{u}

def boundedPolarizableDerivedProperty :
    ObjectProperty (DerivedCategory GradedPolarizableMHSCat.{u}) :=
  fun C => ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) →
    IsZero ((DerivedCategory.homologyFunctor GradedPolarizableMHSCat n).obj C)

instance boundedPolarizableDerivedProperty_triangulated :
    (boundedPolarizableDerivedProperty.{u}).IsTriangulated := by
  sorry

/-- The source carries the triangulation inherited from the derived category
of graded-polarizable mixed Hodge structures. -/
abbrev PolarizableBoundedDerived :=
  (boundedPolarizableDerivedProperty.{u}).FullSubcategory

/-- The same cochain complex, with each term viewed in the full subcategory. -/
def gradedPolarizableComplex (A : BoundedPolarizableMHSComplex.{u}) :
    CochainComplex GradedPolarizableMHSCat.{u} ℤ where
  X n := ⟨A.complex.X n, A.polarizable n⟩
  d i j := (polarizableMhsProperty.{u}).homMk (A.complex.d i j)
  shape i j h := by
    apply ObjectProperty.hom_ext
    exact A.complex.shape i j h
  d_comp_d' i j k hi hj := by
    apply ObjectProperty.hom_ext
    exact A.complex.d_comp_d' i j k hi hj

/-- The inclusion of bounded complexes followed by localization. -/
def boundedComplexToDerived : BoundedPolarizableMHSComplex.{u} ⥤ PolarizableBoundedDerived.{u} :=
  (boundedPolarizableDerivedProperty.{u}).lift
    (({ obj := gradedPolarizableComplex
        map := fun f => {
          f := fun i => (polarizableMhsProperty.{u}).homMk (f.f i)
          comm' := by
            intro i j hij
            apply ObjectProperty.hom_ext
            exact f.comm' i j hij }
        map_id := by intro A; ext i; rfl
        map_comp := by intro A B C f g; ext i; rfl } :
      BoundedPolarizableMHSComplex.{u} ⥤ CochainComplex GradedPolarizableMHSCat.{u} ℤ) ⋙
      DerivedCategory.Q)
    (by
      intro A
      sorry)

/-- Actual normalized shifts, cones and cone arrows on the category
that is localized in Lemma 3.36. -/
structure NormalizedDerivedConeData where
  shiftOne : BoundedPolarizableNormalizedMHC.{u} ⥤ BoundedPolarizableNormalizedMHC.{u}
  shiftOne_complex : ∀ A, (shiftOne.obj A).complex.filtered.complex =
    A.complex.filtered.complex⟦(1 : ℤ)⟧
  shiftOne_weight : ∀ A (i m : ℤ),
    HEq (((shiftOne.obj A).complex.filtered.weight i).step m)
      ((A.complex.filtered.weight (i+1)).step (m-1))
  shiftOne_hodge : ∀ A (i p : ℤ),
    HEq (((shiftOne.obj A).complex.filtered.hodge i).step p)
      ((A.complex.filtered.hodge (i+1)).step p)
  shiftOne_map : ∀ {A B : BoundedPolarizableNormalizedMHC.{u}} (f : A ⟶ B),
    HEq (FilteredRationalCochainComplex.Map.chainMap (shiftOne.map f))
      ((shiftFunctor (CochainComplex (ModuleCat.{u} ℚ) ℤ) (1 : ℤ)).map
        (FilteredRationalCochainComplex.Map.chainMap f))
  cone : ∀ {A B : BoundedPolarizableNormalizedMHC.{u}}, (A ⟶ B) →
    BoundedPolarizableNormalizedMHC.{u}
  cone_complex : ∀ {A B : BoundedPolarizableNormalizedMHC.{u}} (f : A ⟶ B),
    (cone f).complex.filtered = FilteredRationalCochainComplex.mixedCone f
  inclusion : ∀ {A B : BoundedPolarizableNormalizedMHC.{u}} (f : A ⟶ B), B ⟶ cone f
  inclusion_eq : ∀ {A B : BoundedPolarizableNormalizedMHC.{u}} (f : A ⟶ B),
    HEq (FilteredRationalCochainComplex.Map.chainMap (inclusion f))
      (CochainComplex.mappingCone.inr (FilteredRationalCochainComplex.Map.chainMap f))
  projection : ∀ {A B : BoundedPolarizableNormalizedMHC.{u}} (f : A ⟶ B), cone f ⟶ shiftOne.obj A
  projection_eq : ∀ {A B : BoundedPolarizableNormalizedMHC.{u}} (f : A ⟶ B),
    HEq (FilteredRationalCochainComplex.Map.chainMap (projection f))
      (CochainComplex.mappingCone.triangle (FilteredRationalCochainComplex.Map.chainMap f)).mor₃

/-- The functor on complexes implements marking on the underlying filtered
complexes and on every underlying cochain map. -/
structure MarkingOnBoundedComplexes where
  functor : BoundedPolarizableMHSComplex.{u} ⥤ BoundedPolarizableNormalizedMHC.{u}
  filtered_object : ∀ A, (functor.obj A).complex.filtered = markingFiltered A.complex
  underlying_map : ∀ {A B : BoundedPolarizableMHSComplex.{u}} (f : A ⟶ B),
    HEq (FilteredRationalCochainComplex.Map.chainMap (functor.map f))
      ((MixedHodgeCat.forget.mapHomologicalComplex (ComplexShape.up ℤ)).map f)

structure NormalizedDerivedTriangulation where
  additive : Preadditive (boundedNormalizedDerived.{u})
  zero : HasZeroObject (boundedNormalizedDerived.{u})
  shift : HasShift (boundedNormalizedDerived.{u}) ℤ
  additive_shift :
    letI := additive
    letI := shift
    ∀ a : ℤ, (shiftFunctor (boundedNormalizedDerived.{u}) a).Additive
  pretriangulated :
    letI := additive
    letI := zero
    letI := shift
    letI := additive_shift
    Pretriangulated (boundedNormalizedDerived.{u})
  triangulated :
    letI := additive
    letI := zero
    letI := shift
    letI := additive_shift
    letI := pretriangulated
    IsTriangulated (boundedNormalizedDerived.{u})
  cones : NormalizedDerivedConeData.{u}
  shiftOne_iso :
    letI := shift
    cones.shiftOne ⋙ (targetWeakEquivalence.{u}).Q ≅
      (targetWeakEquivalence.{u}).Q ⋙ shiftFunctor (boundedNormalizedDerived.{u}) (1 : ℤ)
  distinguished_iff :
    letI := additive
    letI := zero
    letI := shift
    letI := additive_shift
    letI := pretriangulated
    ∀ T : Triangle (boundedNormalizedDerived.{u}), T ∈ distTriang _ ↔
      ∃ (A B : BoundedPolarizableNormalizedMHC.{u}) (f : A ⟶ B),
        Nonempty (T ≅ Triangle.mk
          ((targetWeakEquivalence.{u}).Q.map f)
          ((targetWeakEquivalence.{u}).Q.map (cones.inclusion f))
          ((targetWeakEquivalence.{u}).Q.map (cones.projection f) ≫ (shiftOne_iso.app A).hom))

/-- The derived equivalence is compatible with the actual marking functor
by a natural isomorphism. It commutes with shifts and preserves
distinguished triangles in the specified cone triangulation. -/
structure BeilinsonTriangulatedMarking where
  target : NormalizedDerivedTriangulation.{u}
  equivalence : PolarizableBoundedDerived.{u} ≌ boundedNormalizedDerived.{u}
  marking : MarkingOnBoundedComplexes.{u}
  marking_iso : boundedComplexToDerived.{u} ⋙ equivalence.functor ≅
    marking.functor ⋙ (targetWeakEquivalence.{u}).Q
  commShift :
    letI := target.shift
    equivalence.functor.CommShift ℤ
  isTriangulated :
    letI := target.additive
    letI := target.zero
    letI := target.shift
    letI := target.additive_shift
    letI := target.pretriangulated
    letI := commShift
    equivalence.functor.IsTriangulated

theorem lemma_3_36_triangulated_marking : Nonempty BeilinsonTriangulatedMarking.{u} := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

