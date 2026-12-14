import CodexAIGCPetersSteenbrinkCh03Sec05DecalageStatements
import CodexAIGCNormalizedMixedHodgeTheorem
import CodexAIGCMixedAbelian
import CodexAIGCPolarization
import CodexAIGCHodgeComplexWeakEquivalence
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Peters–Steenbrink §3.5.2: marking bounded complexes of MHSs

The actual degreewise weight prescription of Beilinson is
  (φW)_m (H^i) = W_(m+i) H^i, whereas F is unchanged.
This defines a REAL filtered rational cochain complex; no fake output MHC
is postulated as an input.

The final equivalence is recorded between actual localizations of
bounded graded-polarizable MHS complexes and normalized MHCs with
bounded polarized cohomology, with a source-to-target marking condition.
Proof deferred. No claim is made that raw unlocalized categories are equivalent.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
open CodexAIGC.MixedHodge
open CategoryTheory
open CategoryTheory.Limits
universe u

/-- The honest forgetful functor sends the zero MHS morphism to the zero
rational linear map; this is required to map cochain complexes. -/
instance mixedHodgeForget_preservesZero :
    (MixedHodgeCat.forget).PreservesZeroMorphisms where
  map_zero X Y := rfl

/-- The explicit filtered rational cochain complex produced by marking.
Its W index is shifted *up by the cochain degree*. -/
def markingFiltered
    (C : CochainComplex MixedHodgeCat.{u} ℤ) :
    FilteredRationalCochainComplex.{u} where
  complex := (MixedHodgeCat.forget.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj C
  weight i := ((C.X i).hodge.weight).shift i
  hodge i := (C.X i).hodge.hodge
  weight_preserves := by
    intro i j m
    rintro y ⟨x,hx,rfl⟩
    by_cases hij : i+1=j
    · subst j
      have h := (C.d i (i+1)).weight_preserves (m+i) ⟨x,hx,rfl⟩
      exact (C.X (i+1)).hodge.weight.monotone (by omega) h
    · have hzero : C.d i j = 0 := C.shape i j hij
      change (C.d i j).linear x ∈ (C.X j).hodge.weight.step (m+j)
      rw [hzero]
      exact Submodule.zero_mem _
  hodge_preserves := by
    intro i j p
    exact (C.d i j).hodge_preserves p

/-- On every term, marking is exactly W_(m+i); this is the central formula
on p.83 (before Lemma 3.36) and not a theorem about RΓ. -/
@[simp] theorem marking_weight_step
    (C : CochainComplex MixedHodgeCat.{u} ℤ) (i m : ℤ) :
    ((markingFiltered C).weight i).step m =
      ((C.X i).hodge.weight).step (m+i) := rfl

/-- Hodge steps are unchanged by marking. -/
@[simp] theorem marking_hodge_step
    (C : CochainComplex MixedHodgeCat.{u} ℤ) (i p : ℤ) :
    ((markingFiltered C).hodge i).step p =
      ((C.X i).hodge.hodge).step p := rfl

/-- The opposite degree shifts in marking and décalage cancel. This
also checks the sign of décalage away from cochain degree zero. -/
@[simp] theorem dec_marking_weight_step
    (C : CochainComplex MixedHodgeCat.{u} ℤ) (i m : ℤ) :
    decWeightStep (markingFiltered C).toWeighted m i = (C.X i).hodge.weight.step m := by
  ext x
  change (x ∈ (C.X i).hodge.weight.step (m-i+i) ∧
    (C.d i (i+1)).linear x ∈ (C.X (i+1)).hodge.weight.step (m-i-1+(i+1))) ↔ _
  have h₁ : m-i+i = m := by omega
  have h₂ : m-i-1+(i+1) = m := by omega
  rw [h₁, h₂]
  constructor
  · exact And.left
  · intro hx
    exact ⟨hx, (C.d i (i+1)).weight_preserves m ⟨x, hx, rfl⟩⟩

/-- Graded-polarizability in Definition 3.1, with genuine rational
polarizations on every weight-graded pure Hodge structure. -/
def GradedPolarizableMHS (H : MixedHodgeCat.{u}) : Prop :=
  ∀ m : ℤ, Nonempty (RationalPolarization (H.hodge.graded m))

/-- The genuine source category of bounded complexes of termwise
graded-polarizable rational MHSs. -/
structure BoundedPolarizableMHSComplex where
  complex : CochainComplex MixedHodgeCat.{u} ℤ
  bounded_below : ∃ a : ℤ, complex.IsStrictlyGE a
  bounded_above : ∃ b : ℤ, complex.IsStrictlyLE b
  polarizable : ∀ i : ℤ, GradedPolarizableMHS (complex.X i)

instance : Category BoundedPolarizableMHSComplex.{u} where
  Hom A B := A.complex ⟶ B.complex
  id A := 𝟙 A.complex
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The source quasi-isomorphism property, with the actual MHS-category
cochain homology, not just the underlying rational cochain complex. -/
def sourceQuasiIso : MorphismProperty BoundedPolarizableMHSComplex.{u} :=
  fun _ _ f => QuasiIso f

/-- A normalized rational MHC with bounded cohomology and polarizable
Hodge structures on the cohomology of each weight-graded complex. That
condition is used by Beilinson's cone construction. -/
structure BoundedPolarizableNormalizedMHC where
  complex : NormalizedRationalMixedHodgeComplex.{u}
  cohomology_bounded : ∃ a b : ℤ, ∀ n : ℤ,
    (n < a ∨ b < n) → IsZero (complex.filtered.complex.homology n)
  polarizable : ∀ n m : ℤ,
    Nonempty (RationalPolarization ((complex.cohomologyMixed n).graded m))
  weightGradedPolarizable : ∀ a n : ℤ,
    Nonempty (RationalPolarization (complex.eOnePure a n))

instance : Category BoundedPolarizableNormalizedMHC.{u} where
  Hom A B := A.complex ⟶ B.complex
  id A := 𝟙 A.complex
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

def targetWeakEquivalence : MorphismProperty BoundedPolarizableNormalizedMHC.{u} :=
  fun _ _ f => QuasiIso f.chainMap

/-- Localization model of D^b of graded-polarizable mixed Hodge structures. -/
abbrev boundedMhsDerived := (sourceQuasiIso.{u}).Localization

/-- Localization of normalized rational MHCs with bounded polarizable
cohomology by their actual unfiltered quasi-isomorphisms. -/
abbrev boundedNormalizedDerived := (targetWeakEquivalence.{u}).Localization

/-- Theorem 3.36, categorical equivalence part, with the exact marking
of each original bounded complex recorded in a commuting isomorphism
of the localized categories. -/
structure BeilinsonMarkingEquivalence where
  equivalence : boundedMhsDerived.{u} ≌ boundedNormalizedDerived.{u}
  marking : ∀ C : BoundedPolarizableMHSComplex.{u},
    ∃ H : BoundedPolarizableNormalizedMHC.{u},
      H.complex.filtered = markingFiltered C.complex ∧
        Nonempty
          (equivalence.functor.obj ((sourceQuasiIso.{u}).Q.obj C) ≅
            ((targetWeakEquivalence.{u}).Q.obj H))

/-- Lemma 3.36: Beilinson marking gives an equivalence of the two bounded
localized categories. The triangulated compatibility is recorded separately:
the current library does not yet supply it as an instance for the
localized normalized-MHC category. -/
theorem lemma_3_36_marking :
    Nonempty BeilinsonMarkingEquivalence.{u} := by
  sorry

/-- The source marking of a bounded complex admits an actual normalized
mixed Hodge complex realization. This is needed to build Lemma 3.36. -/
theorem marking_realization (C : BoundedPolarizableMHSComplex.{u}) :
    ∃ H : BoundedPolarizableNormalizedMHC.{u},
      H.complex.filtered = markingFiltered C.complex := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
