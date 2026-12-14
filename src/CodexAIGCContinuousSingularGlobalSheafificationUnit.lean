import CodexAIGCRealSheafificationSectionsCochainMap
import CodexAIGCLocallyZeroContinuousOpenRestriction
import CodexAIGCContinuousSheafificationOpenRepresentative
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.EMetricSpace.Paracompact

/-! The actual raw-global continuous singular cochain map into sections of
its sheafification, and the genuine locally-zero kernel dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open RealSheafificationCochains
variable {M : Type} [TopologicalSpace M]

def continuousSingularSheafGlobalSectionsComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  sheafifiedSectionsComplex (continuousCochainPresheafComplex ℝ M ) ⊤

def continuousSingularTopSheafificationUnit :
    continuousSingularCochainComplex (M := (⊤ : Opens M)) ⟶
      continuousSingularSheafGlobalSectionsComplex (M := M) :=
  unitSectionsMap (continuousCochainPresheafComplex ℝ M ) ⊤

def continuousSingularGlobalSheafificationUnit :
    continuousSingularCochainComplex (M := M) ⟶
      continuousSingularSheafGlobalSectionsComplex (M := M) :=
  (continuousSingularTopOpenCochainIso (M := M) ).hom ≫
    continuousSingularTopSheafificationUnit (M := M)

lemma continuousSingularTopSheafificationUnit_f (n : ℕ) :
    (continuousSingularTopSheafificationUnit (M := M) ).f n =
      (toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((continuousCochainPresheafComplex ℝ M ).X n)).app (op ⊤) := rfl

lemma continuousSingularTopRestriction_dictionary (U : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((continuousSingularChainComplex (M := M) ).X n)) :
    (((continuousCochainPresheafComplex ℝ M ).X n).map
      (homOfLE (show U ≤ ⊤ from le_top)).op)
      (((continuousSingularTopOpenCochainIso (M := M) ).hom.f n).hom φ) =
      ((openContinuousCochainPullback (Subtype.val : U → M)
        continuous_subtype_val).f n).hom φ := by
  exact congrArg (fun f => (f.f n).hom φ)
    (continuousSingularTopOpenCochainIso_restriction (M := M) U)

lemma continuousSingularGlobalSheafificationUnit_kernel (n : ℕ)
    (φ : Module.Dual ℝ ((continuousSingularChainComplex (M := M) ).X n)) :
    ((continuousSingularGlobalSheafificationUnit (M := M) ).f n).hom φ = 0 ↔
      IsLocallyZeroContinuousCochain n φ := by
  change ((unitSectionsMap (continuousCochainPresheafComplex ℝ M ) ⊤).f n)
    (((continuousSingularTopOpenCochainIso (M := M) ).hom.f n).hom φ) = 0 ↔ _
  rw [unitSectionsMap_zero_iff_local_restrictions,
    locallyZeroContinuousCochain_iff_open_restrictions]
  constructor
  · intro h x
    obtain ⟨U,hUt,hxU,he⟩ := h x (show x ∈ (⊤ : Opens M) from trivial)
    refine ⟨U,hxU,?_⟩
    exact (continuousSingularTopRestriction_dictionary U n φ).symm.trans he
  · intro h x _
    obtain ⟨U,hxU,he⟩ := h x
    refine ⟨U,le_top,hxU,?_⟩
    exact (continuousSingularTopRestriction_dictionary U n φ).trans he

variable [MetrizableSpace M]

instance continuousSingularTopSheafificationUnit_term_epi (n : ℕ) :
    Epi ((continuousSingularTopSheafificationUnit (M := M) ).f n) := by
  rw [ModuleCat.epi_iff_surjective]
  letI := TopologicalSpace.metrizableSpaceMetric M
  letI := TopologicalSpace.metrizableSpaceMetric (⊤ : Opens M)
  exact continuousSingularSheafificationUnit_sections_surjective (⊤ : Opens M) n

instance continuousSingularGlobalSheafificationUnit_term_epi (n : ℕ) :
    Epi ((continuousSingularGlobalSheafificationUnit (M := M) ).f n) := by
  change Epi (((continuousSingularTopOpenCochainIso (M := M) ).hom.f n) ≫
    (continuousSingularTopSheafificationUnit (M := M) ).f n)
  infer_instance

instance continuousSingularGlobalSheafificationUnit_epi :
    Epi (continuousSingularGlobalSheafificationUnit (M := M) ) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  infer_instance

end CodexAIGC.MixedHodge.ContinuousSingular
