import CodexAIGCRealSheafificationSectionsCochainMap
import CodexAIGCLocallyZeroSmoothOpenRestriction
import CodexAIGCSmoothSingularSheafificationGlobalRepresentative

/-! The actual raw-global smooth singular cochain map into sections of
its sheafification, and the genuine locally-zero kernel dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open RealSheafificationCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothSingularSheafGlobalSectionsComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  sheafifiedSectionsComplex (smoothSingularPresheafComplex (M := M) I) ⊤

def smoothSingularTopSheafificationUnit :
    smoothSingularCochainComplex (M := (⊤ : Opens M)) I ⟶
      smoothSingularSheafGlobalSectionsComplex (M := M) I :=
  unitSectionsMap (smoothSingularPresheafComplex (M := M) I) ⊤

def smoothSingularGlobalSheafificationUnit :
    smoothSingularCochainComplex (M := M) I ⟶
      smoothSingularSheafGlobalSectionsComplex (M := M) I :=
  (smoothSingularTopOpenCochainIso (M := M) I).hom ≫
    smoothSingularTopSheafificationUnit (M := M) I

lemma smoothSingularTopSheafificationUnit_f (n : ℕ) :
    (smoothSingularTopSheafificationUnit (M := M) I).f n =
      (toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((smoothSingularPresheafComplex (M := M) I).X n)).app (op ⊤) := rfl

lemma smoothSingularTopRestriction_dictionary (U : Opens M) (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n)) :
    (((smoothSingularPresheafComplex (M := M) I).X n).map
      (homOfLE (show U ≤ ⊤ from le_top)).op)
      (((smoothSingularTopOpenCochainIso (M := M) I).hom.f n).hom φ) =
      ((smoothSingularCochainPullback I I (Subtype.val : U → M)
        contMDiff_subtype_val).f n).hom φ := by
  exact congrArg (fun f => (f.f n).hom φ)
    (smoothSingularTopOpenCochainIso_restriction (M := M) I U)

lemma smoothSingularGlobalSheafificationUnit_kernel (n : ℕ)
    (φ : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n)) :
    ((smoothSingularGlobalSheafificationUnit (M := M) I).f n).hom φ = 0 ↔
      IsLocallyZeroSmoothCochain I n φ := by
  change ((unitSectionsMap (smoothSingularPresheafComplex (M := M) I) ⊤).f n)
    (((smoothSingularTopOpenCochainIso (M := M) I).hom.f n).hom φ) = 0 ↔ _
  rw [unitSectionsMap_zero_iff_local_restrictions,
    locallyZeroSmoothCochain_iff_open_restrictions]
  constructor
  · intro h x
    obtain ⟨U,hUt,hxU,he⟩ := h x (show x ∈ (⊤ : Opens M) from trivial)
    refine ⟨U,hxU,?_⟩
    exact (smoothSingularTopRestriction_dictionary I U n φ).symm.trans he
  · intro h x _
    obtain ⟨U,hxU,he⟩ := h x
    refine ⟨U,le_top,hxU,?_⟩
    exact (smoothSingularTopRestriction_dictionary I U n φ).trans he

variable [ParacompactSpace M] [NormalSpace M]

instance smoothSingularTopSheafificationUnit_term_epi (n : ℕ) :
    Epi ((smoothSingularTopSheafificationUnit (M := M) I).f n) := by
  rw [ModuleCat.epi_iff_surjective]
  exact smoothSingularSheafificationUnit_global_surjective (M := M) I n

instance smoothSingularGlobalSheafificationUnit_term_epi (n : ℕ) :
    Epi ((smoothSingularGlobalSheafificationUnit (M := M) I).f n) := by
  change Epi (((smoothSingularTopOpenCochainIso (M := M) I).hom.f n) ≫
    (smoothSingularTopSheafificationUnit (M := M) I).f n)
  infer_instance

instance smoothSingularGlobalSheafificationUnit_epi :
    Epi (smoothSingularGlobalSheafificationUnit (M := M) I) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  infer_instance

end CodexAIGC.MixedHodge.SmoothSingular
