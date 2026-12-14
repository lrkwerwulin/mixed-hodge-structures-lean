import CodexAIGCNativeGodementSectionsBoundedFunctor
import CodexAIGCSubcomplexOfDegreeSubobjects

/-! Sections supported in a closed set and the corrected lowest-degree
clause of Corollary 2.40. The open argument is the complement of the support. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open NativeModuleSheaves

variable (R : Type) [CommRing R] (X : TopCat) (U : Opens X)

private def restrictSections (S : ModuleSheaf R X) :
    S.obj.obj (op ⊤) ⟶ S.obj.obj (op U) :=
  S.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op

/-- Sections with support in X minus U are the kernel of restriction to U. -/
def sectionsWithSupport : ModuleSheaf R X ⥤ ModuleCat R where
  obj S := kernel (restrictSections R X U S)
  map f := kernel.map _ _ (f.hom.app (op ⊤)) (f.hom.app (op U))
    (f.hom.naturality (homOfLE (show U ≤ ⊤ from le_top)).op)
  map_id S := by
    apply (cancel_mono (kernel.ι (restrictSections R X U S))).1
    simp
  map_comp {S T V} f g := by
    apply (cancel_mono (kernel.ι (restrictSections R X U V))).1
    simp [Category.assoc]

instance : (sectionsWithSupport R X U).PreservesZeroMorphisms where
  map_zero S T := by
    apply (cancel_mono (kernel.ι (restrictSections R X U T))).1
    simp [sectionsWithSupport]

/-- Godement total resolution followed by sections with support. -/
def supportedGodementComplex :
    CochainComplex.Plus (ModuleSheaf R X) ⥤ CochainComplex (ModuleCat R) ℤ :=
  nativeBoundedGodementTotalFunctor R X ⋙ ObjectProperty.ι _ ⋙
    (sectionsWithSupport R X U).mapHomologicalComplex (.up ℤ)

/-- Supported hypercohomology, on the actual Godement complex. -/
def supportedHypercohomology (n : ℤ) : CochainComplex.Plus (ModuleSheaf R X) ⥤ ModuleCat R :=
  supportedGodementComplex R X U ⋙ HomologicalComplex.homologyFunctor _ _ n

private def singleton (S : ModuleSheaf R X) (r : ℤ) : CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨(HomologicalComplex.single _ (.up ℤ) r).obj S, ⟨r, by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      exact HomologicalComplex.isZero_single_obj_X (.up ℤ) r S i (by omega)⟩⟩

private def singletonMap (r : ℤ) {S T : ModuleSheaf R X} (f : S ⟶ T) :
    singleton R X S r ⟶ singleton R X T r :=
  ObjectProperty.homMk ((HomologicalComplex.single _ (.up ℤ) r).map f)

/-- The term cohomology H^q_Y(X,S), with the complex concentrated at r.
The total degree q+r cancels that placement. -/
abbrev supportedTermCohomology (S : ModuleSheaf R X) (r q : ℤ) :=
  (supportedHypercohomology R X U (q+r)).obj (singleton R X S r)

/-- The actual differential on the row of term cohomology, with both
singleton complexes placed in the same degree to use the induced map. -/
def supportedTermDifferential (K : CochainComplex.Plus (ModuleSheaf R X)) (s c : ℤ) :
    supportedTermCohomology R X U (K.obj.X s) s c ⟶
      supportedTermCohomology R X U (K.obj.X (s+1)) s c :=
  (supportedHypercohomology R X U (c+s)).map (singletonMap R X s (K.obj.d s (s+1)))

private def truncationSubobject (K : CochainComplex.Plus (ModuleSheaf R X)) (s : ℤ) :
    Subobject K.obj :=
  Classical.choose (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex K.obj s)

/-- The stupid truncation F^s K, with its actual inclusion in K. -/
def supportedTruncation (K : CochainComplex.Plus (ModuleSheaf R X)) (s : ℤ) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨truncationSubobject R X K s, ⟨s, by
      rw [CochainComplex.isStrictlyGE_iff]
      intro i hi
      exact (Classical.choose_spec (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
        K.obj s) i).2 hi⟩⟩

/-- The grade projection F^s K to the isolated degree-s term. -/
def supportedTruncationProjection (K : CochainComplex.Plus (ModuleSheaf R X)) (s : ℤ) :
    supportedTruncation R X K s ⟶ singleton R X (K.obj.X s) s :=
  ObjectProperty.homMk (HomologicalComplex.mkHomToSingle
    ((truncationSubobject R X K s).arrow.f s) (by
      intro i hi
      apply IsZero.eq_of_src
      apply (Classical.choose_spec
        (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex K.obj s) i).2
      change i + 1 = s at hi
      omega))

/-- Corollary 2.40 with the term-cohomology vanishing as a hypothesis.
The lowest possible group is the kernel of the outgoing row differential.
The identifying isomorphism lifts the actual grade projection. -/
theorem corollary_2_40_of_term_vanishing
    (K : CochainComplex.Plus (ModuleSheaf R X)) (s c : ℤ)
    (h : ∀ r q : ℤ, s ≤ r → q < c →
      IsZero (supportedTermCohomology R X U (K.obj.X r) r q)) :
    (∀ m : ℤ, m < s+c → IsZero ((supportedHypercohomology R X U m).obj
      (supportedTruncation R X K s))) ∧
    ∃ e : (supportedHypercohomology R X U (c+s)).obj (supportedTruncation R X K s) ≅
        kernel (supportedTermDifferential R X U K s c),
      e.hom ≫ kernel.ι _ = (supportedHypercohomology R X U (c+s)).map
        (supportedTruncationProjection R X K s) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
