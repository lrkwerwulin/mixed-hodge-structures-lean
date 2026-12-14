import CodexAIGCPuncturedChainPullbackCore20261130

/-!
# Constructing a logarithmic chain pullback from any actual section formula

This is a conditional construction with explicit mathematical inputs:
a family of linear maps on the original logarithmic section spaces, and
its coordinate derivative formula. No chain map, restriction law,
differential law, uniqueness, or logarithmic inclusion square is assumed.
Those properties are proved from the supplied formula and the already
constructed actual punctured pullback.

The construction does not use either original logarithmic existence
specification. It therefore applies to a separately constructed family,
including a special case in which logarithmic sections have been supplied
without the original admitted general existence theorem. This module does
not itself assert that such a family exists for every compact log-pair map.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients
namespace LogPullbackFromLaw

/-- Linear maps on the actual logarithmic section spaces. -/
abbrev Family {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :=
  ∀ (O : Opens C.ambient.analytic.space) (p : ℕ),
    LogarithmicForm C.divisor.analytic O p →ₗ[ℂ]
      LogarithmicForm E.divisor.analytic (Opens.comap P.map.hom O) p

/-- Only the original coordinate derivative formula is required. -/
def FamilyLaw {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (A : Family P) : Prop :=
  ∀ (O : Opens C.ambient.analytic.space) (p : ℕ), LogPullbackLaw P O p (A O p)

/-- The analytic formula forces the map after forgetting the pole
condition to equal the already constructed actual punctured pullback. -/
theorem forgetting {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (A : Family P) (hA : FamilyLaw P A)
    (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : LogarithmicForm C.divisor.analytic O p) :
    PuncturedPullback.sectionMap P O p a.val = (A O p a).val := by
  apply PuncturedPullback.sections_ext E.divisor.analytic (Opens.comap P.map.hom O) p
  intro e y hyO hyD he v
  obtain ⟨g, hg, hyG⟩ := C.ambient.analytic.covers (P.map y)
  exact (PuncturedPullback.sectionMap_law P O p a.val e ⟨g, hg⟩
    y hyO hyD he hyG v).trans (hA O p a e ⟨g, hg⟩ y hyO hyD he hyG v).symm

/-- Uniqueness of section families is a consequence of their formulas. -/
theorem family_unique {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (A B : Family P)
    (hA : FamilyLaw P A) (hB : FamilyLaw P B) : A = B := by
  funext O p
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (forgetting P A hA O p a).symm.trans (forgetting P B hB O p a)

/-- Restriction compatibility is deduced after forgetting the pole
condition, where the constructed punctured pullback is available. -/
theorem sections_restriction {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) {O W : Opens C.ambient.analytic.space}
    (hWO : W ≤ O) (p : ℕ) (a : LogarithmicForm C.divisor.analytic O p) :
    logFormRestrict E.divisor.analytic
        (show (Opens.comap P.map.hom W : Set E.ambient.analytic.space) ⊆
          Opens.comap P.map.hom O from fun y hy => hWO hy) p
          (A O p a) =
      A W p (logFormRestrict C.divisor.analytic hWO p a) := by
  apply Subtype.ext
  change formRestrict E.ambient.analytic
      (Set.inter_subset_inter_left _ (show
        (Opens.comap P.map.hom W : Set E.ambient.analytic.space) ⊆
          Opens.comap P.map.hom O from fun y hy => hWO hy)) p
        (A O p a).val =
    (A W p (logFormRestrict C.divisor.analytic hWO p a)).val
  rw [← forgetting P A hA O p a,
    ← forgetting P A hA W p
      (logFormRestrict C.divisor.analytic hWO p a)]
  exact PuncturedPullback.sectionMap_restriction P hWO p a.val

/-- Exterior differentiation commutes with the logarithmic section
pullback as a consequence of the actual coordinate chain rule. -/
theorem sections_derivative {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : LogarithmicForm C.divisor.analytic O p) :
    logFormDerivative E.divisor.analytic (Opens.comap P.map.hom O) p
        (A O p a) =
      A O (p+1) (logFormDerivative C.divisor.analytic O p a) := by
  apply Subtype.ext
  change formDerivative E.ambient.analytic
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) p (A O p a).val =
    (A O (p+1) (logFormDerivative C.divisor.analytic O p a)).val
  rw [← forgetting P A hA O p a,
    ← forgetting P A hA O (p+1)
      (logFormDerivative C.divisor.analytic O p a)]
  exact PuncturedPullback.sectionMap_derivative P O p a.val

def presheafMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    logFormPresheaf C.divisor.analytic p ⟶
      (Opens.map P.map).op ⋙ logFormPresheaf E.divisor.analytic p where
  app O := ModuleCat.ofHom (A O.unop p)
  naturality := by
    intro O W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (sections_restriction P A hA (leOfHom f.unop) p a).symm

def presheafToImage {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    logFormPresheaf C.divisor.analytic p ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (logarithmicFormSheaf E.divisor.analytic p)).obj :=
  presheafMap P A hA p ≫ Functor.whiskerLeft (Opens.map P.map).op
    (logSectionUnit E.divisor.analytic p)

/-- The constructed sheaf pullback, using only the section pullback. -/
def sheafMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    logarithmicFormSheaf C.divisor.analytic p ⟶
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (logarithmicFormSheaf E.divisor.analytic p) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology C.ambient.analytic.space)
    (ModuleCat ℂ)).homEquiv (logFormPresheaf C.divisor.analytic p)
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (logarithmicFormSheaf E.divisor.analytic p))).symm (presheafToImage P A hA p)

theorem sheafMap_unit {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    logSectionUnit C.divisor.analytic p ≫ (sheafMap P A hA p).hom = presheafToImage P A hA p := by
  let adj := (sheafificationAdjunction (Opens.grothendieckTopology C.ambient.analytic.space)
    (ModuleCat ℂ)).homEquiv (logFormPresheaf C.divisor.analytic p)
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (logarithmicFormSheaf E.divisor.analytic p))
  have h := adj.apply_symm_apply (presheafToImage P A hA p)
  rw [Adjunction.homEquiv_unit] at h
  exact h

theorem sheafMap_apply {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : LogarithmicForm C.divisor.analytic O p) :
    (((sheafMap P A hA p).hom.app (op O)).hom)
      (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) =
    (((logSectionUnit E.divisor.analytic p).app
      (op (Opens.comap P.map.hom O))).hom (A O p a)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (sheafMap_unit P A hA p) (op O)) a

def presheafDerivative {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    logFormPresheaf D p ⟶ logFormPresheaf D (p+1) where
  app O := ModuleCat.ofHom (logFormDerivative D O.unop p)
  naturality := by
    intro O W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p) a.val

theorem differential_unit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    presheafDerivative D p ≫ logSectionUnit D (p+1) =
      logSectionUnit D p ≫ (logDifferential D p).hom :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).unit.naturality (presheafDerivative D p)

theorem differential_unit_apply {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (O : Opens X.space) (p : ℕ)
    (a : LogarithmicForm D O p) :
    (((logDifferential D p).hom.app (op O)).hom)
      (((logSectionUnit D p).app (op O)).hom a) =
    (((logSectionUnit D (p+1)).app (op O)).hom (logFormDerivative D O p a)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (differential_unit D p) (op O)) a).symm

theorem sheafMap_differential {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    sheafMap P A hA p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
      (logDifferential E.divisor.analytic p) =
      logDifferential C.divisor.analytic p ≫ sheafMap P A hA (p+1) := by
  apply PuncturedPullback.sheafification_hom_ext C.ambient.analytic.space
    (logFormPresheaf C.divisor.analytic p)
  intro O a
  change (((logDifferential E.divisor.analytic p).hom.app
      (op (Opens.comap P.map.hom O))).hom)
      ((((sheafMap P A hA p).hom.app (op O)).hom)
        (((logSectionUnit C.divisor.analytic p).app (op O)).hom a)) =
    (((sheafMap P A hA (p+1)).hom.app (op O)).hom)
      ((((logDifferential C.divisor.analytic p).hom.app (op O)).hom)
        (((logSectionUnit C.divisor.analytic p).app (op O)).hom a))
  rw [sheafMap_apply P A hA O p a,
    differential_unit_apply E.divisor.analytic (Opens.comap P.map.hom O) p
      (A O p a),
    differential_unit_apply C.divisor.analytic O p a,
    sheafMap_apply P A hA O (p+1) (logFormDerivative C.divisor.analytic O p a),
    sections_derivative P A hA O p a]

def natMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) :
    logarithmicDeRhamNat C.divisor.analytic ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).mapHomologicalComplex (.up ℕ)).obj
        (logarithmicDeRhamNat E.divisor.analytic) :=
  CochainComplex.ofHom (fun p => sheafMap P A hA p) (by
    intro p
    simpa only [Functor.mapHomologicalComplex_obj_d, logarithmicDeRhamNat,
      CochainComplex.of_d] using sheafMap_differential P A hA p)

/-- Actual logarithmic chain pullback constructed from sections.
The supplied section formula is its only logarithmic pullback input. -/
def integerMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) :
    logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic) :=
  CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map)
    (logarithmicDeRhamNat E.divisor.analytic) ComplexShape.embeddingUpNat (natMap P A hA) ≫
      (PuncturedPullback.mappedDirectImageIso P.map
        (logarithmicDeRham E.divisor.analytic)).hom

theorem integerMap_f {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (n : ℤ) :
    (integerMap P A hA).f n =
      (CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map)
        (logarithmicDeRhamNat E.divisor.analytic) ComplexShape.embeddingUpNat (natMap P A hA)).f n := by
  simp only [integerMap, HomologicalComplex.comp_f,
    PuncturedPullback.mappedDirectImageIso_hom_f]
  exact Category.comp_id _

theorem integerMap_normalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    (logarithmicTermIso C.divisor.analytic p).inv ≫ (integerMap P A hA).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        (logarithmicTermIso E.divisor.analytic p).hom = sheafMap P A hA p := by
  rw [integerMap_f]
  exact CodexAIGC.ScalarDirectImageComplex.extension_normalized
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map)
    (logarithmicDeRhamNat C.divisor.analytic) (logarithmicDeRhamNat E.divisor.analytic)
    ComplexShape.embeddingUpNat (natMap P A hA) p

/-- The same normalization predicate as the original chain specification,
spelled independently so its proof need not invoke that specification. -/
def Normalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A)
    (u : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic)) : Prop :=
  ∀ (p : ℕ) (O : Opens C.ambient.analytic.space) (a : LogarithmicForm C.divisor.analytic O p),
    ((((logarithmicTermIso C.divisor.analytic p).inv ≫ u.f p ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        (logarithmicTermIso E.divisor.analytic p).hom).hom.app (op O)).hom)
      (((logSectionUnit C.divisor.analytic p).app (op O)).hom a) =
    (((logSectionUnit E.divisor.analytic p).app
      (op (Opens.comap P.map.hom O))).hom (A O p a))

theorem integerMap_normalization {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) : Normalized P A hA (integerMap P A hA) := by
  intro p O a
  rw [integerMap_normalized]
  exact sheafMap_apply P A hA O p a

/-- Uniqueness is proved on the original sheafification generators in
nonnegative degrees and from the zero source in negative degrees. -/
theorem unique_normalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A)
    (u v : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic))
    (hu : Normalized P A hA u) (hv : Normalized P A hA v) : u = v := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | ofNat p =>
    change u.f (p : ℤ) = v.f (p : ℤ)
    apply (cancel_epi (logarithmicTermIso C.divisor.analytic p).inv).1
    apply (cancel_mono ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
      (logarithmicTermIso E.divisor.analytic p).hom)).1
    simp only [Category.assoc]
    apply PuncturedPullback.sheafification_hom_ext C.ambient.analytic.space
      (logFormPresheaf C.divisor.analytic p)
    intro O a
    exact (hu p O a).trans (hv p O a).symm
  | negSucc n =>
    have hzero : IsZero ((logarithmicDeRham C.divisor.analytic).X (Int.negSucc n)) :=
      (logarithmicDeRhamNat C.divisor.analytic).isZero_extend_X
        ComplexShape.embeddingUpNat (Int.negSucc n) (fun p hp => by
          change (p : ℤ) = Int.negSucc n at hp
          omega)
    exact hzero.eq_of_src _ _

/-- Unique existence follows from the constructed map and the generator
argument; the old chain-existence theorem is not used. -/
theorem existsUnique_normalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) :
    ∃! u : logarithmicDeRham C.divisor.analytic ⟶
      directImageComplex ℂ P.map (logarithmicDeRham E.divisor.analytic), Normalized P A hA u :=
  ⟨integerMap P A hA, integerMap_normalization P A hA,
    fun u hu => unique_normalized P A hA u (integerMap P A hA) hu (integerMap_normalization P A hA)⟩

theorem sheafMap_logInclusion {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    sheafMap P A hA p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        (PuncturedPullback.logInclusionSheaf E.divisor.analytic p) =
      PuncturedPullback.logInclusionSheaf C.divisor.analytic p ≫
        PuncturedPullback.sheafMap P p := by
  apply PuncturedPullback.sheafification_hom_ext C.ambient.analytic.space
    (logFormPresheaf C.divisor.analytic p)
  intro O a
  change (((PuncturedPullback.logInclusionSheaf E.divisor.analytic p).hom.app
      (op (Opens.comap P.map.hom O))).hom)
      ((((sheafMap P A hA p).hom.app (op O)).hom)
        (((logSectionUnit C.divisor.analytic p).app (op O)).hom a)) =
    (((PuncturedPullback.sheafMap P p).hom.app (op O)).hom)
      ((((PuncturedPullback.logInclusionSheaf C.divisor.analytic p).hom.app (op O)).hom)
        (((logSectionUnit C.divisor.analytic p).app (op O)).hom a))
  rw [sheafMap_apply P A hA O p a,
    PuncturedPullback.logInclusion_unit_apply E.divisor.analytic
      (Opens.comap P.map.hom O) p (A O p a),
    PuncturedPullback.logInclusion_unit_apply C.divisor.analytic O p a,
    PuncturedPullback.sheafMap_apply P O p a.val,
    forgetting P A hA O p a]

theorem integerMap_logInclusion_component {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) (p : ℕ) :
    (integerMap P A hA).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        ((logInclusion E.divisor.analytic).f (p : ℤ)) =
      (logInclusion C.divisor.analytic).f (p : ℤ) ≫
        (PuncturedPullback.integerMap P).f (p : ℤ) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map
  apply (cancel_epi (logarithmicTermIso C.divisor.analytic p).inv).1
  apply (cancel_mono (F.map (PuncturedPullback.termIso E.divisor.analytic p).hom)).1
  simp only [Category.assoc]
  rw [← F.map_comp, PuncturedPullback.logInclusion_component E.divisor.analytic p,
    F.map_comp, PuncturedPullback.integerMap_component P p]
  rw [← Category.assoc ((logInclusion C.divisor.analytic).f (p : ℤ))
    (PuncturedPullback.termIso C.divisor.analytic p).hom (PuncturedPullback.sheafMap P p),
    PuncturedPullback.logInclusion_component C.divisor.analytic p]
  have h := sheafMap_logInclusion P A hA p
  rw [← integerMap_normalized P A hA p] at h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- Strict naturality for the chain map actually constructed from the
logarithmic sections, with only the supplied section formula as a logarithmic input. -/
theorem integerMap_logInclusion {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) :
    integerMap P A hA ≫ directImageComplexMap ℂ P.map (logInclusion E.divisor.analytic) =
      logInclusion C.divisor.analytic ≫ PuncturedPullback.integerMap P := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | ofNat p =>
    change (integerMap P A hA).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        ((logInclusion E.divisor.analytic).f (p : ℤ)) =
      (logInclusion C.divisor.analytic).f (p : ℤ) ≫
        (PuncturedPullback.integerMap P).f (p : ℤ)
    exact integerMap_logInclusion_component P A hA p
  | negSucc n =>
    have hzero : IsZero ((logarithmicDeRham C.divisor.analytic).X (Int.negSucc n)) :=
      (logarithmicDeRhamNat C.divisor.analytic).isZero_extend_X
        ComplexShape.embeddingUpNat (Int.negSucc n) (fun p hp => by
          change (p : ℤ) = Int.negSucc n at hp
          omega)
    exact hzero.eq_of_src _ _

/-- The same independently constructed map between the original
bounded-below logarithmic objects. -/
def plusMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) :
    logarithmicPlus C.divisor.analytic ⟶
      directImagePlus ℂ P.map (logarithmicPlus E.divisor.analytic) := ⟨integerMap P A hA⟩

theorem plusMap_logToPunctured {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E)
    (A : Family P) (hA : FamilyLaw P A) :
    plusMap P A hA ≫
        (⟨directImageComplexMap ℂ P.map (logInclusion E.divisor.analytic)⟩ :
          directImagePlus ℂ P.map (logarithmicPlus E.divisor.analytic) ⟶
            directImagePlus ℂ P.map (puncturedPlus E.divisor.analytic)) =
      logToPunctured C.divisor.analytic ≫ PuncturedPullback.plusMap P := by
  apply ObjectProperty.hom_ext
  exact integerMap_logInclusion P A hA

end LogPullbackFromLaw
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
