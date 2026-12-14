import CodexAIGCNativeGeneralSheafMixedHodgeMorphisms
import CodexAIGCNativeGodementSectionsBoundedFunctor
import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import CodexAIGCFieldMixedGrothendieckGroup
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import CodexAIGCNativeSheafConeComparisons
import CodexAIGCPetersSteenbrinkCh03Sec03EulerStatements
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

/-! Peters–Steenbrink §3.4, general sheaf statement declarations.
All nontrivial unproved assertions will be kept as explicit `sorry`, with
actual sheaf mapping cones and actual continuous-map pushforwards. -/

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CodexAIGC.MixedHodge.NativeSheafCoefficients

variable {R : Subring ℝ} [IsNoetherianRing R]
    [CanonicalRationalization.HasField R]
variable {X : TopCat}
variable {H J : NativeGeneralSheafMixedHodgeComplex R X}
variable (f : NativeGeneralSheafMixedHodgeComplex.Hom H J)

/-- The *actual* original-R mapping cone of the underlying sheaf map. -/
def originalCone : CochainComplex (ModuleSheaf R X) ℤ :=
  CochainComplex.mappingCone f.source.hom

/-- The actual rationalized mapping cone; not an unconstrained replacement. -/
def rationalizedCone :
    CochainComplex (ModuleSheaf (CanonicalRationalization.Carrier R) X) ℤ :=
  CochainComplex.mappingCone f.rationalized.chainMap

/-- The actual complexified mapping cone. -/
def complexCone : CochainComplex (ModuleSheaf ℂ X) ℤ :=
  CochainComplex.mappingCone f.native.weighted.chainMap

/-- The canonical short exact sequence J → Cone(f) → H[1]
of actual R-module sheaf complexes. -/
theorem theorem_3_22_2_rawExact :
    (CochainComplex.mappingCone.triangleRotateShortComplex f.source.hom).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let s := CochainComplex.mappingCone.triangleRotateShortComplexSplitting f.source.hom i
  exact { mono_f := s.mono_f, epi_g := s.epi_g, exact := s.exact }

/-- The usual direct image functor of module sheaves along any continuous map,
formed from the inverse-image functor on open subsets. -/
def directImage (R : Type) [CommRing R] {X Y : TopCat} (g : X ⟶ Y) :
    ModuleSheaf R X ⥤ ModuleSheaf R Y :=
  TopCat.Sheaf.pushforward (ModuleCat R) g

/-- Direct image is a right adjoint and hence preserves zero morphisms. -/
instance directImage_preservesZero (R : Type) [CommRing R]
    {X Y : TopCat} (g : X ⟶ Y) :
    (directImage R g).PreservesZeroMorphisms := by
  letI : (TopCat.Sheaf.pushforward (ModuleCat R) g).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) g).isRightAdjoint
  change (TopCat.Sheaf.pushforward (ModuleCat R) g).PreservesZeroMorphisms
  infer_instance

/-- Lemma–Definition 3.25: the underlying derived direct-image representative
is the direct image of the genuine bounded Godement resolution. -/
def derivedDirectImageSource (Y : TopCat) (g : X ⟶ Y)
    (H : NativeGeneralSheafMixedHodgeComplex R X) :
    CochainComplex (ModuleSheaf R Y) ℤ :=
  ((directImage R g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((nativeBoundedGodementTotalFunctor R X).obj H.source).obj


/-- The concrete degree-i W_m part of the sheaf cone over the rationalized
map: W_(m-1) of the shifted source, plus W_m of the target. The subobject
is the genuine categorical image inside the actual mapping-cone term. -/
def coneWeightRationalStep (m i : ℤ) :
    Subobject ((rationalizedCone f).X i) :=
  imageSubobject (
    biprod.map
      (((H.rationalized.weight.step (m-1)).arrow).f (i+1))
      (((J.rationalized.weight.step m).arrow).f i) ≫
        (homotopyCofiber.XIsoBiprod f.rationalized.chainMap i (i+1) rfl).inv)

/-- The complexified W_m cone filtration has the same m-1/m shift. -/
def coneWeightComplexStep (m i : ℤ) :
    Subobject ((complexCone f).X i) :=
  imageSubobject (
    biprod.map
      (((H.native.weight.step (m-1)).arrow).f (i+1))
      (((J.native.weight.step m).arrow).f i) ≫
        (homotopyCofiber.XIsoBiprod f.native.weighted.chainMap i (i+1) rfl).inv)

/-- The complexified F^p cone filtration uses the *same* Hodge index p
on both cone summands (no weight shift in F). -/
def coneHodgeComplexStep (p i : ℤ) :
    Subobject ((complexCone f).X i) :=
  imageSubobject (
    biprod.map
      (((H.native.hodge.step p).arrow).f (i+1))
      (((J.native.hodge.step p).arrow).f i) ≫
        (homotopyCofiber.XIsoBiprod f.native.weighted.chainMap i (i+1) rfl).inv)

/-- Theorem 3.22(1), full sheaf-level specification.
The MHC *on the actual mapping cone* is required to match W and F in
every degree via the canonical cone-biproduct identifications. -/
structure ConeMixedHodgePresentation where
  mixed : NativeGeneralSheafMixedHodgeComplex R X
  sourceIso : mixed.source.obj ≅ originalCone f
  rationalizedIso : mixed.rationalized.complex ≅ rationalizedCone f
  nativeIso : mixed.native.complex ≅ complexCone f
  rationalWeight : ∀ m i : ℤ,
    imageSubobject
      ((mixed.rationalized.weight.step m).arrow.f i ≫
        rationalizedIso.hom.f i) = coneWeightRationalStep f m i
  nativeWeight : ∀ m i : ℤ,
    imageSubobject
      ((mixed.native.weight.step m).arrow.f i ≫
        nativeIso.hom.f i) = coneWeightComplexStep f m i
  nativeHodge : ∀ p i : ℤ,
    imageSubobject
      ((mixed.native.hodge.step p).arrow.f i ≫
        nativeIso.hom.f i) = coneHodgeComplexStep f p i
  firstComparison_actual :
    let Q := (Comparison.cochainQuasiIso (C := ModuleSheaf R X)).Q
    Q.map sourceIso.inv ≫ NativeSheafConeComparisons.localized
      (NativeSheafConeComparisons.unfilteredFirst mixed) ≫
      Q.map ((restrictComplex X (algebraMap R (CanonicalRationalization.Carrier R))).map
        rationalizedIso.hom) =
      NativeSheafConeComparisons.localized (NativeSheafConeComparisons.firstConeComparison f)
  secondComparison_actual :
    let Q := (Comparison.cochainQuasiIso (C := ModuleSheaf (CanonicalRationalization.Carrier R) X)).Q
    Q.map rationalizedIso.inv ≫ NativeSheafConeComparisons.localized
      (NativeSheafConeComparisons.unfilteredSecond mixed) ≫
      Q.map ((restrictComplex X (algebraMap (CanonicalRationalization.Carrier R) ℂ)).map
        nativeIso.hom) =
      NativeSheafConeComparisons.localized (NativeSheafConeComparisons.secondConeComparison f)

/-- Theorem 3.22(1), sheaf mixed cone exists with source and bifiltration
given explicitly as above; proof and comparison-zigzag construction deferred. -/
theorem theorem_3_22_1_sheaf : Nonempty (ConeMixedHodgePresentation f) := by
  sorry


/-- Actual original-R hypercohomology carrier of a sheaf MHC. -/
abbrev sheafHypercohomology
    (A : NativeGeneralSheafMixedHodgeComplex R X) (n : ℤ) :=
  (hypercohomologyComparisonFunctor X R n).obj A.source

/-- Finiteness is part of the input mixed Hodge complex of sheaves, not
an assumed output of the cone or derived-global-sections theorem. -/
instance finiteSheafHypercohomology
    (A : NativeGeneralSheafMixedHodgeComplex R X) (n : ℤ) :
    Module.Finite R (sheafHypercohomology A n) := A.cohomology_finite n

/-- A mixed Hodge structure on this genuine hypercohomology carrier.
The graded-purity assertion itself is Theorem 3.18 and is NOT assumed
as an input field in the original sheaf MHC. -/
abbrev HypercohomologyMixedHodge
    (A : NativeGeneralSheafMixedHodgeComplex R X) (n : ℤ) :=
  letI := A.cohomology_finite n
  CanonicalRationalization.MixedHodgeStructure R (sheafHypercohomology A n)

/-- The canonical inclusion in the actual cone, transferred through a
proposed sheaf MHC realization's source-complex isomorphism. -/
def coneInclusion
    (D : ConeMixedHodgePresentation f) :
    J.source ⟶ D.mixed.source :=
  ObjectProperty.homMk
    (CochainComplex.mappingCone.inr f.source.hom ≫ D.sourceIso.inv)

/-- The actual third arrow of the original mapping-cone triangle. -/
def coneProjection (D : ConeMixedHodgePresentation f) :
    D.mixed.source ⟶ Ch04.shiftPlus R X H.source (1 : ℤ) :=
  ObjectProperty.homMk (D.sourceIso.hom ≫ (CochainComplex.mappingCone.triangle f.source.hom).mor₃)

def coneHypercohomologyBoundary (D : ConeMixedHodgePresentation f) (n : ℤ) :
    sheafHypercohomology D.mixed n ⟶ sheafHypercohomology H (n+1) :=
  (hypercohomologyComparisonFunctor X R n).map (coneProjection f D) ≫
    (Ch04.hypercohomologyShiftIso R X H.source 1 n).hom

/-- Theorem 3.22(2) at the level of actual hypercohomology mixed Hodge
structures. All three Hodge structures come from the Godement realization
of 3.18. Every linear map, including the boundary, is fixed by the
original cone triangle and its standard shift comparison. -/
structure ConeHypercohomologyLongExact
    (D : ConeMixedHodgePresentation f) where
  realization : Sec03_03.SheafCohomologyMHSRealization R X
  sourceHodge : ∀ n : ℤ, HypercohomologyMixedHodge H n
  targetHodge : ∀ n : ℤ, HypercohomologyMixedHodge J n
  coneHodge : ∀ n : ℤ, HypercohomologyMixedHodge D.mixed n
  sourceHodge_eq : ∀ n, sourceHodge n = realization.object H n
  targetHodge_eq : ∀ n, targetHodge n = realization.object J n
  coneHodge_eq : ∀ n, coneHodge n = realization.object D.mixed n
  forward : ∀ n : ℤ, RationalizedCoefficientMixedHodgeMorphism
    (sourceHodge n) (targetHodge n)
  inclusion : ∀ n : ℤ, RationalizedCoefficientMixedHodgeMorphism
    (targetHodge n) (coneHodge n)
  connecting : ∀ n : ℤ, RationalizedCoefficientMixedHodgeMorphism
    (coneHodge n) (sourceHodge (n+1))
  forward_actual : ∀ n : ℤ, (forward n).linear =
    ((hypercohomologyComparisonFunctor X R n).map f.source).hom
  inclusion_actual : ∀ n : ℤ, (inclusion n).linear =
    ((hypercohomologyComparisonFunctor X R n).map (coneInclusion f D)).hom
  connecting_actual : ∀ n : ℤ, (connecting n).linear =
    (coneHypercohomologyBoundary f D n).hom
  exact_source : ∀ n : ℤ,
    LinearMap.range (connecting n).linear =
      LinearMap.ker (forward (n+1)).linear
  exact_target : ∀ n : ℤ,
    LinearMap.range (forward n).linear =
      LinearMap.ker (inclusion n).linear
  exact_cone : ∀ n : ℤ,
    LinearMap.range (inclusion n).linear =
      LinearMap.ker (connecting n).linear

/-- Theorem 3.22(2): existence of the long exact MHS sequence, conditional
on the actual mixed-cone presentation from part (1). -/
theorem theorem_3_22_2_sheafLongExact
    (D : ConeMixedHodgePresentation f) :
    Nonempty (ConeHypercohomologyLongExact f D) := by
  sorry


/-- Bounded below subcomplexes of an actual module-sheaf complex are bounded
below; this reuses the already proved sheaf subobject lemma. -/
def boundedSubcomplex
    (A : Type) [CommRing A] {Z : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf A Z)) (P : Subobject C.obj) :
    CochainComplex.Plus (ModuleSheaf A Z) :=
  ⟨P, by
    obtain ⟨N,hN⟩ := C.property
    letI := hN
    exact ⟨N, subcomplex_isStrictlyGE P N⟩⟩

/-- The actual inclusion of the bounded filtered-step complex. -/
def boundedSubcomplexIncl
    (A : Type) [CommRing A] {Z : TopCat}
    (C : CochainComplex.Plus (ModuleSheaf A Z)) (P : Subobject C.obj) :
    boundedSubcomplex A C P ⟶ C :=
  ObjectProperty.homMk P.arrow

/-- The canonical derived pushforward of a filtration step, represented
as an image subcomplex of f_* Godement(C). The Godement functor and
the continuous-map direct-image functor are concrete constructors. -/
def derivedImageStep (A : Type) [CommRing A] {Z Y : TopCat}
    (g : Z ⟶ Y) (C : CochainComplex.Plus (ModuleSheaf A Z))
    (P : Subobject C.obj) :
    Subobject
      (((directImage A g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((nativeBoundedGodementTotalFunctor A Z).obj C).obj) :=
  imageSubobject (
    ((directImage A g).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((nativeBoundedGodementTotalFunctor A Z).map
        (boundedSubcomplexIncl A C P)).hom))

/-- The actual derived direct-image representative for rationalized sheaf
coefficients, computed from the genuine rationalized Godement resolution. -/
def derivedDirectImageRationalized (Y : TopCat) (g : X ⟶ Y)
    (A : NativeGeneralSheafMixedHodgeComplex R X) :
    CochainComplex (ModuleSheaf (CanonicalRationalization.Carrier R) Y) ℤ :=
  ((directImage (CanonicalRationalization.Carrier R) g).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj
      ((nativeBoundedGodementTotalFunctor
        (CanonicalRationalization.Carrier R) X).obj A.rationalized.toPlus).obj

/-- The actual derived direct-image representative for the complexified
underlying sheaf complex, before applying the two filtrations. -/
def derivedDirectImageComplex (Y : TopCat) (g : X ⟶ Y)
    (A : NativeGeneralSheafMixedHodgeComplex R X) :
    CochainComplex (ModuleSheaf ℂ Y) ℤ :=
  ((directImage ℂ g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((nativeBoundedGodementTotalFunctor ℂ X).obj
      ⟨A.native.complex, A.native.boundedBelow⟩).obj

/-- Underlying carrier and filtration data for a direct image. The
full construction of 3.25, including its two pushed comparisons, is
`lemma_definition_3_25_directImage` in the DirectImage module. -/
structure DerivedDirectImagePresentation (Y : TopCat) (g : X ⟶ Y)
    (A : NativeGeneralSheafMixedHodgeComplex R X) where
  mixed : NativeGeneralSheafMixedHodgeComplex R Y
  originalIso : mixed.source.obj ≅ derivedDirectImageSource Y g A
  rationalizedIso : mixed.rationalized.complex ≅ derivedDirectImageRationalized Y g A
  nativeIso : mixed.native.complex ≅ derivedDirectImageComplex Y g A
  rationalWeight : ∀ m : ℤ,
    imageSubobject ((mixed.rationalized.weight.step m).arrow ≫
      rationalizedIso.hom) =
        derivedImageStep (CanonicalRationalization.Carrier R) g A.rationalized.toPlus
          (A.rationalized.weight.step m)
  nativeWeight : ∀ m : ℤ,
    imageSubobject ((mixed.native.weight.step m).arrow ≫
      nativeIso.hom) =
        derivedImageStep ℂ g
          ⟨A.native.complex, A.native.boundedBelow⟩ (A.native.weight.step m)
  nativeHodge : ∀ p : ℤ,
    imageSubobject ((mixed.native.hodge.step p).arrow ≫
      nativeIso.hom) =
        derivedImageStep ℂ g
          ⟨A.native.complex, A.native.boundedBelow⟩ (A.native.hodge.step p)

/-- The carrier presentation exists. The book's comparison-normalized
direct image is specified separately in the DirectImage module. -/
theorem exists_directImageCarrierPresentation (Y : TopCat) (g : X ⟶ Y)
    (A : NativeGeneralSheafMixedHodgeComplex R X) :
    Nonempty (DerivedDirectImagePresentation Y g A) := by
  sorry

/-- A carrier-level Hodge presentation. Its Hodge structures and map
are unspecified, so this auxiliary structure is weaker than 3.25. -/
structure DerivedDirectImageHypercohomologyIso
    {Y : TopCat} {g : X ⟶ Y} {A : NativeGeneralSheafMixedHodgeComplex R X}
    (D : DerivedDirectImagePresentation Y g A) where
  sourceHodge : ∀ n, HypercohomologyMixedHodge A n
  pushforwardHodge : ∀ n, HypercohomologyMixedHodge D.mixed n
  map : ∀ n, RationalizedCoefficientMixedHodgeMorphism
    (sourceHodge n) (pushforwardHodge n)
  bijective : ∀ n, Function.Bijective (map n).linear

theorem exists_carrierHypercohomologyIso
    {Y : TopCat} {g : X ⟶ Y}
    {A : NativeGeneralSheafMixedHodgeComplex R X}
    (D : DerivedDirectImagePresentation Y g A) :
    Nonempty (DerivedDirectImageHypercohomologyIso D) := by
  sorry


/-- The rationalized field-valued mixed Hodge object on actual
hypercohomology. Its class maps canonically to the Hodge Grothendieck group. -/
def hypercohomologyFieldObject
    (A : NativeGeneralSheafMixedHodgeComplex R X)
    (M : ∀ n : ℤ, HypercohomologyMixedHodge A n) (n : ℤ) :
    FieldMixedHodgeCat (CanonicalRationalization.Carrier R) := by
  letI := A.cohomology_finite n
  exact {
    carrier := ModuleCat.of (CanonicalRationalization.Carrier R)
      (CanonicalRationalization.Carrier R ⊗[R] (sheafHypercohomology A n))
    hodge := (M n).fieldHodge }

/-- A finite-degree Hodge–Grothendieck Euler class. The sum is taken in
the actual pure-Hodge Grothendieck group of the rationalization field,
not merely in the Hodge-number polynomial group. -/
def hodgeGrothendieckEuler
    (A : NativeGeneralSheafMixedHodgeComplex R X)
    (M : ∀ n : ℤ, HypercohomologyMixedHodge A n)
    (degrees : Finset ℤ) :
    CoefficientPureGrothendieckGroup (CanonicalRationalization.Carrier R) :=
  ∑ n ∈ degrees,
    (if Even n then (1 : ℤ) else -1) •
      FieldMixedHodgeCat.pureGrothendieckClass
        (hypercohomologyFieldObject A M n)

/-- The degree set contains every nonzero hypercohomology group of A. -/
def SupportsCohomology (A : NativeGeneralSheafMixedHodgeComplex R X)
    (degrees : Finset ℤ) : Prop :=
  ∀ n : ℤ, n ∉ degrees → IsZero (sheafHypercohomology A n)

/-- Theorem 3.22(3), formula (III–13), at the canonical rationalized
pure-Hodge K₀ level, in its finite-cohomological-amplitude scope.
General original-R K₀ refinements are not claimed by this interface. -/
theorem theorem_3_22_3_K0 (D : ConeMixedHodgePresentation f)
    (E : ConeHypercohomologyLongExact f D) (degrees : Finset ℤ)
    (hH : SupportsCohomology H degrees)
    (hJ : SupportsCohomology J degrees)
    (hC : SupportsCohomology D.mixed degrees) :
    hodgeGrothendieckEuler D.mixed E.coneHodge degrees =
      hodgeGrothendieckEuler J E.targetHodge degrees -
        hodgeGrothendieckEuler H E.sourceHodge degrees := by
  sorry


/-!
## Remark 3.23 — explicit representatives
For a mere morphism in the derived category, the mapping cone comparison
diagrams generally commute only up to homotopy, so an arbitrary choice
of homotopy affects the cone representative. Our constructions therefore
take the genuine raw morphisms, including their componentwise comparison
zigzags, from Definition 3.16; they DO NOT claim a canonically determined
cone on arbitrary unrepresented derived morphisms.
-/

/-- Input to Example 3.24: an embedded compact Kähler pair X ⊃ Y after
its geometric Hodge–De Rham complexes and their restriction map have been
constructed. A geometric Kähler-to-MHC factory is **not** assumed proved:
the two Hodge–De Rham MHCs and the derived image presentation are explicit
data on the input side of this conditional example. -/
structure HodgeDeRhamPairInput (Y : TopCat) (i : Y ⟶ X) where
  hodgeX : NativeGeneralSheafMixedHodgeComplex R X
  hodgeY : NativeGeneralSheafMixedHodgeComplex R Y
  directY : DerivedDirectImagePresentation X i hodgeY
  restriction : NativeGeneralSheafMixedHodgeComplex.Hom hodgeX directY.mixed

/-- Example 3.24: the actual original-R relative Hodge complex has
underlying sheaf cone shifted by [-1], not the unshifted cone. -/
def example_3_24_relativeComplex {Y : TopCat} {i : Y ⟶ X}
    (D : HodgeDeRhamPairInput (R:=R) Y i) :
    CochainComplex (ModuleSheaf R X) ℤ :=
  (originalCone D.restriction)⟦(-1 : ℤ)⟧

/-- The relative mixed Hodge structure on H^n of the shifted cone
corresponds to H^(n-1) of the unshifted cone. -/
def example_3_24_relativeMHS {Y : TopCat} {i : Y ⟶ X}
    (D : HodgeDeRhamPairInput (R:=R) Y i)
    (P : ConeMixedHodgePresentation D.restriction)
    (E : ConeHypercohomologyLongExact D.restriction P)
    (n : ℤ) :
    HypercohomologyMixedHodge P.mixed (n-1) :=
  E.coneHodge (n-1)

/-- The geometric pair gives the MHS long exact sequence
H^n(X,Y) → H^n(X) → H^n(Y) → H^(n+1)(X,Y).
Proof of construction is deferred, but the degrees and the actual
restriction morphism are already fixed by the input data. -/
theorem example_3_24_relativeLongExact {Y : TopCat} {i : Y ⟶ X}
    (D : HodgeDeRhamPairInput (R:=R) Y i) :
    ∃ P : ConeMixedHodgePresentation D.restriction,
      Nonempty (ConeHypercohomologyLongExact D.restriction P) := by
  obtain ⟨P⟩ := theorem_3_22_1_sheaf D.restriction
  exact ⟨P, theorem_3_22_2_sheafLongExact D.restriction P⟩

/-- Example 3.24, rationalized K₀ Hodge–Grothendieck characteristic:
chi(X,Y) = chi(X)-chi(Y), with the [-1] sign accounted for.
The direct-image characteristic is the one in the actual target MHC. -/
theorem example_3_24_relativeEuler {Y : TopCat} {i : Y ⟶ X}
    (D : HodgeDeRhamPairInput (R:=R) Y i)
    (P : ConeMixedHodgePresentation D.restriction)
    (E : ConeHypercohomologyLongExact D.restriction P)
    (degrees : Finset ℤ)
    (hX : SupportsCohomology D.hodgeX degrees)
    (hY : SupportsCohomology D.directY.mixed degrees)
    (hCone : SupportsCohomology P.mixed degrees) :
    - hodgeGrothendieckEuler P.mixed E.coneHodge degrees =
      hodgeGrothendieckEuler D.hodgeX E.sourceHodge degrees -
        hodgeGrothendieckEuler D.directY.mixed E.targetHodge degrees := by
  have h := theorem_3_22_3_K0 D.restriction P E degrees hX hY hCone
  rw [h]
  abel

/-- Input to Example 3.26: a holomorphic map f : X → Y of compact Kähler
manifolds represented by genuine Hodge–De Rham MHCs and a raw morphism
Hdg(Y) → Rf_* Hdg(X). The construction of Hdg(X), Hdg(Y) from geometry
is a separate task in Chapters 1–2, not silently postulated. -/
structure HodgeDeRhamMapInput (Y : TopCat) (g : X ⟶ Y) where
  hodgeX : NativeGeneralSheafMixedHodgeComplex R X
  hodgeY : NativeGeneralSheafMixedHodgeComplex R Y
  directX : DerivedDirectImagePresentation Y g hodgeX
  pullback : NativeGeneralSheafMixedHodgeComplex.Hom hodgeY directX.mixed

/-- Example 3.26, actual cone of the geometric Hodge pullback morphism
on the target space Y. -/
def example_3_26_cone {Y : TopCat} {g : X ⟶ Y}
    (D : HodgeDeRhamMapInput (R:=R) Y g) :
    CochainComplex (ModuleSheaf R Y) ℤ :=
  originalCone D.pullback

/-- Example 3.26, the resulting MHS long exact sequence
H^n(Y) → H^n(X) → H^n(Y,Cone(f*)) → H^(n+1)(Y).
The isomorphism H^n(X) ≅ H^n(Y,Rf_*Hdg(X)) is exactly Lemma 3.25. -/
theorem example_3_26_coneLongExact {Y : TopCat} {g : X ⟶ Y}
    (D : HodgeDeRhamMapInput (R:=R) Y g) :
    ∃ P : ConeMixedHodgePresentation D.pullback,
      Nonempty (ConeHypercohomologyLongExact D.pullback P) := by
  obtain ⟨P⟩ := theorem_3_22_1_sheaf D.pullback
  exact ⟨P, theorem_3_22_2_sheafLongExact D.pullback P⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04.Sheaves
