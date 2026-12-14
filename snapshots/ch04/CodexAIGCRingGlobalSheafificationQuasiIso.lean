import CodexAIGCRingContinuousSheafSections
import CodexAIGCRingLocallyZeroContinuousCochains
import CodexAIGCNativeGlobalSectionsScalarComparison

/-! The actual global sheafification unit for arbitrary-CommRing continuous
cochains. Its kernel, degreewise epimorphism and acyclicity are proved from
actual cochain carriers and actual open representatives, then transported
through the canonical native-global-sections evaluation isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open ContinuousSingular
open NativeModuleSheaves
open RingSheafificationCochains

section Quotient
variable {R : Type} [CommRing R]
    {S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ)}
lemma quasiIso_of_acyclic_first (hS : S.ShortExact) (hA : S.X₁.Acyclic) :
    QuasiIso S.g := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz : IsZero (S.X₁.homology n) := (exactAt_iff_isZero_homology _ _).mp (hA n)
  letI : Mono (homologyMap S.g n) := (hS.homology_exact₂ n).mono_g (hz.eq_of_src _ _)
  have hz' : IsZero (S.X₁.homology (n + 1)) := (exactAt_iff_isZero_homology _ _).mp (hA (n + 1))
  letI : Epi (homologyMap S.g n) :=
    (hS.homology_exact₃ n (n + 1) (by simp)).epi_f (hz'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
end Quotient
section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

def continuousSingularSheafGlobalSectionsComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  sheafifiedSectionsComplex (continuousCochainPresheafComplex R M ) ⊤

def continuousSingularTopSheafificationUnit :
    coefficientContinuousCochainComplex R (M := (⊤ : Opens M)) ⟶
      continuousSingularSheafGlobalSectionsComplex R (M := M) :=
  unitSectionsMap (continuousCochainPresheafComplex R M ) ⊤

def continuousSingularGlobalSheafificationUnit :
    coefficientContinuousCochainComplex R (M := M) ⟶
      continuousSingularSheafGlobalSectionsComplex R (M := M) :=
  (continuousSingularTopOpenCochainIso R (M := M) ).hom ≫
    continuousSingularTopSheafificationUnit R (M := M)

lemma continuousSingularTopSheafificationUnit_f (n : ℕ) :
    (continuousSingularTopSheafificationUnit R (M := M) ).f n =
      (toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((continuousCochainPresheafComplex R M ).X n)).app (op ⊤) := rfl

lemma continuousSingularTopRestriction_dictionary (U : Opens M) (n : ℕ)
    (φ : Module.Dual R ((continuousSingularChainComplex R (M := M) ).X n)) :
    (((continuousCochainPresheafComplex R M ).X n).map
      (homOfLE (show U ≤ ⊤ from le_top)).op)
      (((continuousSingularTopOpenCochainIso R (M := M) ).hom.f n).hom φ) =
      ((openContinuousCochainPullback R (Subtype.val : U → M)
        continuous_subtype_val).f n).hom φ := by
  exact congrArg (fun f => (f.f n).hom φ)
    (continuousSingularTopOpenCochainIso_restriction R (M := M) U)

lemma continuousSingularGlobalSheafificationUnit_kernel (n : ℕ)
    (φ : Module.Dual R ((continuousSingularChainComplex R (M := M) ).X n)) :
    ((continuousSingularGlobalSheafificationUnit R (M := M) ).f n).hom φ = 0 ↔
      IsLocallyZeroContinuousCochain R n φ := by
  change ((unitSectionsMap (continuousCochainPresheafComplex R M ) ⊤).f n)
    (((continuousSingularTopOpenCochainIso R (M := M) ).hom.f n).hom φ) = 0 ↔ _
  rw [unitSectionsMap_zero_iff_local_restrictions,
    locallyZeroContinuousCochain_iff_open_restrictions R]
  constructor
  · intro h x
    obtain ⟨U,hUt,hxU,he⟩ := h x (show x ∈ (⊤ : Opens M) from trivial)
    refine ⟨U,hxU,?_⟩
    exact (continuousSingularTopRestriction_dictionary R U n φ).symm.trans he
  · intro h x _
    obtain ⟨U,hxU,he⟩ := h x
    refine ⟨U,le_top,hxU,?_⟩
    exact (continuousSingularTopRestriction_dictionary R U n φ).trans he

variable [MetrizableSpace M]

instance continuousSingularTopSheafificationUnit_term_epi (n : ℕ) :
    Epi ((continuousSingularTopSheafificationUnit R (M := M) ).f n) := by
  rw [ModuleCat.epi_iff_surjective]
  letI := TopologicalSpace.metrizableSpaceMetric M
  letI := TopologicalSpace.metrizableSpaceMetric (⊤ : Opens M)
  exact continuousSingularSheafificationUnit_sections_surjective R (⊤ : Opens M) n

instance continuousSingularGlobalSheafificationUnit_term_epi (n : ℕ) :
    Epi ((continuousSingularGlobalSheafificationUnit R (M := M) ).f n) := by
  change Epi (((continuousSingularTopOpenCochainIso R (M := M) ).hom.f n) ≫
    (continuousSingularTopSheafificationUnit R (M := M) ).f n)
  infer_instance

instance continuousSingularGlobalSheafificationUnit_epi :
    Epi (continuousSingularGlobalSheafificationUnit R (M := M) ) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  infer_instance

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

instance locallyZeroContinuousCochainInclusion_mono :
    Mono (locallyZeroContinuousCochainInclusion R (M := M)) := by
  change Mono (NativeModuleCochainSubcomplex.inclusion _ _ _)
  infer_instance

lemma locallyZeroContinuousCochainInclusion_globalUnit :
    locallyZeroContinuousCochainInclusion R (M := M) ≫
      continuousSingularGlobalSheafificationUnit R (M := M) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  ext x
  exact (continuousSingularGlobalSheafificationUnit_kernel R n x.val).mpr x.2

def continuousSingularGlobalSheafificationShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk (locallyZeroContinuousCochainInclusion R (M := M) )
    (continuousSingularGlobalSheafificationUnit R (M := M) )
    (locallyZeroContinuousCochainInclusion_globalUnit R )

lemma continuousSingularGlobalSheafificationShortComplex_exact :
    (continuousSingularGlobalSheafificationShortComplex R (M := M) ).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨⟨x,(continuousSingularGlobalSheafificationUnit_kernel R n x).mp hx⟩,rfl⟩

variable [MetrizableSpace M]

lemma continuousSingularGlobalSheafificationShortComplex_shortExact :
    (continuousSingularGlobalSheafificationShortComplex R (M := M) ).ShortExact := by
  apply ShortComplex.ShortExact.mk' (continuousSingularGlobalSheafificationShortComplex_exact R )
  · change Mono (locallyZeroContinuousCochainInclusion R (M := M) )
    infer_instance
  · change Epi (continuousSingularGlobalSheafificationUnit R (M := M) )
    infer_instance

instance continuousSingularGlobalSheafificationUnit_quasiIso :
    QuasiIso (continuousSingularGlobalSheafificationUnit R (M := M) ) :=
  quasiIso_of_acyclic_first
    (continuousSingularGlobalSheafificationShortComplex_shortExact R )
    (locallyZeroContinuousCochainComplex_acyclic R )

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

local instance : (nativeGlobalSections R (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} R)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

local instance : (NativeSheafCoefficients.wholeSections (TopCat.of M)
    R).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) R)

def nativeContinuousSingularSheafGlobalSectionsComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  ((nativeGlobalSections R (TopCat.of M)).mapHomologicalComplex (.up ℕ)).obj
    (continuousCochainSheafComplex R M)

def nativeContinuousSingularSheafGlobalSectionsIso :
    nativeContinuousSingularSheafGlobalSectionsComplex R (M := M) ≅
      continuousSingularSheafGlobalSectionsComplex R (M := M) :=
  (NatIso.mapHomologicalComplex
    (NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) R) (.up ℕ)).app
      (continuousCochainSheafComplex R M)

def nativeContinuousSingularGlobalSheafificationUnit :
    coefficientContinuousCochainComplex R (M := M) ⟶
      nativeContinuousSingularSheafGlobalSectionsComplex R (M := M) :=
  continuousSingularGlobalSheafificationUnit R (M := M) ≫
    (nativeContinuousSingularSheafGlobalSectionsIso R (M := M) ).inv

lemma nativeContinuousSingularGlobalSheafificationUnit_whole :
    nativeContinuousSingularGlobalSheafificationUnit R (M := M) ≫
      (nativeContinuousSingularSheafGlobalSectionsIso R (M := M) ).hom =
    continuousSingularGlobalSheafificationUnit R (M := M) := by
  simp [nativeContinuousSingularGlobalSheafificationUnit]

variable [MetrizableSpace M]

instance nativeContinuousSingularGlobalSheafificationUnit_quasiIso :
    QuasiIso (nativeContinuousSingularGlobalSheafificationUnit R (M := M) ) := by
  unfold nativeContinuousSingularGlobalSheafificationUnit
  infer_instance

end

section SiteMapNormalization
variable {R : Type} [CommRing R] {M : Type} [TopologicalSpace M]

def sectionsComplexMap
    {C D : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ}
    (f : C ⟶ D) (U : Opens M) : sectionsComplex C U ⟶ sectionsComplex D U :=
  (((evaluation (Opens M)ᵒᵖ (ModuleCat.{0} R)).obj (op U)).mapHomologicalComplex (.up ℕ)).map f

def sheafifiedSectionsComplexMap
    {C D : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ}
    (f : C ⟶ D) (U : Opens M) : sheafifiedSectionsComplex C U ⟶ sheafifiedSectionsComplex D U :=
  sectionsComplexMap
    (((sheafification (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} R)).mapHomologicalComplex (.up ℕ)).map f) U

theorem unitSectionsMap_naturality
    {C D : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ}
    (f : C ⟶ D) (U : Opens M) :
    sectionsComplexMap f U ≫ unitSectionsMap D U =
      unitSectionsMap C U ≫ sheafifiedSectionsComplexMap f U := by
  apply HomologicalComplex.hom_ext
  intro n
  change (f.f n).app (op U) ≫
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (D.X n)).app (op U) =
    (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)).app (op U) ≫
      (sheafifyMap (Opens.grothendieckTopology (TopCat.of M)) (f.f n)).app (op U)
  exact congrArg (fun t => t.app (op U))
    (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of M)) (f.f n))

def sectionsRestrictionMap
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    {U V : Opens M} (h : U ≤ V) : sectionsComplex C V ⟶ sectionsComplex C U where
  f n := (C.X n).map (homOfLE h).op
  comm' i j _ := (C.d i j).naturality (homOfLE h).op

def sheafifiedSectionsRestrictionMap
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    {U V : Opens M} (h : U ≤ V) : sheafifiedSectionsComplex C V ⟶ sheafifiedSectionsComplex C U :=
  sectionsRestrictionMap
    (((sheafification (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} R)).mapHomologicalComplex (.up ℕ)).obj C) h

theorem unitSectionsMap_restriction
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ)
    {U V : Opens M} (h : U ≤ V) :
    sectionsRestrictionMap C h ≫ unitSectionsMap C U =
      unitSectionsMap C V ≫ sheafifiedSectionsRestrictionMap C h := by
  apply HomologicalComplex.hom_ext
  intro n
  change (C.X n).map (homOfLE h).op ≫
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)).app (op U) =
    (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)).app (op V) ≫
      (sheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)).map (homOfLE h).op
  exact (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)).naturality (homOfLE h).op

theorem continuousSectionsRestriction_eq_pullback {U V : Opens M} (h : U ≤ V) :
    sectionsRestrictionMap (continuousCochainPresheafComplex R M) h =
      openContinuousCochainPullback R (Opens.inclusion h) (continuous_inclusion h) := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end SiteMapNormalization

section QuotientNormalization
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] [MetrizableSpace M]

def locallyZeroCochainQuotient : CochainComplex (ModuleCat.{0} R) ℕ :=
  cokernel (locallyZeroContinuousCochainInclusion R (M := M))

def locallyZeroCochainQuotientIso :
    locallyZeroCochainQuotient R (M := M) ≅ continuousSingularSheafGlobalSectionsComplex R (M := M) :=
  (cokernelIsCokernel (locallyZeroContinuousCochainInclusion R (M := M))).coconePointUniqueUpToIso
    (continuousSingularGlobalSheafificationShortComplex_shortExact R (M := M)).gIsCokernel

theorem locallyZeroCochainQuotient_projection :
    cokernel.π (locallyZeroContinuousCochainInclusion R (M := M)) ≫
        (locallyZeroCochainQuotientIso R (M := M)).hom =
      continuousSingularGlobalSheafificationUnit R (M := M) := by
  exact (cokernelIsCokernel (locallyZeroContinuousCochainInclusion R (M := M))).comp_coconePointUniqueUpToIso_hom
    (continuousSingularGlobalSheafificationShortComplex_shortExact R (M := M)).gIsCokernel
      WalkingParallelPair.one

theorem locallyZeroCochainQuotient_projection_f (n : ℕ) :
    (cokernel.π (locallyZeroContinuousCochainInclusion R (M := M))).f n ≫
        (locallyZeroCochainQuotientIso R (M := M)).hom.f n =
      (continuousSingularGlobalSheafificationUnit R (M := M)).f n :=
  congrArg (fun u => u.f n) (locallyZeroCochainQuotient_projection R (M := M))

def locallyZeroCochainQuotientNativeIso :
    locallyZeroCochainQuotient R (M := M) ≅ nativeContinuousSingularSheafGlobalSectionsComplex R (M := M) :=
  locallyZeroCochainQuotientIso R (M := M) ≪≫
    (nativeContinuousSingularSheafGlobalSectionsIso R (M := M)).symm

theorem locallyZeroCochainQuotient_native_projection :
    cokernel.π (locallyZeroContinuousCochainInclusion R (M := M)) ≫
        (locallyZeroCochainQuotientNativeIso R (M := M)).hom =
      nativeContinuousSingularGlobalSheafificationUnit R (M := M) := by
  dsimp only [locallyZeroCochainQuotientNativeIso, Iso.trans_hom, Iso.symm_hom,
    nativeContinuousSingularGlobalSheafificationUnit]
  rw [← Category.assoc, locallyZeroCochainQuotient_projection]

end QuotientNormalization

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularGlobalSheafificationUnit_kernel
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularGlobalSheafificationShortComplex_shortExact
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularGlobalSheafificationUnit_quasiIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.nativeContinuousSingularGlobalSheafificationUnit_whole
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.nativeContinuousSingularGlobalSheafificationUnit_quasiIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroCochainQuotient_projection
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroCochainQuotient_projection_f
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroCochainQuotient_native_projection
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.unitSectionsMap_naturality
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.unitSectionsMap_restriction
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSectionsRestriction_eq_pullback
