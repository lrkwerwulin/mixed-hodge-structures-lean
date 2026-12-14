import CodexAIGCRingCochainCoefficientGlobalUnit
import CodexAIGCRingCochainAugmentedCoefficient
import CodexAIGCRingAcyclicScalarMateSections
import CodexAIGCRingIntegerGlobalUnitPullback

/-! The same chosen coefficient map and global unit on integer complexes.
The homology mate is normalized by the actual simplex-evaluation map and
the genuine exact restriction-of-scalars homology dictionary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

namespace CodexAIGC.RingCochainCoefficient
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.ContinuousSingular MixedHodge.RingContinuousSingular
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
variable (T : TopCat.{0})

private abbrev e := ComplexShape.embeddingUpNat
private abbrev U := ModuleCat.restrictScalars.{0,0,0} σ
private abbrev UI := (U σ).mapHomologicalComplex (.up ℤ)
private abbrev L (A : Type) [CommRing A] := continuousCochainSheafComplex A T

local instance (A : Type) [CommRing A] : (nativeGlobalSections A T).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology T) (ModuleCat.{0} A)).Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

private abbrev G (A : Type) [CommRing A] := (nativeGlobalSections A T).mapHomologicalComplex (.up ℤ)

local instance : (U σ).PreservesHomology :=
  ((Functor.exact_tfae (U σ)).out 3 2).mp
    (show PreservesFiniteLimits (U σ) ∧ PreservesFiniteColimits (U σ)
      from ⟨inferInstance, inferInstance⟩)

def integerRawCoefficient : integerContinuousCochains R (M := T) ⟶
    (UI σ).obj (integerContinuousCochains S (M := T)) :=
  CodexAIGC.RingExtendToFunctorMap.map (U σ)
    (coefficientContinuousCochainComplex S (M := T)) e ((singular σ).app (op T))

def integerSectionsCoefficient : (G T R).obj (cochainPlus T R).obj ⟶
    (UI σ).obj ((G T S).obj (cochainPlus T S).obj) :=
  CodexAIGC.RingScalarMateSections.sourceLinearSectionsMap T σ (coefficientPlus σ T)

/-- The full integer cochain square uses the original restriction/sections iso. -/
theorem integerGlobalUnit_coefficient :
    integerRawCoefficient σ T ≫ (UI σ).map (integerNativeGlobalUnit S T) =
      integerNativeGlobalUnit R T ≫ integerSectionsCoefficient σ T := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    have hn := congrArg (fun z => z.f n) (nativeGlobalUnit_coefficient σ T)
    change ((singular σ).app (op T)).f n ≫
        (U σ).map ((nativeContinuousSingularGlobalSheafificationUnit S (M := T)).f n) =
      (nativeContinuousSingularGlobalSheafificationUnit R (M := T)).f n ≫
        ((nativeGlobalSections R T).map (sheafDegree σ T n) ≫
          (restrictGlobalSectionsIso T σ).hom.app ((L T S).X n)) at hn
    have hr : (integerRawCoefficient σ T).f (e.f n) =
        ((coefficientContinuousCochainComplex R (M := T)).extendXIso e rfl).hom ≫
          ((singular σ).app (op T)).f n ≫
            (U σ).map ((coefficientContinuousCochainComplex S (M := T)).extendXIso e rfl).inv :=
      CodexAIGC.RingExtendToFunctorMap.map_f _ _ _ _ n
    have hR : (integerNativeGlobalUnit R T).f (e.f n) =
        ((coefficientContinuousCochainComplex R (M := T)).extendXIso e rfl).hom ≫
          (nativeContinuousSingularGlobalSheafificationUnit R (M := T)).f n ≫
            (nativeGlobalSections R T).map ((L T R).extendXIso e rfl).inv :=
      CodexAIGC.RingExtendToFunctorMap.map_f _ _ _ _ n
    have hS : (integerNativeGlobalUnit S T).f (e.f n) =
        ((coefficientContinuousCochainComplex S (M := T)).extendXIso e rfl).hom ≫
          (nativeContinuousSingularGlobalSheafificationUnit S (M := T)).f n ≫
            (nativeGlobalSections S T).map ((L T S).extendXIso e rfl).inv :=
      CodexAIGC.RingExtendToFunctorMap.map_f _ _ _ _ n
    change (integerRawCoefficient σ T).f (e.f n) ≫
        (U σ).map ((integerNativeGlobalUnit S T).f (e.f n)) =
      (integerNativeGlobalUnit R T).f (e.f n) ≫
        ((nativeGlobalSections R T).map ((coefficientPlus σ T).hom.f (n : ℤ)) ≫
          (restrictGlobalSectionsIso T σ).hom.app ((cochainPlus T S).obj.X (n : ℤ)))
    rw [hr, hR, hS, coefficientPlus_f]
    simp only [Functor.map_comp, Category.assoc]
    have hcU :
        (U σ).map ((coefficientContinuousCochainComplex S (M := T)).extendXIso
          e (i := n) (i' := e.f n) rfl).inv ≫
        (U σ).map ((coefficientContinuousCochainComplex S (M := T)).extendXIso
          e (i := n) (i' := e.f n) rfl).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have hcR : (nativeGlobalSections R T).map ((L T R).extendXIso
          e (i := n) (i' := e.f n) rfl).inv ≫
        (nativeGlobalSections R T).map ((L T R).extendXIso e (i := n) (i' := e.f n) rfl).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hcU, reassoc_of% hcR]
    let u := ((L T S).extendXIso e (i := n) (i' := e.f n) rfl).inv
    let a := ((coefficientContinuousCochainComplex R (M := T)).extendXIso
      e (i := n) (i' := e.f n) rfl).hom
    let v := (restrictGlobalSectionsIso T σ).hom
    have hnat :
        (nativeGlobalSections R T).map ((restrict T σ).map u) ≫ v.app ((cochainPlus T S).obj.X (e.f n)) =
          v.app ((L T S).X n) ≫ (U σ).map ((nativeGlobalSections S T).map u) :=
      v.naturality u
    refine (Eq.trans ?_ (congrArg (fun z => a ≫
      (nativeContinuousSingularGlobalSheafificationUnit R (M := T)).f n ≫
        (nativeGlobalSections R T).map (sheafDegree σ T n) ≫ z) hnat).symm)
    simpa only [Category.assoc] using congrArg
      (fun z => a ≫ z ≫ (U σ).map ((nativeGlobalSections S T).map u)) hn
  · exact ((coefficientContinuousCochainComplex R (M := T)).isZero_extend_X e i
      (by intro n hn; exact hi ⟨n, hn⟩)).eq_of_src _ _

/-- The actual raw coefficient cohomology mate, with its restriction dictionary. -/
def integerRawCoefficientMate (k : ℤ) :
    (ModuleCat.extendScalars σ).obj ((integerContinuousCochains R (M := T)).homology k) ⟶
      (integerContinuousCochains S (M := T)).homology k :=
  ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _).symm
    (homologyMap (integerRawCoefficient σ T) k ≫
      (mappedCohomologyIso (U σ) (integerContinuousCochains S (M := T)) k).hom)

theorem integerRawCoefficientMate_unit (k : ℤ) :
    (ModuleCat.extendScalars σ).map (homologyMap (integerNativeGlobalUnit R T) k) ≫
        CodexAIGC.RingScalarMateSections.sourceLinearSectionsMate T σ (coefficientPlus σ T) k =
      integerRawCoefficientMate σ T k ≫ homologyMap (integerNativeGlobalUnit S T) k := by
  have hc := congrArg (fun z => homologyMap z k) (integerGlobalUnit_coefficient σ T)
  simp only [homologyMap_comp] at hc
  have hn := mappedCohomologyIso_naturality (U σ) (integerNativeGlobalUnit S T) k
  have hs : homologyMap (integerNativeGlobalUnit R T) k ≫
      (homologyMap (integerSectionsCoefficient σ T) k ≫
        (mappedCohomologyIso (U σ) ((G T S).obj (cochainPlus T S).obj) k).hom) =
    (homologyMap (integerRawCoefficient σ T) k ≫
      (mappedCohomologyIso (U σ) (integerContinuousCochains S (M := T)) k).hom) ≫
        (U σ).map (homologyMap (integerNativeGlobalUnit S T) k) := by
    rw [← Category.assoc, ← hc]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => homologyMap (integerRawCoefficient σ T) k ≫ z) hn).trans
        (Category.assoc _ _ _).symm)
  unfold integerRawCoefficientMate CodexAIGC.RingScalarMateSections.sourceLinearSectionsMate
  exact (ModuleCat.extendRestrictScalarsAdj σ).homEquiv_naturality_right_square
    (homologyMap (integerNativeGlobalUnit R T) k)
    (homologyMap (integerSectionsCoefficient σ T) k ≫
      (mappedCohomologyIso (U σ) ((G T S).obj (cochainPlus T S).obj) k).hom)
    (homologyMap (integerRawCoefficient σ T) k ≫
      (mappedCohomologyIso (U σ) (integerContinuousCochains S (M := T)) k).hom)
    (homologyMap (integerNativeGlobalUnit S T) k) hs

end CodexAIGC.RingCochainCoefficient

#print axioms CodexAIGC.RingCochainCoefficient.integerRawCoefficient
#print axioms CodexAIGC.RingCochainCoefficient.integerGlobalUnit_coefficient
#print axioms CodexAIGC.RingCochainCoefficient.integerRawCoefficientMate
#print axioms CodexAIGC.RingCochainCoefficient.integerRawCoefficientMate_unit
