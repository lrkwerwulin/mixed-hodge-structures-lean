import CodexAIGCPuncturedSheafPullback20261130
import CodexAIGCExtendToFunctorMap
import CodexAIGCScalarDirectImageComplex

/-!
# Pullback of the actual punctured complex and its logarithmic square

The section construction is lifted through sheafification and the
existing zero extension from natural to integer degrees.  The resulting
map has source and target equal to the actual `puncturedPlus` objects.
The logarithmic square is proved using section generators and the
coordinate normalization of the existing logarithmic pullback.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients
namespace PuncturedPullback

/-- The two existing presentations of termwise direct image are
identified by identity morphisms in every degree. -/
def mappedDirectImageIso {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (ModuleSheaf ℂ S) ℤ) :
    ((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).mapHomologicalComplex (.up ℤ)).obj K ≅
      directImageComplex ℂ f K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hj : i+1 = j := hij
    subst j
    simp [directImageComplex, CochainComplex.of.d] <;> rfl)

@[simp] theorem mappedDirectImageIso_hom_f {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (ModuleSheaf ℂ S) ℤ) (n : ℤ) :
    (mappedDirectImageIso f K).hom.f n = 𝟙 _ := rfl

/-- Actual pullback on the integer punctured de Rham complexes. -/
def integerMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    extendNat (puncturedDeRhamNat C.divisor.analytic) ⟶
      directImageComplex ℂ P.map (extendNat (puncturedDeRhamNat E.divisor.analytic)) :=
  CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map)
    (puncturedDeRhamNat E.divisor.analytic) ComplexShape.embeddingUpNat (natMap P) ≫
      (mappedDirectImageIso P.map (extendNat (puncturedDeRhamNat E.divisor.analytic))).hom

/-- The degree-p identification with the original punctured-form sheaf. -/
def termIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    (extendNat (puncturedDeRhamNat D)).X (p : ℤ) ≅ puncturedFormSheaf D p :=
  (puncturedDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl

theorem integerMap_f {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (n : ℤ) :
    (integerMap P).f n =
      (CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map)
        (puncturedDeRhamNat E.divisor.analytic) ComplexShape.embeddingUpNat (natMap P)).f n := by
  simp only [integerMap, HomologicalComplex.comp_f, mappedDirectImageIso_hom_f]
  exact Category.comp_id _

/-- The positive-degree component has precisely the previously proved
sheafification normalization. -/
theorem integerMap_normalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    (termIso C.divisor.analytic p).inv ≫ (integerMap P).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
        (termIso E.divisor.analytic p).hom = sheafMap P p := by
  rw [integerMap_f]
  exact CodexAIGC.ScalarDirectImageComplex.extension_normalized
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map)
    (puncturedDeRhamNat C.divisor.analytic) (puncturedDeRhamNat E.divisor.analytic)
    ComplexShape.embeddingUpNat (natMap P) p

theorem integerMap_component {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    (integerMap P).f (p : ℤ) ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
      (termIso E.divisor.analytic p).hom =
      (termIso C.divisor.analytic p).hom ≫ sheafMap P p := by
  apply (cancel_epi (termIso C.divisor.analytic p).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using integerMap_normalized P p

/-- Pullback of the actual bounded-below punctured objects. -/
def plusMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    puncturedPlus C.divisor.analytic ⟶
      directImagePlus ℂ P.map (puncturedPlus E.divisor.analytic) :=
  ⟨integerMap P⟩

def logInclusionPresheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    logFormPresheaf D p ⟶ puncturedFormPresheaf D p where
  app O := ModuleCat.ofHom (logarithmicFormSubmodule D O.unop p).subtype
  naturality := by
    intro O W f
    apply ModuleCat.hom_ext
    rfl

def logInclusionSheaf {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    logarithmicFormSheaf D p ⟶ puncturedFormSheaf D p :=
  (logInclusionNat D).f p

theorem logInclusion_unit_apply {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (O : Opens X.space) (p : ℕ)
    (a : LogarithmicForm D O p) :
    (((logInclusionSheaf D p).hom.app (op O)).hom)
      (((logSectionUnit D p).app (op O)).hom a) =
      (((sectionUnit D p).app (op O)).hom a.val) := by
  have h := (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).unit.naturality (logInclusionPresheaf D p)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op O)) a).symm

theorem logInclusion_component {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    (logInclusion D).f (p : ℤ) ≫ (termIso D p).hom =
      (logarithmicTermIso D p).hom ≫ logInclusionSheaf D p := by
  change (HomologicalComplex.extendMap (logInclusionNat D) ComplexShape.embeddingUpNat).f
      (ComplexShape.embeddingUpNat.f p) ≫
      ((puncturedDeRhamNat D).extendXIso ComplexShape.embeddingUpNat rfl).hom = _
  rw [HomologicalComplex.extendMap_f _ _ rfl]
  simp only [logarithmicTermIso, logInclusionSheaf, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
