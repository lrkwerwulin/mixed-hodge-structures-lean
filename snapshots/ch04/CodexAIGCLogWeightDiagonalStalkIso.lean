import CodexAIGCLogWeightDiagonalStalkRepresentatives
import CodexAIGCSheafificationStalkComplexUnit
import CodexAIGCLogWeightGradeProjection
import CodexAIGCSheafStalkHomologyReflection
import CodexAIGCDiagonalHomologyLinearAlgebra
import CodexAIGCLogarithmicWeightBelow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.LogWeightDiagonalStalkIso

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogWeightPresheafComplex LogWeightDiagonalStalkRepresentatives

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)
  (h₀ : ClosedUnderDerivative D (m : ℤ))
  (h₁ : ClosedUnderDerivative D ((m+1 : ℕ) : ℤ))
  (hW : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
    LogWeightMembership D V p (m : ℤ) a →
      LogWeightMembership D V p ((m+1 : ℕ) : ℤ) a)

private theorem lower_image (n : ℤ) :
    imageSubobject ((LogWeightPresheafInclusion.inclusion D (m : ℤ) h₀).f n) =
      imageSubobject ((logWeightSubcomplex D (((m+1 : ℕ) : ℤ)-1)).arrow.f n) := by
  have hm : ((m+1 : ℕ) : ℤ)-1 = (m : ℤ) := by omega
  rw [hm]
  exact LogWeightPresheafInclusion.image_eq D (m : ℤ) h₀ n

/-- The actual preserved-cokernel comparison, constrained by its projection. -/
def gradeIso :
    (LogWeightGradeProjection.Z X).obj (rawGrade D m h₀ h₁ hW) ≅
      (logWeight D).graded ((m+1 : ℕ) : ℤ) :=
  LogWeightGradeProjection.gradeIso D ((m+1 : ℕ) : ℤ) (rawInclusion D m h₀ h₁ hW)
    (LogWeightPresheafInclusion.inclusion D (m : ℤ) h₀)
    (LogWeightPresheafInclusion.inclusion D ((m+1 : ℕ) : ℤ) h₁)
    (lower_image D m h₀)
    (LogWeightPresheafInclusion.image_eq D ((m+1 : ℕ) : ℤ) h₁)
    (LogWeightPresheafInclusion.inclusion_comp D h₀ h₁ hW)

theorem projection :
    (LogWeightGradeProjection.Z X).map (cokernel.π (rawInclusion D m h₀ h₁ hW)) ≫
      (gradeIso D m h₀ h₁ hW).hom =
      (LogWeightGradeProjection.sectionsStepIso D ((m+1 : ℕ) : ℤ) h₁).hom ≫
        (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ) :=
  LogWeightGradeProjection.gradeIso_projection D ((m+1 : ℕ) : ℤ)
    (rawInclusion D m h₀ h₁ hW)
    (LogWeightPresheafInclusion.inclusion D (m : ℤ) h₀)
    (LogWeightPresheafInclusion.inclusion D ((m+1 : ℕ) : ℤ) h₁)
    (lower_image D m h₀)
    (LogWeightPresheafInclusion.image_eq D ((m+1 : ℕ) : ℤ) h₁)
    (LogWeightPresheafInclusion.inclusion_comp D h₀ h₁ hW)

abbrev point (x : X.space) := SheafFilteredQuasiIsoDetection.stalk ℂ X.space x

private theorem point_additive (x : X.space) : (point (X := X) x).Additive := by
  dsimp only [point]
  infer_instance

attribute [local instance] point_additive

def stepIso (a : ℤ) (ha : ClosedUnderDerivative D a) (x : X.space) :
    PresheafCokernelStalkRepresentatives.stalkComplex (intComplex D a ha) x ≅
      ((point (X := X) x).mapHomologicalComplex (.up ℤ)).obj
        (logWeightSubcomplex D a : CochainComplex (ModuleSheaf ℂ X.space) ℤ) :=
  SheafificationStalkComplexUnit.iso (intComplex D a ha) x ≪≫
    ((point (X := X) x).mapHomologicalComplex (.up ℤ)).mapIso
      (LogWeightGradeProjection.sectionsStepIso D a ha)

/-- Compare raw quotient stalks with the original actual graded complex by
the actual sheafification unit followed by the normalized grade comparison. -/
def iso (x : X.space) :
    PresheafCokernelStalkRepresentatives.stalkComplex (rawGrade D m h₀ h₁ hW) x ≅
      ((point (X := X) x).mapHomologicalComplex (.up ℤ)).obj
        ((logWeight D).graded ((m+1 : ℕ) : ℤ)) :=
  SheafificationStalkComplexUnit.iso (rawGrade D m h₀ h₁ hW) x ≪≫
    ((point (X := X) x).mapHomologicalComplex (.up ℤ)).mapIso (gradeIso D m h₀ h₁ hW)

theorem stalk_projection (x : X.space) :
    ((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).mapHomologicalComplex (.up ℤ)).map
      (cokernel.π (rawInclusion D m h₀ h₁ hW)) ≫ (iso D m h₀ h₁ hW x).hom =
      (stepIso D ((m+1 : ℕ) : ℤ) h₁ x).hom ≫
        ((point (X := X) x).mapHomologicalComplex (.up ℤ)).map
          ((logWeight D).gradedProjection ((m+1 : ℕ) : ℤ)) := by
  let H := (TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).mapHomologicalComplex (.up ℤ)
  let P := (point (X := X) x).mapHomologicalComplex (.up ℤ)
  let r := cokernel.π (rawInclusion D m h₀ h₁ hW)
  have hu := SheafificationStalkComplexUnit.iso_hom_naturality r x
  change H.map r ≫
      ((SheafificationStalkComplexUnit.iso (rawGrade D m h₀ h₁ hW) x).hom ≫
        P.map (gradeIso D m h₀ h₁ hW).hom) = _
  rw [← Category.assoc, hu, Category.assoc]
  change (SheafificationStalkComplexUnit.iso (intComplex D _ h₁) x).hom ≫
      P.map ((LogWeightGradeProjection.Z X).map r) ≫
        P.map (gradeIso D m h₀ h₁ hW).hom = _
  rw [← P.map_comp, projection, P.map_comp, ← Category.assoc]
  rfl

theorem iso_hom_germ (x : X.space) (n : ℤ) (U : Opens X.space) (hx : x ∈ U)
    (a : ((rawGrade D m h₀ h₁ hW).X n).obj (op U)) :
    ((iso D m h₀ h₁ hW x).hom.f n)
      (TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X n) U x hx a) =
      TopCat.Presheaf.germ ((((logWeight D).graded ((m+1 : ℕ) : ℤ)).X n).obj) U x hx
        ((((gradeIso D m h₀ h₁ hW).hom.f n).hom.app (op U))
          ((toSheafify (Opens.grothendieckTopology X.space)
            ((rawGrade D m h₀ h₁ hW).X n)).app (op U) a)) := by
  change (((point (X := X) x).mapHomologicalComplex (.up ℤ)).map
      (gradeIso D m h₀ h₁ hW).hom).f n
    (((SheafificationStalkComplexUnit.iso (rawGrade D m h₀ h₁ hW) x).hom.f n)
      (TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X n) U x hx a)) = _
  rw [SheafificationStalkComplexUnit.iso_hom_germ]
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((gradeIso D m h₀ h₁ hW).hom.f n).hom _

abbrev rawSC (x : X.space) :=
  (PresheafCokernelStalkRepresentatives.stalkComplex (rawGrade D m h₀ h₁ hW) x).sc'
    (((m+1 : ℕ) : ℤ)-1) ((m+1 : ℕ) : ℤ) (((m+1 : ℕ) : ℤ)+1)

/-- There are no incoming boundaries in the actual diagonal grade,
including before sheafification after taking stalks. -/
theorem incoming_zero (x : X.space) : (rawSC D m h₀ h₁ hW x).f = 0 := by
  have ht : IsZero (((logWeight D).graded ((m+1 : ℕ) : ℤ)).X
      (((m+1 : ℕ) : ℤ)-1)) := LogarithmicWeightBelow.term_zero D _ _ (by omega)
  have ha := (point (X := X) x).map_isZero ht
  let e := (HomologicalComplex.eval (ModuleCat ℂ) (.up ℤ)
    (((m+1 : ℕ) : ℤ)-1)).mapIso (iso D m h₀ h₁ hW x)
  have hz : IsZero (rawSC D m h₀ h₁ hW x).X₁ := IsZero.of_iso ha e
  exact hz.eq_of_src _ _

theorem cycleLinear_bijective (x : X.space) :
    Function.Bijective (DiagonalHomologyLinearAlgebra.cycleLinear (rawSC D m h₀ h₁ hW x)) :=
  DiagonalHomologyLinearAlgebra.cycleLinear_bijective _ (incoming_zero D m h₀ h₁ hW x)

end CodexAIGC.LogWeightDiagonalStalkIso

#print axioms CodexAIGC.LogWeightDiagonalStalkIso.projection
#print axioms CodexAIGC.LogWeightDiagonalStalkIso.iso
#print axioms CodexAIGC.LogWeightDiagonalStalkIso.iso_hom_germ
#print axioms CodexAIGC.LogWeightDiagonalStalkIso.stalk_projection
#print axioms CodexAIGC.LogWeightDiagonalStalkIso.incoming_zero
#print axioms CodexAIGC.LogWeightDiagonalStalkIso.cycleLinear_bijective
