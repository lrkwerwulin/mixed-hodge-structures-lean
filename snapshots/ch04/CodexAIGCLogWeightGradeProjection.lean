import CodexAIGCLogWeightPresheafInclusion

/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
Expose the actual projection square hidden by the older Nonempty grade-iso API.
The step isomorphisms are constrained by the actual ambient monomorphisms.
The grade isomorphism is the actual preserved-cokernel / cokernel-map composite.
No residue or Koszul comparison hypothesis occurs in this construction.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightGradeProjection
open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04
  LogWeightPresheafComplex

variable {X : AnalyticManifold}
abbrev Z (X : AnalyticManifold) := LogWeightQuotientTransport.sectionsToSheaf X

local instance : PreservesColimitsOfShape WalkingParallelPair
    (SheafifiedLocalExactness.sheafify ℂ X.space) :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- The original step-identification proof, retaining its ambient-map equation. -/
theorem exists_stepIso (D : SimpleNormalCrossingDivisor X) (m : ℤ)
    {K : CochainComplex (TopCat.Presheaf (ModuleCat ℂ) X.space) ℤ}
    (j : (Z X).obj K ⟶ logarithmicDeRham D) [Mono j]
    (h : ∀ n, imageSubobject (j.f n) =
      imageSubobject ((logWeightSubcomplex D m).arrow.f n)) :
    ∃ e : (Z X).obj K ≅
      (logWeightSubcomplex D m : CochainComplex (ModuleSheaf ℂ X.space) ℤ),
      e.hom ≫ (logWeightSubcomplex D m).arrow = j := by
  let S := logWeightSubcomplex D m
  let T := Subobject.mk j
  let a := Subobject.underlyingIso j
  have ha : a.hom ≫ j = T.arrow := Subobject.underlyingIso_hom_comp_eq_mk j
  have ht (n : ℤ) : imageSubobject (T.arrow.f n) = imageSubobject (S.arrow.f n) := by
    let E := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) n
    have hfac : E.map a.hom ≫ E.map j = E.map T.arrow :=
      (E.map_comp a.hom j).symm.trans (congrArg E.map ha)
    haveI : Mono (E.map j) := E.map_mono j
    haveI : Mono (E.map T.arrow) := E.map_mono T.arrow
    have hv : Subobject.mk (E.map T.arrow) = Subobject.mk (E.map j) :=
      Subobject.mk_eq_mk_of_comm _ _ (E.mapIso a) hfac
    change imageSubobject (E.map T.arrow) = _
    rw [imageSubobject_mono, hv, ← imageSubobject_mono]
    exact h n
  have he : T = S := le_antisymm
    (SubcomplexOfDegreeSubobjects.le_of_component_le T S (fun n => (ht n).le))
    (SubcomplexOfDegreeSubobjects.le_of_component_le S T (fun n => (ht n).ge))
  let b := Subobject.isoOfEq T S he
  have hb : b.hom ≫ S.arrow = T.arrow := Subobject.ofLE_arrow he.le
  refine ⟨a.symm ≪≫ b, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hb, ← ha, ← Category.assoc, a.inv_hom_id, Category.id_comp]

def stepIso (D : SimpleNormalCrossingDivisor X) (m : ℤ)
    {K : CochainComplex (TopCat.Presheaf (ModuleCat ℂ) X.space) ℤ}
    (j : (Z X).obj K ⟶ logarithmicDeRham D) [Mono j]
    (h : ∀ n, imageSubobject (j.f n) =
      imageSubobject ((logWeightSubcomplex D m).arrow.f n)) :=
  Classical.choose (exists_stepIso D m j h)

theorem stepIso_arrow (D : SimpleNormalCrossingDivisor X) (m : ℤ)
    {K : CochainComplex (TopCat.Presheaf (ModuleCat ℂ) X.space) ℤ}
    (j : (Z X).obj K ⟶ logarithmicDeRham D) [Mono j]
    (h : ∀ n, imageSubobject (j.f n) =
      imageSubobject ((logWeightSubcomplex D m).arrow.f n)) :
    (stepIso D m j h).hom ≫ (logWeightSubcomplex D m).arrow = j :=
  Classical.choose_spec (exists_stepIso D m j h)

variable (D : SimpleNormalCrossingDivisor X) (m : ℤ)
    {A B : CochainComplex (TopCat.Presheaf (ModuleCat ℂ) X.space) ℤ}
    (i : A ⟶ B)
    (j : (Z X).obj A ⟶ logarithmicDeRham D)
    (k : (Z X).obj B ⟶ logarithmicDeRham D) [Mono j] [Mono k]
    (hj : ∀ n, imageSubobject (j.f n) =
      imageSubobject ((logWeightSubcomplex D (m-1)).arrow.f n))
    (hk : ∀ n, imageSubobject (k.f n) =
      imageSubobject ((logWeightSubcomplex D m).arrow.f n))

theorem step_square (h : (Z X).map i ≫ k = j) :
    (Z X).map i ≫ (stepIso D m k hk).hom =
      (stepIso D (m-1) j hj).hom ≫ (logWeight D).gradedInclusion m := by
  have hu : (logWeight D).gradedInclusion m ≫ (logWeightSubcomplex D m).arrow =
      (logWeightSubcomplex D (m-1)).arrow :=
    Subobject.ofLE_arrow ((logWeight D).monotone (show m-1 ≤ m by omega))
  apply (cancel_mono (logWeightSubcomplex D m).arrow).1
  rw [Category.assoc, stepIso_arrow, h, Category.assoc, hu, stepIso_arrow]

def gradeIso (h : (Z X).map i ≫ k = j) :
    (Z X).obj (cokernel i) ≅ (logWeight D).graded m :=
  PreservesCokernel.iso (Z X) i ≪≫
    cokernel.mapIso ((Z X).map i) ((logWeight D).gradedInclusion m)
      (stepIso D (m-1) j hj) (stepIso D m k hk) (step_square D m i j k hj hk h)

/-- This equation, rather than a bare object isomorphism, controls generators. -/
theorem gradeIso_projection (h : (Z X).map i ≫ k = j) :
    (Z X).map (cokernel.π i) ≫ (gradeIso D m i j k hj hk h).hom =
      (stepIso D m k hk).hom ≫ (logWeight D).gradedProjection m := by
  change (Z X).map (cokernel.π i) ≫
      ((PreservesCokernel.iso (Z X) i).hom ≫
        cokernel.map ((Z X).map i) ((logWeight D).gradedInclusion m)
          (stepIso D (m-1) j hj).hom (stepIso D m k hk).hom
          (step_square D m i j k hj hk h)) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

def sectionsStepIso (a : ℤ) (ha : ClosedUnderDerivative D a) :=
  stepIso D a (LogWeightPresheafInclusion.inclusion D a ha)
    (LogWeightPresheafInclusion.image_eq D a ha)

def sectionsGradeIso (h₀ : ClosedUnderDerivative D (m-1))
    (h₁ : ClosedUnderDerivative D m)
    (hW : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p (m-1) a → LogWeightMembership D V p m a) :
    (Z X).obj (cokernel (intMap D h₀ h₁ hW)) ≅ (logWeight D).graded m :=
  gradeIso D m (intMap D h₀ h₁ hW)
    (LogWeightPresheafInclusion.inclusion D (m-1) h₀)
    (LogWeightPresheafInclusion.inclusion D m h₁)
    (LogWeightPresheafInclusion.image_eq D (m-1) h₀)
    (LogWeightPresheafInclusion.image_eq D m h₁)
    (LogWeightPresheafInclusion.inclusion_comp D h₀ h₁ hW)

theorem sectionsGradeIso_projection (h₀ : ClosedUnderDerivative D (m-1))
    (h₁ : ClosedUnderDerivative D m)
    (hW : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p (m-1) a → LogWeightMembership D V p m a) :
    (Z X).map (cokernel.π (intMap D h₀ h₁ hW)) ≫
        (sectionsGradeIso D m h₀ h₁ hW).hom =
      (sectionsStepIso D m h₁).hom ≫ (logWeight D).gradedProjection m :=
  gradeIso_projection D m (intMap D h₀ h₁ hW)
    (LogWeightPresheafInclusion.inclusion D (m-1) h₀)
    (LogWeightPresheafInclusion.inclusion D m h₁)
    (LogWeightPresheafInclusion.image_eq D (m-1) h₀)
    (LogWeightPresheafInclusion.image_eq D m h₁)
    (LogWeightPresheafInclusion.inclusion_comp D h₀ h₁ hW)

end CodexAIGC.LogWeightGradeProjection

#print axioms CodexAIGC.LogWeightGradeProjection.exists_stepIso
#print axioms CodexAIGC.LogWeightGradeProjection.stepIso_arrow
#print axioms CodexAIGC.LogWeightGradeProjection.step_square
#print axioms CodexAIGC.LogWeightGradeProjection.gradeIso
#print axioms CodexAIGC.LogWeightGradeProjection.gradeIso_projection
#print axioms CodexAIGC.LogWeightGradeProjection.sectionsGradeIso
#print axioms CodexAIGC.LogWeightGradeProjection.sectionsGradeIso_projection
