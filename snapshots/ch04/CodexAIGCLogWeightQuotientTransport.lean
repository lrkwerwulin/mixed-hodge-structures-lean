import CodexAIGCCh04Sec01StatementsCore
import CodexAIGCSheafifiedCochainQuotientLocalExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Adjunction.Limits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightQuotientTransport

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold}

abbrev sectionsToSheaf (X : AnalyticManifold) :=
  (SheafifiedLocalExactness.sheafify ℂ X.space).mapHomologicalComplex (.up ℤ)

private theorem identifies_step (D : SimpleNormalCrossingDivisor X) (m : ℤ)
    {K : CochainComplex (TopCat.Presheaf (ModuleCat ℂ) X.space) ℤ}
    (j : (sectionsToSheaf X).obj K ⟶ logarithmicDeRham D) [Mono j]
    (h : ∀ n, imageSubobject (j.f n) = imageSubobject ((logWeightSubcomplex D m).arrow.f n)) :
    ∃ e : (sectionsToSheaf X).obj K ≅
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
  refine ⟨a.symm ≪≫ b,?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hb, ← ha, ← Category.assoc, a.inv_hom_id, Category.id_comp]

/-- A sectionwise representative of the two genuine weight levels
identifies the sheafification of their quotient with the original grade. -/
theorem grade_iso (D : SimpleNormalCrossingDivisor X) (m : ℤ)
    {A B : CochainComplex (TopCat.Presheaf (ModuleCat ℂ) X.space) ℤ}
    (i : A ⟶ B)
    (j : (sectionsToSheaf X).obj A ⟶ logarithmicDeRham D)
    (k : (sectionsToSheaf X).obj B ⟶ logarithmicDeRham D) [Mono j] [Mono k]
    (hj : ∀ n, imageSubobject (j.f n) = imageSubobject ((logWeightSubcomplex D (m-1)).arrow.f n))
    (hk : ∀ n, imageSubobject (k.f n) = imageSubobject ((logWeightSubcomplex D m).arrow.f n))
    (h : (sectionsToSheaf X).map i ≫ k = j) :
    Nonempty ((sectionsToSheaf X).obj (cokernel i) ≅
      ((logWeight D).graded m)) := by
  obtain ⟨a,ha⟩ := identifies_step D (m-1) j hj
  obtain ⟨b,hb⟩ := identifies_step D m k hk
  let W := logWeight D
  let u := Subobject.ofLE _ _ (W.monotone (show m-1 ≤ m by omega))
  have hu : u ≫ (logWeightSubcomplex D m).arrow = (logWeightSubcomplex D (m-1)).arrow :=
    Subobject.ofLE_arrow (W.monotone (show m-1 ≤ m by omega))
  have hc : (sectionsToSheaf X).map i ≫ b.hom = a.hom ≫ u := by
    apply (cancel_mono (logWeightSubcomplex D m).arrow).1
    rw [Category.assoc,hb,h,Category.assoc,hu,ha]
  letI : PreservesColimitsOfShape WalkingParallelPair (SheafifiedLocalExactness.sheafify ℂ X.space) := by
    exact (sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℂ)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact ⟨PreservesCokernel.iso (sectionsToSheaf X) i ≪≫
    cokernel.mapIso ((sectionsToSheaf X).map i) u a b hc⟩

#print axioms grade_iso

end CodexAIGC.LogWeightQuotientTransport
