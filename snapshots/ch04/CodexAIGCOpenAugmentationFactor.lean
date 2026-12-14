import CodexAIGCInverseImageHomology
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex

namespace CodexAIGC.OpenAugmentationFactor
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

private theorem constant_unit (R : Type) [CommRing R] {S : TopCat} {U : Opens S}
    (hU : IsTerminal U) :
    (constantSheafAdj (Opens.grothendieckTopology S) (ModuleCat R) hU).unit.app
      (ModuleCat.of R R) = (constantSectionUnit R S).app (op U) := by
  rw [constantSheafAdj, Adjunction.comp_unit_app]
  exact Category.id_comp _

private theorem inverse_image_constant_isIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (R : Type) [CommRing R] :
    IsIso (inverseImageConstant R D) := by
  let S := TopCat.of D.openComplement
  let T := X.space
  let f : S ⟶ T := D.inclusion
  let U : Opens S := Opens.comap f.hom ⊤
  have hUtop : U = (⊤ : Opens S) := map_top (Opens.comap f.hom)
  let hU : IsTerminal U := IsTerminal.ofUniqueHom
    (fun V => homOfLE (show V ≤ U from hUtop.symm ▸ le_top)) (fun _ _ => Subsingleton.elim _ _)
  let hT : IsTerminal (⊤ : Opens T) := IsTerminal.ofUniqueHom
    (fun V => homOfLE (show V ≤ (⊤ : Opens T) by exact le_top))
    (fun _ _ => Subsingleton.elim _ _)
  let E := (sheafSections (Opens.grothendieckTopology S) (ModuleCat R)).obj (op U)
  let a := constantSheafAdj (Opens.grothendieckTopology S) (ModuleCat R) hU
  let b := constantSheafAdj (Opens.grothendieckTopology T) (ModuleCat R) hT
  let p := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f
  let c : _ ⊣ E := b.comp p
  let M := ModuleCat.of R R
  let e := (a.leftAdjointUniq c).app M
  have he := Adjunction.unit_leftAdjointUniq_hom_app a c M
  have hx : inverseImageConstant R D = e.hom := by
    apply (a.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change a.unit.app M ≫ E.map (inverseImageConstant R D) = a.unit.app M ≫ E.map e.hom
    rw [show a.unit.app M ≫ E.map e.hom = c.unit.app M from he]
    change a.unit.app M ≫ E.map (inverseImageConstant R D) = (b.comp p).unit.app M
    rw [Adjunction.comp_unit_app, constant_unit R hU, constant_unit R hT]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Classical.choose_spec (exists_inverseImageConstant R D)).1 ⊤ x
  rw [hx]
  infer_instance

theorem exists_constant_complex_iso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (R : Type) [CommRing R] :
    ∃ u : constantComplex R (TopCat.of D.openComplement) ⟶
        inverseImageComplex R D.inclusion (constantComplex R X.space),
      IsIso u ∧ u.f 0 = (singleObjXSelf (.up ℤ) 0 (constantSheaf R (TopCat.of D.openComplement))).hom ≫
        inverseImageConstant R D ≫
        (TopCat.Sheaf.pullback (ModuleCat R) D.inclusion).map
          (singleObjXSelf (.up ℤ) 0 (constantSheaf R X.space)).inv := by
  let S := TopCat.of D.openComplement
  let F := TopCat.Sheaf.pullback (ModuleCat R) D.inclusion
  let K := inverseImageComplex R D.inclusion (constantComplex R X.space)
  let t := (singleObjXSelf (.up ℤ) 0 (constantSheaf R (TopCat.of D.openComplement))).hom ≫
        inverseImageConstant R D ≫
        (TopCat.Sheaf.pullback (ModuleCat R) D.inclusion).map
          (singleObjXSelf (.up ℤ) 0 (constantSheaf R X.space)).inv
  have hz : K.d 0 1 = 0 := by
    change CochainComplex.of.d (fun n : ℤ => F.obj ((constantComplex R X.space).X n))
      (fun n => F.map ((constantComplex R X.space).d n (n+1))) (0 : ℤ) ((0 : ℤ)+1) = 0
    refine (CochainComplex.of_d _ _ (0 : ℤ)).trans ?_
    exact F.map_zero _ _
  obtain ⟨u, hu, _⟩ := ClosedSingleDegreeChainMap.exists_map (constantSheaf R S) K
    t (by rw [hz, comp_zero])
  refine ⟨u, ?_, hu⟩
  letI (i : ℤ) : IsIso (u.f i) := by
    by_cases hi : i = 0
    · subst i
      rw [hu]
      dsimp only [t]
      letI := inverse_image_constant_isIso D R
      infer_instance
    · have hS := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (constantSheaf R S) i hi
      have hT := F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        (constantSheaf R X.space) i hi)
      exact isIso_of_source_target_iso_zero (u.f i) hS.isoZero hT.isoZero
  exact HomologicalComplex.Hom.isIso_of_components u

private theorem pull_comp (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    {A B C : CochainComplex (ModuleSheaf R T) ℤ} (a : A ⟶ B) (b : B ⟶ C) :
    inverseImageComplexMap R f (a ≫ b) =
      inverseImageComplexMap R f a ≫ inverseImageComplexMap R f b := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (TopCat.Sheaf.pullback (ModuleCat R) f).map_comp (a.f n) (b.f n)

theorem quasiIso_of_restricted_comparison {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (hA : QuasiIso (holomorphicConstantAugmentation X))
    (hB : IsIso (inverseImageComplexMap ℂ D.inclusion (ordinaryToLog D ≫ logInclusion D))) :
    QuasiIso (openConstantAugmentation D) := by
  let f := D.inclusion
  obtain ⟨u, huIso, hu⟩ := exists_constant_complex_iso D ℂ
  have hfactor : openConstantAugmentation D = u ≫
      inverseImageComplexMap ℂ f (holomorphicConstantAugmentation X) ≫
      inverseImageComplexMap ℂ f (ordinaryToLog D ≫ logInclusion D) := by
    symm
    apply (Classical.choose_spec (exists_openConstantAugmentation D)).2
    rw [comp_f, hu]
    congr 1
    change ((inverseImageComplexMap ℂ f (holomorphicConstantAugmentation X) ≫
      inverseImageComplexMap ℂ f (ordinaryToLog D ≫ logInclusion D)).f 0) = _
    rw [← pull_comp]
    rfl
  rw [hfactor]
  letI := huIso
  letI := hA
  letI := CodexAIGC.InverseImageHomology.map_quasiIso ℂ f (holomorphicConstantAugmentation X)
  letI := hB
  infer_instance

end CodexAIGC.OpenAugmentationFactor

#print axioms CodexAIGC.OpenAugmentationFactor.quasiIso_of_restricted_comparison

#print axioms CodexAIGC.OpenAugmentationFactor.exists_constant_complex_iso
