import CodexAIGCResidueConstantDetermination
import CodexAIGCPetersSteenbrinkCh04Sec03Comparison
import CodexAIGCCoefficientDirectImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex

namespace CodexAIGC.ResidueTateAugmentation
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients ResidueConstantDetermination

variable {X Y : AnalyticManifold} {R : Type} [CommRing R]
variable (i : Y.space ⟶ X.space) (M : ModuleCat R) (r : R →+* ℂ)

private abbrev H₀ := holomorphicFormSheaf Y 0

def degreeZeroIso :
    (holomorphicDeRham Y).X 0 ≅ H₀ (Y := Y) :=
  (holomorphicDeRhamNat Y).extendXIso ComplexShape.embeddingUpNat rfl

theorem constant_closed :
    (holomorphicConstantZero Y ≫ (degreeZeroIso (Y := Y)).inv) ≫
      (holomorphicDeRham Y).d 0 1 = 0 := by
  let Z := constantSheaf ℂ Y.space
  let s := singleObjXSelf (.up ℤ) 0 Z
  let a := holomorphicConstantAugmentation Y
  have ha : a.f 0 = s.hom ≫ holomorphicConstantZero Y ≫ (degreeZeroIso (Y := Y)).inv :=
    (Classical.choose_spec (exists_holomorphicConstantAugmentation Y)).1
  apply (cancel_epi s.hom).mp
  rw [comp_zero]
  calc
    _ = a.f 0 ≫ (holomorphicDeRham Y).d 0 1 := by rw [ha]; simp only [Category.assoc]
    _ = (constantComplex ℂ Y.space).d 0 1 ≫ a.f 1 := a.comm 0 1
    _ = 0 := by
      change (0 : (constantComplex ℂ Y.space).X 0 ⟶ (constantComplex ℂ Y.space).X 1) ≫ _ = 0
      exact zero_comp

theorem exists_section_map (φ : M ⟶ (ModuleCat.restrictScalars r).obj (ModuleCat.of ℂ ℂ)) :
    ∃ v : constant (Y := Y) M ⟶ (restrict Y.space r).obj (H₀ (Y := Y)),
      (∀ (V : Opens Y.space) (t : M),
        v.hom.app (op V) ((unit (Y := Y) M).app (op V) t) =
          ((holomorphicSectionUnit Y 0).app (op V))
            (holomorphicConstantForm Y V (φ t))) ∧
      v ≫ (restrict Y.space r).map ((degreeZeroIso (Y := Y)).inv ≫ (holomorphicDeRham Y).d 0 1) = 0 := by
  let T := Y.space
  let C := (Opens T)ᵒᵖ
  let G := ModuleCat.restrictScalars r
  let J := Opens.grothendieckTopology T
  let A := (Functor.const C).obj M
  let B := (Functor.const C).obj (ModuleCat.of ℂ ℂ)
  let Z := constantSheaf ℂ T
  let j : A ⟶ B ⋙ G :=
    { app := fun _ => φ
      naturality := by intro U V f; simp [A, B] }
  let u := j ≫ Functor.whiskerRight (constantSectionUnit ℂ T) G
  let Q := (restrict T r).obj Z
  let q : constant (Y := Y) M ⟶ Q :=
    ⟨CategoryTheory.sheafifyLift J u Q.property⟩
  have hq : ResidueConstantDetermination.unit (Y := Y) M ≫ q.hom = u :=
    CategoryTheory.toSheafify_sheafifyLift J u Q.property
  let v := q ≫ (restrict T r).map (holomorphicConstantZero Y)
  refine ⟨v, ?_, ?_⟩
  · intro V t
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hq (op V)) t
    have hn := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sheafificationAdjunction J (ModuleCat ℂ)).unit.naturality
        (holomorphicConstantZeroPresheaf Y)) (op V)) (φ t)
    change ((holomorphicConstantZeroPresheaf Y).app (op V) ≫
      (holomorphicSectionUnit Y 0).app (op V)) (φ t) =
      (holomorphicConstantZero Y).hom.app (op V) ((constantSectionUnit ℂ T).app (op V) (φ t)) at hn
    change q.hom.app (op V) ((unit (Y := Y) M).app (op V) t) =
      (constantSectionUnit ℂ T).app (op V) (φ t) at h
    change (holomorphicConstantZero Y).hom.app (op V)
        (q.hom.app (op V) ((unit (Y := Y) M).app (op V) t)) = _
    rw [h, ← hn]
    rfl
  · dsimp only [v]
    rw [Category.assoc, ← Functor.map_comp, ← Category.assoc, constant_closed]
    simp only [Functor.map_zero, comp_zero]

theorem shift_term_inv_d {A : Type*} [Category A] [Preadditive A]
    (C : CochainComplex A ℤ) (n i j p q : ℤ) (hp : p = i + n) (hq : q = j + n) :
    (C.shiftFunctorObjXIso n i p hp).inv ≫ ((CochainComplex.shiftFunctor A n).obj C).d i j =
      n.negOnePow • (C.d p q ≫ (C.shiftFunctorObjXIso n j q hq).inv) := by
  subst p
  subst q
  simp [CochainComplex.shiftFunctor, HomologicalComplex.XIsoOfEq]

theorem from_concentrated {A : Type*} [Category A] [Preadditive A]
    (S T : CochainComplex A ℤ) (m : ℤ)
    (hs : ∀ n, n ≠ m → IsZero (S.X n))
    (u : S.X m ⟶ T.X m) (hu : u ≫ T.d m (m+1) = 0) :
    ∃! w : S ⟶ T, w.f m = u := by
  let v (n : ℤ) : S.X n ⟶ T.X n := if h : n = m then h.symm ▸ u else 0
  let f := CochainComplex.ofHom v (by
    intro n
    by_cases hn : n = m
    · subst n
      have hp : m+1 ≠ m := by omega
      have hz : S.d m (m+1) = 0 := (hs _ hp).eq_of_tgt _ _
      simpa only [v, dif_pos rfl, dif_neg hp, hz, zero_comp] using hu
    · exact (hs _ hn).eq_of_src _ _)
  have hf : f.f m = u := by simp [f, v]
  refine ⟨f, hf, ?_⟩
  intro g hg
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = m
  · subst n
    exact hg.trans hf.symm
  · exact (hs n hn).eq_of_src _ _

end CodexAIGC.ResidueTateAugmentation

#print axioms CodexAIGC.ResidueTateAugmentation.exists_section_map
