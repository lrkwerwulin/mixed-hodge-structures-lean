import CodexAIGCNativeGodementIntegerTotal
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! Prepared and unverified: the native signed total functor is exact.
Its degree-n object is the genuine coproduct of the diagonal components;
native sheaf AB4, rather than any sheaf AB4-star assumption, supplies the
exactness. This does not assert that totalization preserves column QIs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev DiagonalIndex (n : ℤ) :=
  (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) ⁻¹' {n}

def diagonalFunctor (n : ℤ) :
    HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ) ⥤
      (Discrete (DiagonalIndex n) ⥤ SheafCategory R X) where
  obj B := Discrete.functor (fun ij => (B.X ij.val.1).X ij.val.2)
  map f := Discrete.natTrans (fun ij => (f.f ij.as.val.1).f ij.as.val.2)
  map_id _ := by ext ij; rfl
  map_comp _ _ := by ext ij; rfl

instance diagonalFunctor_additive (n : ℤ) : (diagonalFunctor R X n).Additive where
  map_add {A B} f g := by ext ij; rfl

def diagonalEvaluationIso (n : ℤ) (ij : DiagonalIndex n) :
    diagonalFunctor R X n ⋙
      (evaluation (Discrete (DiagonalIndex n)) (SheafCategory R X)).obj (Discrete.mk ij) ≅
    HomologicalComplex.eval (CochainComplex (SheafCategory R X) ℤ) (.up ℤ) ij.val.1 ⋙
      HomologicalComplex.eval (SheafCategory R X) (.up ℤ) ij.val.2 :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl)

instance diagonalFunctor_preservesFiniteLimits (n : ℤ) :
    PreservesFiniteLimits (diagonalFunctor R X n) := by
  refine ⟨fun J _ _ => ?_⟩
  exact preservesLimitsOfShape_of_evaluation _ J (fun ij =>
    preservesLimitsOfShape_of_natIso (diagonalEvaluationIso R X n ij.as).symm)

instance diagonalFunctor_preservesFiniteColimits (n : ℤ) :
    PreservesFiniteColimits (diagonalFunctor R X n) := by
  refine ⟨fun J _ _ => ?_⟩
  exact preservesColimitsOfShape_of_evaluation _ J (fun ij =>
    preservesColimitsOfShape_of_natIso (diagonalEvaluationIso R X n ij.as).symm)

instance diagonalFunctor_preservesHomology (n : ℤ) :
    (diagonalFunctor R X n).PreservesHomology := by infer_instance

def totalDegreeIso (n : ℤ) :
    HomologicalComplex₂.totalFunctor (SheafCategory R X) (.up ℤ) (.up ℤ) (.up ℤ) ⋙
      HomologicalComplex.eval (SheafCategory R X) (.up ℤ) n ≅
    diagonalFunctor R X n ⋙
      (colim : (Discrete (DiagonalIndex n) ⥤ SheafCategory R X) ⥤ SheafCategory R X) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro B C f
    change (HomologicalComplex₂.total.map f (.up ℤ)).f n ≫ 𝟙 _ =
      𝟙 _ ≫ colim.map ((diagonalFunctor R X n).map f)
    rw [Category.comp_id, Category.id_comp]
    apply Sigma.hom_ext
    intro ij
    have hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (ij.val.1,ij.val.2)=n := by
      simpa only [Set.mem_preimage,Set.mem_singleton_iff] using ij.property
    change B.ιTotal (.up ℤ) ij.val.1 ij.val.2 n hij ≫
      (HomologicalComplex₂.total.map f (.up ℤ)).f n =
        colimit.ι _ (Discrete.mk ij) ≫ colim.map ((diagonalFunctor R X n).map f)
    rw [HomologicalComplex₂.ιTotal_map, colim_map, ι_colimMap]
    rfl)

instance nativeTotalFunctor_additive :
    (HomologicalComplex₂.totalFunctor (SheafCategory R X) (.up ℤ) (.up ℤ) (.up ℤ)).Additive where
  map_add {A B} f g := by
    ext n
    apply HomologicalComplex₂.total.hom_ext
    intro i j hij
    simp only [HomologicalComplex₂.totalFunctor_map,
      HomologicalComplex₂.ιTotal_map, HomologicalComplex.add_f_apply,
      Preadditive.comp_add, Preadditive.add_comp]

instance nativeTotalFunctor_preservesHomology :
    (HomologicalComplex₂.totalFunctor (SheafCategory R X) (.up ℤ) (.up ℤ) (.up ℤ)).PreservesHomology := by
  apply ((HomologicalComplex₂.totalFunctor (SheafCategory R X)
    (.up ℤ) (.up ℤ) (.up ℤ)).exact_tfae.out 1 2).mp
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  change (S.map (HomologicalComplex₂.totalFunctor (SheafCategory R X)
    (.up ℤ) (.up ℤ) (.up ℤ) ⋙ HomologicalComplex.eval (SheafCategory R X) (.up ℤ) n)).Exact
  exact (ShortComplex.exact_iff_of_iso
    (ShortComplex.mapNatIso S (totalDegreeIso R X n))).2
      ((hS.map (diagonalFunctor R X n)).map colim)

end CodexAIGC.MixedHodge.NativeGodement
