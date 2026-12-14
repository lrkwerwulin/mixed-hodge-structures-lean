import CodexAIGCIntegerRawTensorHomology
import Mathlib.Algebra.Homology.Monoidal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory HomologicalComplex
open scoped MonoidalCategory TensorProduct

/-- The actual complex concentrated in degree zero, retaining its integral torsion. -/
def integerTwoTorsionSingle : CochainComplex (ModuleCat ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of ℤ (ZMod 2))

/-- This is the library's actual Koszul total tensor, separate from `tensorRight`. -/
def integerTotalTensor : CochainComplex (ModuleCat ℤ) ℤ :=
  HomologicalComplex.tensorObj integerSumCochain integerTwoTorsionSingle

/-- The one surviving summand gives the canonical map into the actual total term. -/
def integerSingleTensorInclusion (n : ℤ) :
    integerRawTensorCochain.X n ⟶ integerTotalTensor.X n :=
  ((integerSumCochain.X n) ◁
    (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2))).inv) ≫
      ιTensorObj integerSumCochain integerTwoTorsionSingle n 0 n (add_zero n)

/-- Actual total coproduct descent: only the degree-zero second factor survives. -/
def integerSingleTensorProjection (n : ℤ) :
    integerTotalTensor.X n ⟶ integerRawTensorCochain.X n :=
  mapBifunctorDesc (K₁ := integerSumCochain) (K₂ := integerTwoTorsionSingle)
    (F := curriedTensor (ModuleCat ℤ)) (c := ComplexShape.up ℤ)
    (fun a b hab => if hb : b = 0 then
      (integerSumCochain.XIsoOfEq (by change a + b = n at hab; simpa only [hb, add_zero] using hab)).hom ⊗ₘ
        (singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2)) b hb).hom
      else 0)

/-- The projection really restricts to the canonical map on every total summand. -/
theorem integerSingleTensorProjection_summand (a b n : ℤ) (hab : a + b = n) :
    ιTensorObj integerSumCochain integerTwoTorsionSingle a b n hab ≫
      integerSingleTensorProjection n =
    if hb : b = 0 then
      (integerSumCochain.XIsoOfEq (by change a + b = n at hab; simpa only [hb, add_zero] using hab)).hom ⊗ₘ
        (singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2)) b hb).hom
    else 0 := by
  apply ι_mapBifunctorDesc

/-- The degree-zero summand and genuine total descent are mutually inverse. -/
theorem integerSingleTensorInclusion_projection (n : ℤ) :
    integerSingleTensorInclusion n ≫ integerSingleTensorProjection n = 𝟙 _ := by
  simp only [integerSingleTensorInclusion, integerSingleTensorProjection, assoc,
    ι_mapBifunctorDesc]
  simp [singleObjXSelf, integerRawTensorCochain]
  rfl

theorem integerSingleTensorProjection_inclusion (n : ℤ) :
    integerSingleTensorProjection n ≫ integerSingleTensorInclusion n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro a b hab
  by_cases hb : b = 0
  · subst b
    have ha : a = n := by change a + 0 = n at hab; simpa only [add_zero] using hab
    subst a
    have hz : ιTensorObj integerSumCochain integerTwoTorsionSingle n 0 n (add_zero n) ≫
        integerSingleTensorProjection n =
        (integerSumCochain.X n) ◁
          (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2))).hom := by
      simpa [singleObjXSelf] using integerSingleTensorProjection_summand n 0 n (add_zero n)
    have ht : ((integerSumCochain.X n) ◁
          (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2))).hom) ≫
        integerSingleTensorInclusion n =
        ιTensorObj integerSumCochain integerTwoTorsionSingle n 0 n (add_zero n) := by
      unfold integerSingleTensorInclusion
      rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, id_comp]
    exact (assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ integerSingleTensorInclusion n) hz).trans
      (ht.trans (comp_id _).symm))
  · have hs : IsZero (integerTwoTorsionSingle.X b) :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2)) b hb
    letI : Subsingleton (integerTwoTorsionSingle.X b) := ModuleCat.subsingleton_of_isZero hs
    letI : Subsingleton ((integerSumCochain.X a) ⊗[ℤ] (integerTwoTorsionSingle.X b)) := inferInstance
    have ht : IsZero ((integerSumCochain.X a) ⊗ (integerTwoTorsionSingle.X b) : ModuleCat ℤ) :=
      ModuleCat.isZero_of_subsingleton _
    exact ht.eq_of_src _ _
def integerSingleTensorTermIso (n : ℤ) :
    integerRawTensorCochain.X n ≅ integerTotalTensor.X n where
  hom := integerSingleTensorInclusion n
  inv := integerSingleTensorProjection n
  hom_inv_id := integerSingleTensorInclusion_projection n
  inv_hom_id := integerSingleTensorProjection_inclusion n

theorem integerSingleTensorInclusion_comm (i j : ℤ) :
    integerSingleTensorInclusion i ≫ integerTotalTensor.d i j =
      integerRawTensorCochain.d i j ≫ integerSingleTensorInclusion j := by
  dsimp only [integerTotalTensor, integerRawTensorCochain]
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · simp only [integerSingleTensorInclusion, assoc, mapBifunctor.d_eq,
      Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
    rw [mapBifunctor.d₁_eq _ _ _ _ hij _ _ (by simp),
      mapBifunctor.d₂_eq' _ _ _ _ _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
    simp only [integerTwoTorsionSingle, single_obj_d, Functor.map_zero,
      zero_comp, smul_zero, comp_zero, add_zero]
    simp [integerRawTensorCochain, whisker_exchange_assoc]
  · simp only [HomologicalComplex.shape _ i j hij,
      comp_zero, zero_comp]

/-- Actual chain isomorphism with the full library total tensor, not a degreewise surrogate. -/
def integerRawTensorTotalIso : integerRawTensorCochain ≅ integerTotalTensor :=
  HomologicalComplex.Hom.isoOfComponents integerSingleTensorTermIso
    (fun i j _ => integerSingleTensorInclusion_comm i j)

end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
