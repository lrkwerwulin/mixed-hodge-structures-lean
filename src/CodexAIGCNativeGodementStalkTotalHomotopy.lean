import CodexAIGCNativeGodementStalkTotalRetraction
import Mathlib.Tactic.Abel

/-! Actual: the full native signed total Homotopy, with its
commutation equation derived from the actual vertical homotopy and the
proved horizontal cancellation. No Homotopy/QI/commutation input occurs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

private lemma fourTermCancellation {M : Type*} [AddCommGroup M]
    (a b c d e f : M) (hac : a+c=0) (hbde : b+d+e=f) :
    a+b+c+d+e=f := by
  calc
    a+b+c+d+e = (a+c)+(b+d+e) := by abel
    _ = f := by rw [hac, hbde, zero_add]

private lemma consecutiveComposite
    {C : CochainComplex (ModuleCat.{u} R) ℤ} {A : ModuleCat.{u} R}
    (h : ∀ a b, C.X a ⟶ C.X b) (ι : ∀ b, C.X b ⟶ A) (j : ℤ) :
    h (j+1) (j+1-1) ≫ ι (j+1-1) = h (j+1) j ≫ ι j := by
  have hj : j+1-1=j := by omega
  rw [hj]

lemma signedStalkTotalContraction_comm (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) (n : ℤ) :
    (𝟙 ((stalkIntegerBicomplex R X x K).total (.up ℤ)) : (stalkIntegerBicomplex R X x K).total (.up ℤ) ⟶ (stalkIntegerBicomplex R X x K).total (.up ℤ)).f n =
      dNext n (signedStalkTotalContractionComponent R X x K) +
        prevD n (signedStalkTotalContractionComponent R X x K) +
          (stalkTotalRetraction R X x K ≫ stalkTotalAugmentation R X x K).f n := by
  let B := stalkIntegerBicomplex R X x K
  apply HomologicalComplex₂.total.hom_ext
  intro i j hn
  have hn₁ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i+1,j)=n+1 := by
    change i+1+j=n+1
    change i+j=n at hn
    omega
  have hn₂ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j+1)=n+1 := by
    change i+(j+1)=n+1
    change i+j=n at hn
    omega
  have hprev : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j-1)=n-1 := by
    change i+(j-1)=n-1
    change i+j=n at hn
    omega
  have hcross : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i+1,j-1)=n := by
    change i+1+(j-1)=n
    change i+j=n at hn
    omega
  let inc := B.ιTotal (.up ℤ) i j n hn
  let incCross := B.ιTotal (.up ℤ) (i+1) (j-1) n hcross
  let a : (B.X i).X j ⟶ (B.total (.up ℤ)).X n :=
    (ComplexShape.up ℤ).ε (i+1) •
      ((integerStalkResolutionMap R X x (K.d i (i+1))).f j ≫
        (integerStalkResolutionContraction R X x (K.X (i+1))).hom j (j-1)) ≫ incCross
  let b : (B.X i).X j ⟶ (B.total (.up ℤ)).X n :=
    (integerStalkResolutionComplex R X x (K.X i)).d j (j+1) ≫
      (integerStalkResolutionContraction R X x (K.X i)).hom (j+1) j ≫ inc
  let c : (B.X i).X j ⟶ (B.total (.up ℤ)).X n :=
    (ComplexShape.up ℤ).ε i •
      ((integerStalkResolutionContraction R X x (K.X i)).hom j (j-1) ≫
        (integerStalkResolutionMap R X x (K.d i (i+1))).f (j-1)) ≫ incCross
  let d : (B.X i).X j ⟶ (B.total (.up ℤ)).X n :=
    (integerStalkResolutionContraction R X x (K.X i)).hom j (j-1) ≫
      (integerStalkResolutionComplex R X x (K.X i)).d (j-1) j ≫ inc
  let e : (B.X i).X j ⟶ (B.total (.up ℤ)).X n :=
    (integerStalkResolutionRetraction R X x (K.X i)).f j ≫
      (integerStalkResolutionAugmentation R X x (K.X i)).f j ≫ inc
  have hac : a+c=0 := by
    have h := congrArg (fun f => f ≫ incCross)
      (signedStalkContraction_horizontal_cancel R X x (K.d i (i+1)) i j)
    simpa only [a, c, Preadditive.add_comp, zero_comp, Linear.units_smul_comp] using h
  have hbde : b+d+e=inc := by
    have h := (integerStalkResolutionContraction R X x (K.X i)).comm j
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j+1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (j-1) j by simp)] at h
    have h' := congrArg (fun f => f ≫ inc) h.symm
    simpa only [b, d, e, id_f, comp_f, Category.id_comp,
      Preadditive.add_comp, Category.assoc] using h'
  have hVerticalIndex := consecutiveComposite R
    (integerStalkResolutionContraction R X x (K.X i)).hom
    (fun l => B.ιTotalOrZero (.up ℤ) i l n) j
  have hnRaw : i+j=n := hn
  have hsum := fourTermCancellation a b c d e inc hac hbde
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n+1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n-1) n by simp)]
  simp only [id_f, Category.comp_id, comp_f, Preadditive.comp_add,
    HomologicalComplex₂.total_d, Preadditive.add_comp,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
    ι_signedStalkTotalContractionComponent_assoc,
    stalkTotalRetraction, stalkTotalAugmentation,
    HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ιTotal_map]
  rw [HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp) j _ hn₁,
    HomologicalComplex₂.d₂_eq _ _ i (show (ComplexShape.up ℤ).Rel j (j+1) by simp) _ hn₂]
  simp only [Category.assoc, ι_signedStalkTotalContractionComponent,
    Linear.units_smul_comp,
    Linear.comp_units_smul, HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hprev,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp)
      (j-1) _ hcross,
    HomologicalComplex₂.d₂_eq _ _ i (show (ComplexShape.up ℤ).Rel (j-1) j by simp) _ hn]
  rw [hVerticalIndex]
  dsimp only [B, stalkIntegerBicomplex, Functor.mapHomologicalComplex,
    integerStalkResolutionFunctor, stalkResolutionFunctor,
    integerStalkResolutionComplex, stalkResolutionComplex] at *
  simpa [HomologicalComplex₂.ιTotalOrZero, HomologicalComplex₂.ιTotal,
    GradedObject.ιMapObjOrZero, hnRaw, hn, hcross, show j+1-1=j by omega,
    HomologicalComplex₂.ιTotalOrZero_eq (stalkIntegerBicomplex R X x K) (.up ℤ) (i+1) (j-1) n hcross,
    HomologicalComplex₂.ιTotalOrZero_eq (stalkIntegerBicomplex R X x K) (.up ℤ) i j n hn,
    a, b, c, d, e, inc, incCross, B, ComplexShape.ε₁, ComplexShape.ε₂,
    TotalComplexShape.ε₁, TotalComplexShape.ε₂, stalkIntegerBicomplex,
    Functor.mapHomologicalComplex, integerStalkResolutionFunctor,
    integerStalkResolutionAugmentationNat, integerStalkResolutionRetractionNat,
    integerStalkResolutionComplex, stalkResolutionComplex, stalkResolutionFunctor,
    integerStalkResolutionRetraction, integerStalkResolutionAugmentation,
    stalkResolutionRetractionNat, stalkResolutionAugmentationNat,
    one_smul, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
    Int.units_mul_self, Category.assoc, add_assoc,
    integerStalkResolutionMap, stalkBicomplexRetraction, stalkBicomplexAugmentation] using hsum.symm

def signedStalkTotalContraction (x : X)
    (K : CochainComplex (SheafCategory R X) ℤ) :
    Homotopy (𝟙 ((stalkIntegerBicomplex R X x K).total (.up ℤ)))
      (stalkTotalRetraction R X x K ≫ stalkTotalAugmentation R X x K) where
  hom := signedStalkTotalContractionComponent R X x K
  zero n m h := signedStalkTotalContractionComponent_zero R X x K n m
    (by simpa only [ComplexShape.up_Rel] using h)
  comm := signedStalkTotalContraction_comm R X x K

end CodexAIGC.MixedHodge.NativeGodement














