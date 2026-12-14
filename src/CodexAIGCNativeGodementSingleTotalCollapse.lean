import CodexAIGCNativeGodementSingleTotalComponents

/-! Prepared, unverified: actual chain collapse of the native signed
total single-column complex, with no collapse or QI hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

@[reassoc]
lemma nativeGodementSingleTotal_inclusion_collapse
    (K : CochainComplex (ModuleSheaf R X) ℤ) (n : ℤ) :
    ((NativeGodement.integerSingleColumnFunctor R X).obj K).ιTotal (.up ℤ) n 0 n
        (show ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (n,0)=n from by
          change n+0=n; omega) ≫
        (nativeGodementSingleTotalComponentIso R X K n).hom =
      (nativeGodementIntegerSingleZeroNatIso R X).hom.app (K.X n) := by
  classical
  simp [nativeGodementSingleTotalComponentIso, nativeGodementSingleTotalCollapseHom]

lemma nativeGodementSingleTotalComponentIso_comm
    (K : CochainComplex (ModuleSheaf R X) ℤ) (n m : ℤ)
    (hnm : (ComplexShape.up ℤ).Rel n m) :
    (nativeGodementSingleTotalComponentIso R X K n).hom ≫ K.d n m =
      ((NativeGodement.totalSingleColumnFunctor R X).obj K).d n m ≫
        (nativeGodementSingleTotalComponentIso R X K m).hom := by
  classical
  obtain rfl : m=n+1 := by simpa only [ComplexShape.up_Rel] using hnm.symm
  let S : HomologicalComplex₂ (ModuleSheaf R X) (.up ℤ) (.up ℤ) :=
    (NativeGodement.integerSingleColumnFunctor R X).obj K
  letI : S.HasTotal (.up ℤ) := NativeGodement.integerBicomplex_hasTotal R X S
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  by_cases hj : j=0
  · subst j
    have hi : i=n := by change i+0=n at h; omega
    subst i
    rw [← Category.assoc, nativeGodementSingleTotal_inclusion_collapse]
    let c : (S.total (.up ℤ)).X (n+1) ⟶ K.X (n+1) :=
      (nativeGodementSingleTotalComponentIso R X K (n+1)).hom
    change (nativeGodementIntegerSingleZeroNatIso R X).hom.app (K.X n) ≫ K.d n (n+1) =
      (S.ιTotal (.up ℤ) n 0 n h ≫
        (S.D₁ (.up ℤ) n (n+1) + S.D₂ (.up ℤ) n (n+1))) ≫ c
    simp only [Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      Preadditive.add_comp]
    rw [HomologicalComplex₂.d₁_eq S (.up ℤ)
      (show (ComplexShape.up ℤ).Rel n (n+1) by simp) 0 (n+1)
      (show ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (n+1,0)=n+1 from by
        change n+1+0=n+1; omega)]
    rw [HomologicalComplex₂.d₂_eq S (.up ℤ) n
      (show (ComplexShape.up ℤ).Rel (0:ℤ) 1 by simp) (n+1)
      (show ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (n,1)=n+1 from rfl)]
    have hz : (S.X n).d 0 1 = 0 :=
      nativeGodementIntegerSingle_d_zero R X (K.X n) 0 1
    have hc : S.ιTotal (.up ℤ) (n+1) 0 (n+1)
        (show ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (n+1,0)=n+1 from by
          change n+1+0=n+1; omega) ≫ c =
        (nativeGodementIntegerSingleZeroNatIso R X).hom.app (K.X (n+1)) :=
      nativeGodementSingleTotal_inclusion_collapse R X K (n+1)
    have hs : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (n,0) = (1 : ℤˣ) := rfl
    rw [hz, zero_comp, smul_zero, zero_comp, add_zero, hs, one_smul,
      Category.assoc, hc]
    have hn : (S.d n (n+1)).f 0 ≫
        (nativeGodementIntegerSingleZeroNatIso R X).hom.app (K.X (n+1)) =
      (nativeGodementIntegerSingleZeroNatIso R X).hom.app (K.X n) ≫ K.d n (n+1) :=
      nativeGodementIntegerSingleZero_naturality R X (K.d n (n+1))
    exact hn.symm
  · exact (nativeGodementIntegerSingle_isZero R X (K.X i) j hj).eq_of_src _ _

def nativeGodementSingleTotalCollapseIso
    (K : CochainComplex (ModuleSheaf R X) ℤ) :
    (NativeGodement.totalSingleColumnFunctor R X).obj K ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (nativeGodementSingleTotalComponentIso R X K)
    (nativeGodementSingleTotalComponentIso_comm R X K)

end CodexAIGC.MixedHodge.NativeModuleSheaves
