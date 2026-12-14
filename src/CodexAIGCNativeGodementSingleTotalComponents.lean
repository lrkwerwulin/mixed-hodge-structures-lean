import CodexAIGCNativeGodementSingleColumnDictionary

/-! Prepared, unverified: genuine degreewise total-single-column
collapse and its two inverse identities, by the total coproduct generators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementSingleTotalCollapseHom
    (K : CochainComplex (ModuleSheaf R X) ℤ) (n : ℤ) :
    ((NativeGodement.totalSingleColumnFunctor R X).obj K).X n ⟶ K.X n := by
  classical
  let S := (NativeGodement.integerSingleColumnFunctor R X).obj K
  exact S.totalDesc (fun i j h => if hj : j = 0 then
    ((S.X i).XIsoOfEq hj).hom ≫
      (nativeGodementIntegerSingleZeroNatIso R X).hom.app (K.X i) ≫
        (K.XIsoOfEq (by change i+j=n at h; omega)).hom else 0)

def nativeGodementSingleTotalCollapseInv
    (K : CochainComplex (ModuleSheaf R X) ℤ) (n : ℤ) :
    K.X n ⟶ ((NativeGodement.totalSingleColumnFunctor R X).obj K).X n :=
  (nativeGodementIntegerSingleZeroNatIso R X).inv.app (K.X n) ≫
    ((NativeGodement.integerSingleColumnFunctor R X).obj K).ιTotal (.up ℤ) n 0 n
      (show ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (n,0)=n from by
        change n+0=n; omega)

def nativeGodementSingleTotalComponentIso
    (K : CochainComplex (ModuleSheaf R X) ℤ) (n : ℤ) :
    ((NativeGodement.totalSingleColumnFunctor R X).obj K).X n ≅ K.X n := by
  classical
  refine
    { hom := nativeGodementSingleTotalCollapseHom R X K n
      inv := nativeGodementSingleTotalCollapseInv R X K n
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply HomologicalComplex₂.total.hom_ext
    intro i j h
    by_cases hj : j=0
    · subst j
      have hi : i=n := by change i+0=n at h; omega
      subst i
      simp [nativeGodementSingleTotalCollapseHom, nativeGodementSingleTotalCollapseInv]
      let S : HomologicalComplex₂ (ModuleSheaf R X) (.up ℤ) (.up ℤ) :=
        (NativeGodement.integerSingleColumnFunctor R X).obj K
      letI : S.HasTotal (.up ℤ) := NativeGodement.integerBicomplex_hasTotal R X S
      change S.ιTotal (.up ℤ) n 0 n h =
        S.ιTotal (.up ℤ) n 0 n h ≫ 𝟙 ((S.total (.up ℤ)).X n)
      exact (Category.comp_id _).symm
    · exact (nativeGodementIntegerSingle_isZero R X (K.X i) j hj).eq_of_src _ _
  · simp [nativeGodementSingleTotalCollapseInv, nativeGodementSingleTotalCollapseHom]

end CodexAIGC.MixedHodge.NativeModuleSheaves
