import CodexAIGCNativeGodementSingleTotalCollapse

/-! Prepared, unverified: naturality of the genuine total single-column
collapse, keeping the actual chain map at every total coproduct generator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGodementSingleTotalCollapseIso_naturality
    {K L : CochainComplex (ModuleSheaf R X) ℤ} (f : K ⟶ L) :
    (NativeGodement.totalSingleColumnFunctor R X).map f ≫
        (nativeGodementSingleTotalCollapseIso R X L).hom =
      (nativeGodementSingleTotalCollapseIso R X K).hom ≫ f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  by_cases hj : j=0
  · subst j
    have hi : i=n := by change i+0=n at h; omega
    subst i
    simp only [comp_f]
    change _ ≫ ((HomologicalComplex₂.total.map
      ((NativeGodement.integerSingleColumnFunctor R X).map f) (.up ℤ)).f n ≫
        (nativeGodementSingleTotalComponentIso R X L n).hom) = _
    have hcK : ((NativeGodement.integerSingleColumnFunctor R X).obj K).ιTotal
        (.up ℤ) n 0 n h ≫ (nativeGodementSingleTotalCollapseIso R X K).hom.f n =
      (nativeGodementIntegerSingleZeroNatIso R X).hom.app (K.X n) := by
      change ((NativeGodement.integerSingleColumnFunctor R X).obj K).ιTotal
        (.up ℤ) n 0 n h ≫ (nativeGodementSingleTotalComponentIso R X K n).hom = _
      exact nativeGodementSingleTotal_inclusion_collapse R X K n
    rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
      nativeGodementSingleTotal_inclusion_collapse, ← Category.assoc, hcK]
    exact nativeGodementIntegerSingleZero_naturality R X (f.f n)
  · exact (nativeGodementIntegerSingle_isZero R X (K.X i) j hj).eq_of_src _ _

def nativeGodementSingleTotalCollapseNatIso :
    NativeGodement.totalSingleColumnFunctor R X ≅
      𝟭 (CochainComplex (ModuleSheaf R X) ℤ) :=
  NatIso.ofComponents (nativeGodementSingleTotalCollapseIso R X)
    (fun f => nativeGodementSingleTotalCollapseIso_naturality R X f)

end CodexAIGC.MixedHodge.NativeModuleSheaves
