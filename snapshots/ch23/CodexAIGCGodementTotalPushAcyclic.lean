import CodexAIGCGodementPushAcyclic
import CodexAIGCNativeGodementTotalTermAcyclicity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.GodementTotalPushAcyclic
open CodexAIGC.MixedHodge.NativeGodement CodexAIGC.MixedHodge.NativeModuleSheaves
attribute [local instance] Abelian.hasFiniteBiproducts
variable (R : Type) [CommRing R] {S T : TopCat.{0}} (f : S ⟶ T)

theorem finiteSupport_acyclic {ι : Type} (A : ι → ModuleSheaf R S) (s : Finset ι)
    [HasCoproduct A] (hz : ∀ i, i ∉ s → IsZero (A i))
    (hA : ∀ i, i ∈ s → NativeGlobalSectionsAcyclic R T
      ((GodementPushAcyclic.push R f).obj (A i))) :
    NativeGlobalSectionsAcyclic R T ((GodementPushAcyclic.push R f).obj (∐ A)) := by
  let F := GodementPushAcyclic.push R f
  let B := fun i : {i // i ∈ s} => A i.1
  let e := F.mapIso (CodexAIGC.MixedHodge.AcyclicResolution.finiteSupportCoproductIso A s hz) ≪≫
    Functor.mapBiproduct F B
  apply nativeGlobalSectionsAcyclic_of_iso R T e.symm
  exact nativeGlobalSectionsAcyclic_finiteBiproduct R T
    (fun i : {i // i ∈ s} => F.obj (B i)) (fun i => hA i.1 i.2)

private abbrev Diagonal (n : ℤ) :=
  (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) ⁻¹' {n}

private def support (d n : ℤ) : Finset (Diagonal n) := by
  classical
  exact (Finset.Icc d n).attach.image (fun (i : {i // i ∈ Finset.Icc d n}) =>
    (⟨(i.1,n-i.1), by change i.1+(n-i.1)=n; omega⟩ : Diagonal n))

theorem totalTerm_acyclic (K : CochainComplex (ModuleSheaf R S) ℤ) (d : ℤ)
    [K.IsStrictlyGE d] (n : ℤ) :
    NativeGlobalSectionsAcyclic R T ((GodementPushAcyclic.push R f).obj
      (((totalResolutionFunctor R S).obj K).X n)) := by
  classical
  let B := (integerBicomplexFunctor R S).obj K
  let A : Diagonal n → ModuleSheaf R S := fun i => (B.X i.1.1).X i.1.2
  letI : HasCoproduct A := by
    change HasCoproduct (B.toGradedObject.mapObjFun
      (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) n)
    exact integerBicomplex_hasTotal R S B n
  let s := support d n
  change NativeGlobalSectionsAcyclic R T ((GodementPushAcyclic.push R f).obj (∐ A))
  apply finiteSupport_acyclic R f A s
  · intro i hi
    have hsum : i.1.1+i.1.2=n := i.2
    have hout : i.1.1 < d ∨ i.1.2 < 0 := by
      by_contra h
      have hh : i.1.1 ∈ Finset.Icc d n := by
        simp only [Finset.mem_Icc]
        omega
      apply hi
      change i ∈ (Finset.Icc d n).attach.image _
      apply Finset.mem_image.mpr
      refine ⟨⟨i.1.1,hh⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · dsimp
        omega
    rcases hout with hh | hv
    · exact integerBicomplex_term_isZero_of_horizontal R S K _ _
        (K.isZero_of_isStrictlyGE d _ hh)
    · exact CochainComplex.isZero_of_isStrictlyGE (B.X i.1.1) 0 _ hv
  · intro i _
    exact GodementPushAcyclic.objectTerm_acyclic R f (K.X i.1.1) i.1.2

end CodexAIGC.GodementTotalPushAcyclic
