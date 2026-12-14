import CodexAIGCNativeScalarExtensionTensor

/-! Converting genuine scalar-extension squares to tensor-product squares. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeScalarExtension
open CategoryTheory
variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
  {M N : ModuleCat K} {P Q : ModuleCat S}

theorem tensorized_square (d : M ⟶ N) (e : P ⟶ Q)
    (a : (ModuleCat.extendScalars (algebraMap K S)).obj M ⟶ P)
    (b : (ModuleCat.extendScalars (algebraMap K S)).obj N ⟶ Q)
    (h : (ModuleCat.extendScalars (algebraMap K S)).map d ≫ b = a ≫ e) :
    (b.hom.comp (tensorEquiv (S:=S) N).symm.toLinearMap).comp (d.hom.baseChange S) =
      e.hom.comp (a.hom.comp (tensorEquiv (S:=S) M).symm.toLinearMap) := by
  let E := ModuleCat.extendScalars (algebraMap K S)
  let u := tensorEquiv (S:=S) M
  let v := tensorEquiv (S:=S) N
  apply LinearMap.ext
  intro x
  have hn := tensorEquiv_naturality (S:=S) d (u.symm x)
  change v ((E.map d).hom (u.symm x)) = d.hom.baseChange S (u (u.symm x)) at hn
  rw [LinearEquiv.apply_symm_apply] at hn
  have hv : v.symm (d.hom.baseChange S x) = (E.map d).hom (u.symm x) := by
    apply v.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hn.symm
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (u.symm x)
  change b.hom (v.symm (d.hom.baseChange S x)) = e.hom (a.hom (u.symm x))
  rw [hv]
  exact hc

end CodexAIGC.MixedHodge.NativeScalarExtension
