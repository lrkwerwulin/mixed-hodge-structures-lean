import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Prepared and unverified: canonical short-complex homology maps on actual
module cycle classes, independent of filtrations and finite dimensionality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ModuleShortHomologyClasses
open CategoryTheory
variable {K : Type*} [Field K] {T U : ShortComplex (ModuleCat K)}

def cyclesLinear (b : T ⟶ U) :
    T.moduleCatLeftHomologyData.K →ₗ[K] U.moduleCatLeftHomologyData.K where
  toFun x := ⟨b.τ₂.hom x.val,by
    have h := congrArg (fun q => q.hom x.val) b.comm₂₃
    change U.g.hom (b.τ₂.hom x.val)=b.τ₃.hom (T.g.hom x.val) at h
    change U.g.hom (b.τ₂.hom x.val)=0
    rw [h,x.property,map_zero]⟩
  map_add' x y := Subtype.ext (b.τ₂.hom.map_add x.val y.val)
  map_smul' k x := Subtype.ext (b.τ₂.hom.map_smul k x.val)

theorem cyclesLinear_incoming (b : T ⟶ U) (x : T.X₁) :
    cyclesLinear b (T.moduleCatToCycles x)=U.moduleCatToCycles (b.τ₁.hom x) := by
  apply Subtype.ext
  exact (congrArg (fun q => q.hom x) b.comm₁₂).symm

def quotientLinear (b : T ⟶ U) :
    T.moduleCatLeftHomologyData.H →ₗ[K] U.moduleCatLeftHomologyData.H :=
  (LinearMap.range T.moduleCatToCycles).mapQ (LinearMap.range U.moduleCatToCycles)
    (cyclesLinear b) (by
      rintro x ⟨v,rfl⟩
      exact ⟨b.τ₁.hom v,(cyclesLinear_incoming b v).symm⟩)

def homologyMapData (b : T ⟶ U) :
    ShortComplex.LeftHomologyMapData b T.moduleCatLeftHomologyData
      U.moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (cyclesLinear b)
  φH := ModuleCat.ofHom (quotientLinear b)
  commi := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  commf' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact cyclesLinear_incoming b x
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem projectionDictionary {A : Type*} [Category A]
    {Z Z' Q Q' H H' : A} (e : H ≅ Q) (e' : H' ≅ Q')
    (π : Z ⟶ Q) (π' : Z' ⟶ Q') (k : Z ⟶ Z')
    (h : H ⟶ H') (q : Q ⟶ Q')
    (hq : h ≫ e'.hom = e.hom ≫ q) (hπ : π ≫ q = k ≫ π') :
    π ≫ e.inv ≫ h = k ≫ π' ≫ e'.inv := by
  apply (cancel_mono e'.hom).mp
  simp only [Category.assoc]
  rw [hq,Iso.inv_hom_id_assoc,← Category.assoc k π',Iso.inv_hom_id,
    Category.comp_id]
  exact hπ

theorem projection_homologyMap (b : T ⟶ U) :
    T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap b =
    ModuleCat.ofHom (cyclesLinear b) ≫ U.moduleCatLeftHomologyData.π ≫
      U.moduleCatHomologyIso.inv := by
  exact projectionDictionary T.moduleCatHomologyIso U.moduleCatHomologyIso
    T.moduleCatLeftHomologyData.π U.moduleCatLeftHomologyData.π
    (ModuleCat.ofHom (cyclesLinear b)) (ShortComplex.homologyMap b)
    (ModuleCat.ofHom (quotientLinear b)) (homologyMapData b).homologyMap_comm
    (homologyMapData b).commπ

end CodexAIGC.MixedHodge.ModuleShortHomologyClasses