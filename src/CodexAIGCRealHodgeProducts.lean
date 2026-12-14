import CodexAIGCRealHodgeUniversal
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.CategoryTheory.Abelian.Basic

noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits
namespace InternalFamily
variable {K M N ι : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [DecidableEq ι]

omit [DecidableEq ι] in
theorem iSup_prod (A : ι → Submodule K M) (B : ι → Submodule K N) :
    (⨆ i,(A i).prod (B i))=(⨆ i,A i).prod (⨆ i,B i) := by
  simp only [LinearMap.prod_eq_sup_map,← Submodule.map_iSup,iSup_sup_eq]

theorem prod_isInternal (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B) :
    DirectSum.IsInternal (fun i => (A i).prod (B i)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    have he : (⨆ j,⨆ (_ : j≠i),(A j).prod (B j))=
        (⨆ j,⨆ (_ : j≠i),A j).prod (⨆ j,⨆ (_ : j≠i),B j) := by
      simp only [LinearMap.prod_eq_sup_map,← Submodule.map_iSup,iSup_sup_eq]
    rw [he]
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact Prod.ext (Submodule.disjoint_def.mp (hA.submodule_iSupIndep i) x.1 hx.1 hy.1)
      (Submodule.disjoint_def.mp (hB.submodule_iSupIndep i) x.2 hx.2 hy.2)
  · rw [iSup_prod,hA.submodule_iSup_eq_top,hB.submodule_iSup_eq_top,Submodule.prod_top]
end InternalFamily

namespace RealHodgeCat

abbrev productComplexEquiv (X Y : RealHodgeCat.{u}) :
    RealComplexification.Carrier (X.carrier × Y.carrier) ≃ₗ[ℂ]
      RealComplexification.Carrier X.carrier × RealComplexification.Carrier Y.carrier :=
  TensorProduct.prodRight ℝ ℂ ℂ X.carrier Y.carrier

theorem productComplexEquiv_conj (X Y : RealHodgeCat.{u})
    (x : RealComplexification.Carrier (X.carrier × Y.carrier)) :
    productComplexEquiv X Y (RealComplexification.conj x) =
      (RealComplexification.conj (productComplexEquiv X Y x).1,
        RealComplexification.conj (productComplexEquiv X Y x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

def productObject (X Y : RealHodgeCat.{u}) : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (X.carrier × Y.carrier)
  hodge := {
    component i := ((X.hodge.component i).prod (Y.hodge.component i)).comap
      (productComplexEquiv X Y).toLinearMap
    internal := by
      apply InternalFamily.comap_isInternal _
        (InternalFamily.prod_isInternal X.hodge.component Y.hodge.component
          X.hodge.internal Y.hodge.internal) _ (productComplexEquiv X Y).injective
      rw [LinearMap.range_eq_top_of_surjective _ (productComplexEquiv X Y).surjective]
      simp only [inf_top_eq]
      exact (InternalFamily.prod_isInternal X.hodge.component Y.hodge.component
        X.hodge.internal Y.hodge.internal).submodule_iSup_eq_top
    conjugate := by
      intro p q
      ext x
      simp only [RealComplexification.mem_conjSubmodule,Submodule.mem_comap,
        Submodule.mem_prod,productComplexEquiv_conj,LinearEquiv.coe_coe]
      rw [← RealComplexification.mem_conjSubmodule,← RealComplexification.mem_conjSubmodule,
        X.hodge.conjugate,Y.hodge.conjugate] }
theorem productComplexEquiv_fst (X Y : RealHodgeCat.{u})
    (x : RealComplexification.Carrier (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).1 = (LinearMap.fst ℝ X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

theorem productComplexEquiv_snd (X Y : RealHodgeCat.{u})
    (x : RealComplexification.Carrier (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).2 = (LinearMap.snd ℝ X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

def productFst (X Y : RealHodgeCat.{u}) : productObject X Y ⟶ X where
  linear := LinearMap.fst ℝ X.carrier Y.carrier
  preserves := by
    intro i
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_fst X Y x) ▸ hx.1

def productSnd (X Y : RealHodgeCat.{u}) : productObject X Y ⟶ Y where
  linear := LinearMap.snd ℝ X.carrier Y.carrier
  preserves := by
    intro i
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_snd X Y x) ▸ hx.2

theorem productComplexEquiv_prod {Z X Y : RealHodgeCat.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) (x : RealComplexification.Carrier Z.carrier) :
    productComplexEquiv X Y ((f.linear.prod g.linear).baseChange ℂ x) =
      (f.linear.baseChange ℂ x, g.linear.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => apply Prod.ext <;> simp [hx, hy]

def productLift {Z X Y : RealHodgeCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ productObject X Y where
  linear := f.linear.prod g.linear
  preserves := by
    intro i
    rintro y ⟨x, hx, rfl⟩
    change productComplexEquiv X Y ((f.linear.prod g.linear).baseChange ℂ x) ∈
      (X.hodge.component i).prod (Y.hodge.component i)
    rw [productComplexEquiv_prod]
    exact ⟨f.preserves i ⟨x,hx,rfl⟩, g.preserves i ⟨x,hx,rfl⟩⟩

def productFan (X Y : RealHodgeCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (productFst X Y) (productSnd X Y)

def productFanIsLimit (X Y : RealHodgeCat.{u}) : IsLimit (productFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g => productLift f g)
    (fun _ _ => by apply RealHodgeMorphism.linear_ext; rfl)
    (fun _ _ => by apply RealHodgeMorphism.linear_ext; rfl)
    (fun {Z} f g m hfst hsnd => by
      apply RealHodgeMorphism.linear_ext
      ext x
      exact Prod.ext
        (congrArg (fun t : Z ⟶ X => t.linear x) hfst)
        (congrArg (fun t : Z ⟶ Y => t.linear x) hsnd))

instance (X Y : RealHodgeCat.{u}) : HasBinaryProduct X Y :=
  ⟨⟨⟨productFan X Y, productFanIsLimit X Y⟩⟩⟩

instance : HasBinaryProducts (RealHodgeCat.{u}) :=
  hasBinaryProducts_of_hasLimit_pair _

end RealHodgeCat
end CodexAIGC.MixedHodge