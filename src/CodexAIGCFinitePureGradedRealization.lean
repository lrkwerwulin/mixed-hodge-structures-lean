import CodexAIGCFinitePureGradedComparison
import CodexAIGCPureIsomorphisms

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat
open CategoryTheory Complexification

def splitObject (X : FinitePureGradedCat.{u}) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (RationalCarrier X)
  hodge := X.splitMixed

def realizationLinear {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) :
    RationalCarrier X →ₗ[ℚ] RationalCarrier Y :=
  LinearMap.pi (fun k => (f k).linear.comp (X.carrierEvaluation k))

def splitMap {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : splitObject X ⟶ splitObject Y where
  linear := realizationLinear f
  weight_preserves n := by
    rintro z ⟨x,hx,rfl⟩
    intro k hk
    change (f k).linear (x k) = 0
    rw [hx k hk,map_zero]
  hodge_preserves p := by
    rintro z ⟨x,hx,rfl⟩
    change _ ∈ Y.hodgeStep p
    simp only [hodgeStep,Submodule.mem_iInf,Submodule.mem_comap]
    intro k
    have he : (Y.carrierEvaluation k).comp (realizationLinear f) =
        (f k).linear.comp (X.carrierEvaluation k) := rfl
    have hc := congrArg (fun a => a.baseChange ℂ) he
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hc
    change (((Y.carrierEvaluation k).baseChange ℂ).comp ((realizationLinear f).baseChange ℂ)) x ∈
      (Y.piece k).hodge.hodge.step p
    rw [hc,LinearMap.comp_apply]
    change x ∈ X.hodgeStep p at hx
    simp only [hodgeStep,Submodule.mem_iInf,Submodule.mem_comap] at hx
    exact (f k).preserves_step p (hx k)

def splitFunctor : FinitePureGradedCat.{u} ⥤ MixedHodgeCat.{u} where
  obj := splitObject
  map := splitMap
  map_id X := by apply MixedHodgeMorphism.linear_ext; rfl
  map_comp f g := by apply MixedHodgeMorphism.linear_ext; rfl

theorem splitMap_shortExact {X Y Z : FinitePureGradedCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ShortExactData f g) : MixedHodgeCat.ShortExactData (splitMap f) (splitMap g) where
  injective := by intro x y he; funext k; exact h.injective k (congrFun he k)
  exact := by
    intro y
    constructor
    · intro hy
      have hex : ∀ k, ∃ x, (f k).linear x = y k := fun k =>
        (h.exact k _).mp (congrFun hy k)
      exact ⟨fun k => Classical.choose (hex k),funext (fun k => Classical.choose_spec (hex k))⟩
    · rintro ⟨x,rfl⟩
      funext k
      exact (h.exact k).apply_apply_eq_zero (x k)
  surjective := by
    intro z
    exact ⟨fun k => Classical.choose (h.surjective k (z k)),
      funext (fun k => Classical.choose_spec (h.surjective k (z k)))⟩

def gradedRealizationMorphism (X : FinitePureGradedCat.{u}) (k : ℤ) :
    (gradedObject (splitObject X)).piece k ⟶ X.piece k where
  linear := (X.gradedPieceEquiv k).toLinearMap
  preserves p := by
    rintro z ⟨x,hx,rfl⟩
    change x ∈ (inducedGradedHodge X.weightFiltration X.hodgeFiltration k).step p at hx
    rw [X.inducedHodge_gradedPieceEquiv k p] at hx
    exact hx

def gradedRealizationIso (X : FinitePureGradedCat.{u}) : gradedObject (splitObject X) ≅ X where
  hom k := X.gradedRealizationMorphism k
  inv k := (X.gradedRealizationMorphism k).inverse (X.gradedPieceEquiv k).bijective
  hom_inv_id := by funext k; exact (X.gradedRealizationMorphism k).inverse_comp _
  inv_hom_id := by funext k; exact (X.gradedRealizationMorphism k).comp_inverse _

end CodexAIGC.MixedHodge.FinitePureGradedCat
