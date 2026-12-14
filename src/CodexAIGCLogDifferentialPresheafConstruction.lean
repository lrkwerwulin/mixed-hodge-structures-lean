import CodexAIGCDivisorialRestriction
import CodexAIGCNormalizedLinearFunctor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.LogDifferentialPresheafConstruction
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.DivisorialRestriction
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev Raw (V : Opens X.space) := Ambient D V ⧸ relations D V

def generators : (Opens X.space)ᵒᵖ ⥤ Type :=
  NormalizedLinearFunctor.triple
    (holomorphicFormPresheaf X 1 ⋙ forget (ModuleCat ℂ))
    (holomorphicFunctionModulePresheaf X ⋙ forget (ModuleCat ℂ))
    (groupCompletionPresheaf (divisorialMonoidSheaf D) ⋙ forget (ModuleCat ℤ))

def generator (V : (Opens X.space)ᵒᵖ) (i : (generators D).obj V) : Raw D V.unop :=
  (relations D V.unop).mkQ (i.1,i.2.1 ⊗ₜ[ℤ] i.2.2)

theorem generator_ext (V W : (Opens X.space)ᵒᵖ) (u v : Raw D V.unop →ₗ[ℂ] Raw D W.unop)
    (hh : ∀ i : (generators D).obj V, u (generator D V i) = v (generator D V i)) : u = v := by
  apply QuotientTensorExt.ext (K := ℂ) (A := HolomorphicFunction X V.unop)
    (M := HolomorphicForm X V.unop 1) (G := DivisorialGroupRaw D V.unop)
    (N := Raw D W.unop) (relations D V.unop)
  intro w f g
  exact hh (w,f,g)

def functor
    (maps : ∀ {V W : Opens X.space}, W ≤ V → (Raw D V →ₗ[ℂ] Raw D W))
    (hmaps : ∀ {V W : Opens X.space} (h : W ≤ V)
      (w : HolomorphicForm X V 1) (f : HolomorphicFunction X V) (g : DivisorialGroupRaw D V),
      maps h ((relations D V).mkQ (w,f ⊗ₜ[ℤ] g)) =
        (relations D W).mkQ (formRestrict X h 1 w,functionRestrict X h f ⊗ₜ[ℤ] groupMap D h g)) :
    TopCat.Presheaf (ModuleCat ℂ) X.space :=
  NormalizedLinearFunctor.functor
    (fun V => ModuleCat.of ℂ (Raw D V.unop)) (generators D) (generator D)
    (fun f => maps (leOfHom f.unop))
    (fun f i => hmaps (leOfHom f.unop) i.1 i.2.1 i.2.2) (generator_ext D)

end CodexAIGC.LogDifferentialPresheafConstruction
