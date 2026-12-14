import CodexAIGCContinuousPointChainContraction

/-! A constructed primitive for every positive-degree closed continuous
singular cochain on a point. No positive exactness or acyclicity is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

lemma continuousPoint_positive_cocycle_primitive (n : ℕ)
    (φ : ((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).X (n+1))
    (hφ : (((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).d (n+1) (n+2)) φ = 0) :
    ∃ β : ((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).X n,
      (((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).d n (n+1)) β = φ := by
  change Module.Dual R (((continuousChainFunctor R).obj (TopCat.of PUnit)).X (n+1)) at φ
  let β := (pointChainCone R n).hom.dualMap φ
  refine ⟨β,?_⟩
  apply LinearMap.ext
  intro x
  have h := ConcreteCategory.congr_hom (pointChainCone_boundary R n) x
  have hz := LinearMap.congr_fun hφ ((pointChainCone R (n+1)) x)
  change φ ((((continuousChainFunctor R).obj (TopCat.of PUnit)).d (n+2) (n+1))
    ((pointChainCone R (n+1)) x)) = 0 at hz
  change φ ((pointChainCone R n)
    ((((continuousChainFunctor R).obj (TopCat.of PUnit)).d (n+1) n) x)) = φ x
  change (((continuousChainFunctor R).obj (TopCat.of PUnit)).d (n+2) (n+1))
    ((pointChainCone R (n+1)) x) + (pointChainCone R n)
      ((((continuousChainFunctor R).obj (TopCat.of PUnit)).d (n+1) n) x) = x at h
  have he := congrArg φ h
  rw [map_add,hz,zero_add] at he
  exact he
end CodexAIGC.MixedHodge.ContinuousSingular

