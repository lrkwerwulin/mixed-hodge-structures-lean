import CodexAIGCHolomorphicOpenImmersionPullback
import CodexAIGCStratumOpenImmersion
import CodexAIGCStacksClopenModule
import CodexAIGCModuleSheafOpenPieces
import CodexAIGCHolomorphicPushPull

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.HolomorphicStratumGluing
open MixedHodge.PetersSteenbrink.Ch04

private abbrev forms (Z : AnalyticManifold) (p : ℕ) :
    TopCat.Sheaf (ModuleCat ℂ) Z.space :=
  ⟨holomorphicFormPresheaf Z p, HolomorphicFormGluing.isSheaf Z p⟩

private abbrev pullback {A B : AnalyticManifold} (f : A.space ⟶ B.space)
    (hf : IsHolomorphicMap A B f) (p : ℕ) :
    forms B p ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj (forms A p) :=
  ⟨HolomorphicPullbackSheaf.presheafMap f hf p⟩

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m p : ℕ)

theorem branchwise_bijective (W : Opens (multipleIntersectionModel D m).analytic.space) :
    Function.Bijective (fun a : HolomorphicForm (multipleIntersectionModel D m).analytic W p =>
      fun I : IntersectionIndex D m => HolomorphicPullbackForms.linear
        (stratumCoproductInclusion D m I) (stratumCoproductInclusion_holomorphic D m I) W p a) := by
  let B := (multipleIntersectionModel D m).analytic
  let A (I : IntersectionIndex D m) := (intersectionModel D I.val).analytic
  let u := StratumOpenImmersion.sigmaHomeomorph D m
  let U := FiniteSigmaClosedCover.piece u
  let f (I : IntersectionIndex D m) := stratumCoproductInclusion D m I
  let F := forms B p
  let G (I : IntersectionIndex D m) :=
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) (f I)).obj (forms (A I) p)
  let φ (I : IntersectionIndex D m) : F ⟶ G I :=
    pullback (f I) (stratumCoproductInclusion_holomorphic D m I) p
  have hR : ∀ I, Set.range (f I).hom = (U I : Set B.space) := StratumOpenImmersion.range_eq D m
  refine Stacks.ClopenModule.bijective_sections ℂ F U (FiniteSigmaClosedCover.disjoint u)
    (FiniteSigmaClosedCover.cover u) G φ ?_ ?_ W
  · intro I V
    change Function.Bijective ((forms (A I) p).obj.map
      ((Opens.map (f I)).map (homOfLE (inf_le_left : V ⊓ U I ≤ V))).op)
    apply ModuleSheafOpenPieces.restriction_bijective_of_eq
    ext x
    change ((f I).hom x ∈ V ∧ (f I).hom x ∈ U I) ↔ (f I).hom x ∈ V
    have hx : (f I).hom x ∈ U I := by
      change (f I).hom x ∈ (U I : Set B.space)
      rw [← hR I]
      exact Set.mem_range_self x
    simp [hx]
  · intro I V hV
    change Function.Bijective (HolomorphicPullbackForms.linear
      (f I) (stratumCoproductInclusion_holomorphic D m I) V p)
    apply HolomorphicOpenImmersionPullback.bijective (f I)
      (StratumOpenImmersion.isOpenEmbedding D m I) (StratumOpenImmersion.immersion D m I)
      (StratumOpenImmersion.dimension_eq D m I) V
    rw [hR I]
    exact hV

end CodexAIGC.HolomorphicStratumGluing
