import CodexAIGCSmoothOpenImmersionPullback
import CodexAIGCStratumOpenImmersion
import CodexAIGCStacksClopenModule
import CodexAIGCModuleSheafOpenPieces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace CodexAIGC.SmoothStratumGluing
open MixedHodge.PetersSteenbrink.Ch04

private abbrev forms (Z : AnalyticManifold) (p : ℕ) :
    TopCat.Sheaf (ModuleCat ℂ) Z.space := by
  letI := atlasChartedSpace Z
  letI := atlasRealManifold Z
  have h : TopCat.Presheaf.IsSheaf (smoothFormPresheaf Z p) := by
    simpa only [smoothFormPresheaf, ComplexSmoothPresheafResolution.presheaf, smoothRestrict] using
      ComplexSmoothSheaf.isSheaf (M := Z.space) (𝓘(ℝ, Coordinates Z)) p
  exact ⟨smoothFormPresheaf Z p, h⟩

private abbrev pullback {A B : AnalyticManifold} (f : A.space ⟶ B.space)
    (hf : IsHolomorphicMap A B f) (p : ℕ) :
    forms B p ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj (forms A p) :=
  ⟨{ app W := ModuleCat.ofHom (SmoothOpenImmersionPullback.linear f hf W.unop p)
     naturality V W h := by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       exact SmoothOpenImmersionPullback.restriction f hf (leOfHom h.unop) p a }⟩

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m p : ℕ)

def branchwise : SmoothForms (multipleIntersectionModel D m).analytic ⊤ p →ₗ[ℂ]
    ((I : IntersectionIndex D m) → SmoothForms (intersectionModel D I.val).analytic ⊤ p) :=
  LinearMap.pi (fun I => smoothPullback _ _ (stratumCoproductInclusion D m I)
    (stratumCoproductInclusion_holomorphic D m I) p)

theorem branchwise_bijective : Function.Bijective (branchwise D m p) := by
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
    (FiniteSigmaClosedCover.cover u) G φ ?_ ?_ ⊤
  · intro I W
    change Function.Bijective ((forms (A I) p).obj.map
      ((Opens.map (f I)).map (homOfLE (inf_le_left : W ⊓ U I ≤ W))).op)
    apply ModuleSheafOpenPieces.restriction_bijective_of_eq
    ext x
    change ((f I).hom x ∈ W ∧ (f I).hom x ∈ U I) ↔ (f I).hom x ∈ W
    have hx : (f I).hom x ∈ U I := by
      change (f I).hom x ∈ (U I : Set B.space)
      rw [← hR I]
      exact Set.mem_range_self x
    simp [hx]
  · intro I W hW
    change Function.Bijective (SmoothOpenImmersionPullback.linear
      (f I) (stratumCoproductInclusion_holomorphic D m I) W p)
    apply SmoothOpenImmersionPullback.bijective_linear _
      (StratumOpenImmersion.isOpenEmbedding D m I) (StratumOpenImmersion.immersion D m I)
      (StratumOpenImmersion.dimension_eq D m I) W
    rw [hR I]
    exact hW

theorem existsUnique_map {M : Type} [AddCommGroup M] [Module ℂ M]
    (branch : ∀ I : IntersectionIndex D m, M →ₗ[ℂ] SmoothForms (intersectionModel D I.val).analytic ⊤ p) :
    ∃! L : M →ₗ[ℂ] SmoothForms (multipleIntersectionModel D m).analytic ⊤ p,
      ∀ I a, smoothPullback _ _ (stratumCoproductInclusion D m I)
        (stratumCoproductInclusion_holomorphic D m I) p (L a) = branch I a := by
  let e := LinearEquiv.ofBijective (branchwise D m p) (branchwise_bijective D m p)
  let L := e.symm.toLinearMap.comp (LinearMap.pi branch)
  have h (I : IntersectionIndex D m) (a : M) :
      smoothPullback _ _ (stratumCoproductInclusion D m I)
        (stratumCoproductInclusion_holomorphic D m I) p (L a) = branch I a :=
    congrFun (e.apply_symm_apply ((LinearMap.pi branch) a)) I
  refine ⟨L, h, ?_⟩
  intro K hK
  apply LinearMap.ext
  intro a
  apply (branchwise_bijective D m p).1
  funext I
  exact (hK I a).trans (h I a).symm

end CodexAIGC.SmoothStratumGluing
