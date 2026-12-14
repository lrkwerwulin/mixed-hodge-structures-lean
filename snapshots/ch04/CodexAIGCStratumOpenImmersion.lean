import CodexAIGCSec02ResidueCore
import CodexAIGCStratumImmersionGeometry
import CodexAIGCFiniteSigmaClosedCover

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Topology TopologicalSpace

namespace CodexAIGC.StratumOpenImmersion
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)

def sigmaHomeomorph : (multipleIntersectionModel D m).analytic.space ≃ₜ
    (Σ I : IntersectionIndex D m, (intersectionModel D I.val).analytic.space) :=
  (multipleIntersectionModel D m).underlying.trans
    { toEquiv := Equiv.sigmaCongrRight (fun I => (intersectionModel D I.val).underlying.symm.toEquiv)
      continuous_toFun := continuous_sigma (fun I =>
        continuous_sigmaMk.comp (intersectionModel D I.val).underlying.symm.continuous)
      continuous_invFun := continuous_sigma (fun I =>
        continuous_sigmaMk.comp (intersectionModel D I.val).underlying.continuous) }

theorem range_eq (I : IntersectionIndex D m) :
    Set.range (stratumCoproductInclusion D m I).hom =
      (FiniteSigmaClosedCover.piece (sigmaHomeomorph D m) I : Set (multipleIntersectionModel D m).analytic.space) :=
  FiniteSigmaClosedCover.range_eq (sigmaHomeomorph D m) I

theorem isOpenEmbedding (I : IntersectionIndex D m) :
    IsOpenEmbedding (stratumCoproductInclusion D m I).hom :=
  (sigmaHomeomorph D m).symm.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk

theorem immersion (I : IntersectionIndex D m) :
    IsHolomorphicImmersion (intersectionModel D I.val).analytic
      (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I) := by
  let A := intersectionModel D I.val
  let B := multipleIntersectionModel D m
  let u := stratumCoproductInclusion D m I
  have hu := stratumCoproductInclusion_holomorphic D m I
  refine ⟨hu, ?_⟩
  intro x
  obtain ⟨e, k, he, hk, hinj⟩ := A.holomorphicImmersion.2 x
  obtain ⟨j, hj, hy⟩ := B.analytic.covers (u x)
  let j' : Chart B.analytic := ⟨j, hj⟩
  refine ⟨e, j', he, hy, ?_⟩
  have hf (y : A.analytic.space) : A.map y = B.map (u y) := by
    change (A.underlying y).val = (B.underlying (B.underlying.symm ⟨I, A.underlying y⟩)).2.val
    rw [B.underlying.apply_symm_apply]
  have hd := StratumImmersionGeometry.factor_derivative u B.map A.map hu B.holomorphicImmersion.1
    hf x e j' k he hy hk
  change Function.Injective (fderiv ℂ (fun z => k.val (A.map (e.val.symm z))) (e.val x)) at hinj
  rw [hd] at hinj
  intro a b hab
  exact hinj (congrArg (fun t => (fderiv ℂ (fun z => k.val (B.map (j'.val.symm z)))
    (j'.val (u x))) t) hab)

theorem dimension_eq (I : IntersectionIndex D m) :
    (intersectionModel D I.val).analytic.dimension = (multipleIntersectionModel D m).analytic.dimension := by
  rw [(intersectionModel D I.val).dimension_eq, (multipleIntersectionModel D m).dimension_eq, I.property]

end CodexAIGC.StratumOpenImmersion
