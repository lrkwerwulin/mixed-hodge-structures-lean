import CodexAIGCPetersSteenbrinkCh03Sec05ExtStatements
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Quotient

/-! The topology of the actual Jacobian quotient in (III–14), with the
weight condition for the p-th quotient in Lemma 3.29. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open scoped TensorProduct Manifold ContDiff

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

open CategoryTheory Topology

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable (H : MHSCat.{0} R) (p : ℤ)

abbrev JacobianVectorQuotient := (ℂ ⊗[R] H.carrier) ⧸ H.hodge.hodge.step p

local instance : FiniteDimensional ℂ (JacobianVectorQuotient R H p) := by
  letI := H.finite
  infer_instance

abbrev jacobianDimension := Module.finrank ℂ (JacobianVectorQuotient R H p)
abbrev JacobianCoordinates := Fin (jacobianDimension R H p) → ℂ

def jacobianVectorCoordinates : JacobianVectorQuotient R H p ≃ₗ[ℂ] JacobianCoordinates R H p :=
  (Module.finBasis ℂ (JacobianVectorQuotient R H p)).equivFun

/-- This sends a vector to its actual class modulo F^p in the chosen
finite-dimensional complex coordinates. -/
def jacobianVectorProjection : (ℂ ⊗[R] H.carrier) →ₗ[ℂ] JacobianCoordinates R H p :=
  (jacobianVectorCoordinates R H p).toLinearMap.comp (H.hodge.hodge.step p).mkQ

def projectedJacobianLattice : AddSubgroup (JacobianCoordinates R H p) :=
  (integralLattice R H).map (jacobianVectorProjection R H p).toAddMonoidHom

abbrev JacobianCoordinateQuotient := (JacobianCoordinates R H p) ⧸ projectedJacobianLattice R H p

theorem exists_jacobianCoordinateEquiv :
    ∃! e : Jacobian R H p ≃+ JacobianCoordinateQuotient R H p,
      ∀ x : ℂ ⊗[R] H.carrier, e (jacobianClass R H p x) =
        QuotientAddGroup.mk' (projectedJacobianLattice R H p) (jacobianVectorProjection R H p x) := by
  sorry

def jacobianCoordinateEquiv := Classical.choose (exists_jacobianCoordinateEquiv R H p)

/-- The topology on the literal additive quotient is transported from
the quotient of the finite-dimensional complex vector space. -/
abbrev jacobianTopology : TopologicalSpace (Jacobian R H p) :=
  TopologicalSpace.induced (jacobianCoordinateEquiv R H p) inferInstance

/-- The same topology is obtained after any complex linear change of
coordinates on H_C/F^p. -/
theorem jacobianTopology_independent
    (e : JacobianVectorQuotient R H p ≃ₗ[ℂ] JacobianCoordinates R H p) :
    let π := e.toLinearMap.comp (H.hodge.hodge.step p).mkQ
    let Λ := (integralLattice R H).map π.toAddMonoidHom
    ∀ u : Jacobian R H p ≃+ (JacobianCoordinates R H p ⧸ Λ),
      (∀ x : ℂ ⊗[R] H.carrier, u (jacobianClass R H p x) = QuotientAddGroup.mk' Λ (π x)) →
      TopologicalSpace.induced u inferInstance = jacobianTopology R H p := by
  sorry

def jacobianCoordinateProjection : JacobianCoordinates R H p → Jacobian R H p :=
  (jacobianCoordinateEquiv R H p).symm ∘ QuotientAddGroup.mk' (projectedJacobianLattice R H p)

/-- The topology in the Lie-group assertion is fixed before any atlas
is chosen. The quotient projection is locally a biholomorphism. -/
structure JacobianComplexLieModel where
  charted : letI := jacobianTopology R H p
    ChartedSpace (JacobianCoordinates R H p) (Jacobian R H p)
  t2 : letI := jacobianTopology R H p
    T2Space (Jacobian R H p)
  manifold : letI := jacobianTopology R H p
    letI := charted
    IsManifold (𝓘(ℂ, JacobianCoordinates R H p)) ⊤ (Jacobian R H p)
  local_quotient : letI := jacobianTopology R H p
    letI := charted
    ∀ x : JacobianCoordinates R H p,
      ∃ e : OpenPartialHomeomorph (JacobianCoordinates R H p) (Jacobian R H p),
        x ∈ e.source ∧ (∀ y ∈ e.source, e y = jacobianCoordinateProjection R H p y) ∧
        ContMDiffOn (𝓘(ℂ, JacobianCoordinates R H p)) (𝓘(ℂ, JacobianCoordinates R H p)) ⊤ e e.source ∧
        ContMDiffOn (𝓘(ℂ, JacobianCoordinates R H p)) (𝓘(ℂ, JacobianCoordinates R H p)) ⊤ e.symm e.target

def JacobianComplexLieModel.IsComplexLie {R : Subring ℝ} [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] {H : MHSCat.{0} R} {p : ℤ}
    (L : JacobianComplexLieModel R H p) : Prop := by
  letI := jacobianTopology R H p
  letI := L.charted
  exact LieAddGroup (𝓘(ℂ, JacobianCoordinates R H p)) ⊤ (Jacobian R H p)

theorem projectedJacobianLattice_discrete (hR : IntegralCoeff R) [Module.Free R H.carrier]
    (hweight : H.hodge.weight.step (2*p-1) = ⊤) :
    DiscreteTopology (projectedJacobianLattice R H p) ∧
      IsClosed ((projectedJacobianLattice R H p : AddSubgroup _) : Set (JacobianCoordinates R H p)) := by
  sorry

/-- Lemma 3.29 for J^p(H) applies the negative-weight hypothesis to
H(p), equivalently W_{2p-1}H = H. -/
theorem lemma_3_29 (hR : IntegralCoeff R)
    (H : MHSCat.{0} R) [Module.Free R H.carrier] (p : ℤ)
    (hweight : H.hodge.weight.step (2*p-1) = ⊤) :
    ∃ L : JacobianComplexLieModel R H p, L.IsComplexLie := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
