import CodexAIGCPetersSteenbrinkCh03Complete

/-! Intermediate assertions for 3.29. The real span is taken inside
the actual complexification, in fixed finite-dimensional coordinates.+An injective map of the lattice alone would not establish discreteness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Jacobian
open CategoryTheory Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable (H : MHSCat.{0} R) (p : ℤ)

abbrev AmbientCoordinates := Fin (Module.finrank ℂ (ℂ ⊗[R] H.carrier)) → ℂ

def ambientCoordinates : (ℂ ⊗[R] H.carrier) ≃ₗ[ℂ] AmbientCoordinates R H := by
  letI := H.finite
  exact (Module.finBasis ℂ (ℂ ⊗[R] H.carrier)).equivFun

def realSpan : Submodule ℝ (AmbientCoordinates R H) :=
  Submodule.span ℝ (Set.range (fun x : H.carrier =>
    ambientCoordinates R H ((1 : ℂ) ⊗ₜ[R] x)))

def ambientLattice : AddSubgroup (AmbientCoordinates R H) :=
  (integralLattice R H).map (ambientCoordinates R H).toLinearMap.toAddMonoidHom

def realLattice : AddSubgroup (realSpan R H) :=
  (ambientLattice R H).comap (realSpan R H).subtype.toAddMonoidHom

def realProjection : realSpan R H →ₗ[ℝ] JacobianCoordinates R H p :=
  ((jacobianVectorProjection R H p).comp
    (ambientCoordinates R H).symm.toLinearMap).restrictScalars ℝ |>.comp (realSpan R H).subtype

theorem p3_29_hodge_conjugate_disjoint
    (hw : H.hodge.weight.step (2*p-1) = ⊤) :
    Disjoint (H.hodge.fieldHodge.hodge.step p)
      (FieldComplexification.conjSubmodule (H.hodge.fieldHodge.hodge.step p)) := by sorry

/-- This is the real-vector-space assertion missing between the
intersection calculation and the discreteness claim in the text. -/
theorem p3_29_real_projection_injective
    (hw : H.hodge.weight.step (2*p-1) = ⊤) :
    Function.Injective (realProjection R H p) := by sorry

theorem p3_29_real_projection_closedEmbedding
    (hw : H.hodge.weight.step (2*p-1) = ⊤) :
    IsClosedEmbedding (realProjection R H p) := by sorry

theorem p3_29_real_lattice (hR : IntegralCoeff R) [Module.Free R H.carrier] :
    DiscreteTopology (realLattice R H) ∧
      IsClosed ((realLattice R H : AddSubgroup _) : Set (realSpan R H)) := by sorry

theorem p3_29_projected_lattice :
    (realLattice R H).map (realProjection R H p).toAddMonoidHom =
      projectedJacobianLattice R H p := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Jacobian
