import CodexAIGCKahlerGivenHermitianPrimitiveExample

/-! The actual unitary action on the actual complexified exterior algebra
of a given Hermitian covector space. Unitary transformations preserve the
given real metric and complex structure; their action is exterior functoriality,
not a supplied representation with equivariance already assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open KahlerCovectorOperators RealComplexification
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

def isUnitaryCovectorAutomorphism (h : GivenHermitianJ W) (U : W ≃ₗ[ℝ] W) : Prop :=
  (∀ x y, h.metric (U x) (U y)=h.metric x y) ∧
    (∀ x, U (h.complexStructure x)=h.complexStructure (U x))

def unitaryExteriorAction (U : W ≃ₗ[ℝ] W) :
    ExteriorAlgebra ℂ (Carrier W) →ₗ[ℂ] ExteriorAlgebra ℂ (Carrier W) :=
  (ExteriorAlgebra.map (U.toLinearMap.baseChange ℂ)).toLinearMap

def pureTotalCovectors (h : GivenHermitianJ W) (p q : ℕ) :
    Submodule ℂ (ExteriorAlgebra ℂ (Carrier W)) :=
  (h.exteriorType (p+q) (p : ℤ) (q : ℤ)).map (⋀[ℂ]^(p+q) (Carrier W)).subtype

def primitivePureCovectors (h : GivenHermitianJ W) (p q : ℕ) :
    Submodule ℂ (ExteriorAlgebra ℂ (Carrier W)) :=
  pureTotalCovectors h p q ⊓ LinearMap.ker (complexFrameLowering h.pairedFrame)

/-- Lemma 1.7: all genuine unitary transformations act on each actual
type, and commute with actual wedge multiplication by the Kahler form. -/
def statement_1_7 (h : GivenHermitianJ W) : Prop :=
  ∀ U : W ≃ₗ[ℝ] W, isUnitaryCovectorAutomorphism h U →
    (∀ p q : ℕ,
      (pureTotalCovectors h p q).map (unitaryExteriorAction U)=pureTotalCovectors h p q) ∧
    (∀ α : ExteriorAlgebra ℂ (Carrier W),
      unitaryExteriorAction U (complexFrameKahlerForm h.pairedFrame * α)=
        complexFrameKahlerForm h.pairedFrame * unitaryExteriorAction U α)

/-- Lemma 1.32 with its necessary nonzero range made explicit. For
p+q greater than the complex dimension, the primitive space is zero
and cannot be called irreducible. In the stated range there are no
nontrivial invariant complex subspaces of the original primitive space. -/
def statement_1_32_corrected (h : GivenHermitianJ W) (p q : ℕ) : Prop :=
  p+q≤h.dimension →
    primitivePureCovectors h p q≠⊥ ∧
    (∀ U : W ≃ₗ[ℝ] W, isUnitaryCovectorAutomorphism h U →
      (primitivePureCovectors h p q).map (unitaryExteriorAction U)=primitivePureCovectors h p q) ∧
    (∀ P : Submodule ℂ (ExteriorAlgebra ℂ (Carrier W)),
      P≤primitivePureCovectors h p q →
      (∀ U : W ≃ₗ[ℝ] W, isUnitaryCovectorAutomorphism h U →
        P.map (unitaryExteriorAction U)≤P) →
      P=⊥ ∨ P=primitivePureCovectors h p q)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
