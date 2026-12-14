import CodexAIGCPetersSteenbrinkCh02KahlerCup
import CodexAIGCFieldPolarizationActualDuality

/-! The coefficient-field Lefschetz decomposition and its polarized
orthogonal summands in Example 2.10. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
open scoped BigOperators TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Ch04

variable (X : AnalyticManifold) [CompactSpace X.space]
  (K : Type) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

local instance (k : ℕ) : FiniteDimensional K (KahlerBetti X K k) := kahlerBetti_finite X K k

private def kahlerBettiCast {a b : ℕ} (h : a=b) : KahlerBetti X K a →ₗ[K] KahlerBetti X K b :=
  (eqToHom (congrArg (KahlerBetti X K) h)).hom

/-- Pull back the actual de Rham Hodge filtration through the Betti and
coefficient comparisons. -/
def kahlerFieldFiltration (k : ℕ) : DecreasingFiltration ℂ (ℂ ⊗[K] KahlerBetti X K k) :=
  (putativeHodgeFiltration X k).comap
    ((complexBettiToDeRham X k).hom.hom.comp (kahlerCoefficientComparison X K k))
    ((complexBettiToDeRham X k).toLinearEquiv.injective.comp (kahlerCoefficientComparison_bijective X K k).1)

def kahlerFieldHodge (metric : KahlerForm X) (k : ℕ) : FieldPureHodgeStructure K (KahlerBetti X K k) k where
  hodge := kahlerFieldFiltration X K k
  opposed := by sorry

variable (ωK : KahlerBetti X K 2)

/-- Iterated actual cup product with the lift of the Kähler class. -/
def lefschetzPower (k : ℕ) (r : ℕ) :
    KahlerBetti X K k →ₗ[K] KahlerBetti X K (k+2*r) :=
  match r with
  | 0 => kahlerBettiCast X K (by omega)
  | r+1 => (kahlerBettiCast X K (by omega)).comp
      ((LinearMap.flip (kahlerCup X K (k+2*r) 2) ωK).comp (lefschetzPower k r))

/-- The single Lefschetz step with the actual Tate coefficient line
retains the underlying cup product in the chosen generator. -/
def lefschetzTate (k : ℕ) : KahlerBetti X K k →ₗ[K]
    KahlerBetti X K (k+2) ⊗[K] TateComplexLattice.Carrier K (-1) :=
  (CoefficientTate.basisEquiv (-1) (RingHom.injective (algebraMap K ℂ))).symm.toLinearMap.comp
    (LinearMap.flip (kahlerCup X K k 2) ωK)

/-- The genuine primitive subspace, using the critical power of L. -/
def lefschetzPrimitive (k : ℕ) : Submodule K (KahlerBetti X K k) :=
  LinearMap.ker (lefschetzPower X K ωK k (X.dimension-k+1))

def lefschetzPrimitiveHodge (metric : KahlerForm X)
    (_ : kahlerCoefficientImage X K 2 ωK = complexKahlerClass X metric)
    (k : ℕ) (_ : k ≤ X.dimension) : FieldPureHodgeStructure K (lefschetzPrimitive X K ωK k) k where
  hodge := (kahlerFieldHodge X K metric k).hodge.comap
    ((lefschetzPrimitive X K ωK k).subtype.baseChange ℂ)
    (Coefficient.baseChange_injective _ Subtype.val_injective)
  opposed := by sorry

/-- These are precisely the nonnegative exponents for which the
primitive source has degree between zero and the complex dimension. -/
abbrev LefschetzIndex (m : ℕ) := {r : Fin (m/2+1) // m-X.dimension ≤ r.val}

private def sourceDegree {m : ℕ} (r : LefschetzIndex X m) : ℕ := m-2*r.val.val

omit [CompactSpace X.space] in
private theorem lefschetz_degree {m : ℕ} (r : LefschetzIndex X m) :
    sourceDegree X r + 2*r.val.val=m := by
  have hr := r.val.isLt
  unfold sourceDegree
  omega

def lefschetzSummand (m : ℕ) (r : LefschetzIndex X m) :
    lefschetzPrimitive X K ωK (sourceDegree X r) →ₗ[K] KahlerBetti X K m :=
  (kahlerBettiCast X K (lefschetz_degree X r)).comp
    ((lefschetzPower X K ωK (sourceDegree X r) r.val.val).comp
      (lefschetzPrimitive X K ωK (sourceDegree X r)).subtype)

/-- The Hard Lefschetz power with its indicated source and target. -/
theorem hardLefschetzOverField (metric : KahlerForm X)
    (hω : kahlerCoefficientImage X K 2 ωK = complexKahlerClass X metric)
    (k : ℕ) (hk : k ≤ X.dimension) :
    Function.Bijective ((kahlerBettiCast X K (show k+2*(X.dimension-k)=2*X.dimension-k by omega)).comp
      (lefschetzPower X K ωK k (X.dimension-k))) := by
  sorry

/-- Each summand has the filtration obtained by the indicated Tate
shift of the filtration induced on the primitive subspace. -/
theorem lefschetzHodgeDecomposition (metric : KahlerForm X)
    (hω : kahlerCoefficientImage X K 2 ωK = complexKahlerClass X metric)
    (m : ℕ) (hm : m ≤ 2*X.dimension) :
    DirectSum.IsInternal (fun r => LinearMap.range (lefschetzSummand X K ωK m r)) ∧
    (∀ r : LefschetzIndex X m, Function.Injective (lefschetzSummand X K ωK m r)) ∧
    ∀ p : ℤ, (kahlerFieldFiltration X K m).step p = ⨆ r : LefschetzIndex X m,
      (((kahlerFieldFiltration X K (sourceDegree X r)).step (p-(r.val.val : ℤ))).comap
        ((lefschetzPrimitive X K ωK (sourceDegree X r)).subtype.baseChange ℂ)).map
        ((lefschetzSummand X K ωK m r).baseChange ℂ) := by
  sorry

omit [CompactSpace X.space] in
private theorem sourceDegree_le_dim {m : ℕ} (r : LefschetzIndex X m) : sourceDegree X r ≤ X.dimension := by
  have hr := r.property
  unfold sourceDegree
  omega

private def primitivePairing (k : ℕ) (hk : k ≤ X.dimension)
    (a b : lefschetzPrimitive X K ωK k) : K :=
  kahlerTrace X K (kahlerBettiCast X K (show k+k+2*(X.dimension-k)=2*X.dimension by omega)
    (lefschetzPower X K ωK (k+k) (X.dimension-k) (kahlerCup X K k k a.val b.val)))

/-- Example 2.10. The scalar form uses the complex-oriented trace in
ordinary coefficients, or equivalently the trace after matching the
Tate generators in every factor. It includes the sign on each layer. -/
theorem example_2_10_field (metric : KahlerForm X)
    (hω : kahlerCoefficientImage X K 2 ωK = complexKahlerClass X metric)
    (m : ℕ) (hm : m ≤ 2*X.dimension) :
    ∃ Q : FieldPolarization (kahlerFieldHodge X K metric m),
      ∀ (a b : ∀ r : LefschetzIndex X m, lefschetzPrimitive X K ωK (sourceDegree X r)),
        Q.form (∑ r, lefschetzSummand X K ωK m r (a r)) (∑ r, lefschetzSummand X K ωK m r (b r)) =
          (-1 : K) ^ (m*(m-1)/2) * ∑ r : LefschetzIndex X m,
            (-1 : K) ^ r.val.val *
              primitivePairing X K ωK _ (sourceDegree_le_dim X r) (a r) (b r) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
