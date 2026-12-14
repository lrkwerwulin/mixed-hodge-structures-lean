import CodexAIGCLogarithmicDiagonalLocalCycle
import CodexAIGCKoszulDiagonalNormalValue

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology
open TopologicalSpace

namespace CodexAIGC.KoszulDiagonalLocalGenerators

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicTopWeightSplit
  AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicFactorDerivative KoszulBranchDlogNormalization
  LogarithmicZeroNormalDeterminant

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

def branchIndex {m : ℕ} (K : ↥(faces c m)) (i : Fin m) : Fin c.branches := by
  have hi : normals c K i ∈ coordinateSet (normals c K) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [coordinateSet_normals] at hi
  exact ⟨(normals c K i).val, (Finset.mem_filter.mp (face_subset c K hi)).2⟩

theorem branchIndex_castLE {m : ℕ} (K : ↥(faces c m)) :
    (fun i => Fin.castLE c.branches_le (branchIndex c K i)) = normals c K :=
  funext (fun _ => Fin.ext rfl)

private theorem cast_sum {d p q : ℕ} {ι : Type} [Fintype ι]
    (h : p = q) (a : ι → Form d p) :
    cast (congrArg (Form d) h) (∑ i, a i) =
      ∑ i, cast (congrArg (Form d) h) (a i) := by
  subst q
  rfl

private theorem cast_add {d p q : ℕ} (h : p = q) (a b : Form d p) :
    cast (congrArg (Form d) h) (a+b) =
      cast (congrArg (Form d) h) a + cast (congrArg (Form d) h) b := by
  subst q
  rfl

/-- The same enumeration identifies every term of the constant normal sum
with its actual branch Phi section and its exact inverse-period normalization. -/
theorem sum_value (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (m : ℕ) (k : ↥(faces c m) → Alt X 0) (z : Coordinates X)
    (hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart) :
    cast (congrArg (Form X.dimension) (Nat.zero_add m))
        (LogarithmicNormalExpansion.sum (normals c) (fun K _ => k K) z) =
      ∑ K : ↥(faces c m), (MixedHodge.TateComplexLattice.periodBase ^ (m : ℤ) * scalar (k K)) •
        (koszulPhiValue D m m W (fun _ => 1)
          (fun i => branchClass D c W hW (branchIndex c K i))).val.val c.chart z := by
  rw [LogarithmicNormalExpansion.sum, cast_sum (Nat.zero_add m)]
  apply Finset.sum_congr rfl
  intro K _
  simpa only [branchIndex_castLE] using
    KoszulDiagonalNormalValue.normal_value D c W hW m m (branchIndex c K) (k K) z hz

/-- Every actual diagonal quotient-cycle representative is locally a
complex linear combination of the specified branch Phi sections modulo
an original lower-weight expression. No cohomological isomorphism is assumed. -/
theorem local_generators {m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (a : LogarithmicForm D V (0+(m+1)))
    (ha : LogWeightMembership D V (0+(m+1)) ((m+1 : ℕ) : ℤ) a)
    (hd : LogWeightMembership D V ((0+(m+1))+1) (m : ℤ)
      (logFormDerivative D V _ a)) :
    ∃ (U : Opens X.space), x ∈ U ∧ U ≤ V ∧
      ∃ (hU : (U : Set X.space) ⊆ c.chart.val.source)
        (l : LocalLogExpression c U (0+(m+1)) m)
        (k : ↥(faces c (m+1)) → Alt X 0),
        (∀ K, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K → k K = 0) ∧
        ∀ z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart,
          cast (congrArg (Form X.dimension) (Nat.zero_add (m+1))) (a.val.val c.chart z) =
            cast (congrArg (Form X.dimension) (Nat.zero_add (m+1))) (l.evaluate z) +
              ∑ K : ↥(faces c (m+1)),
                (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) * scalar (k K)) •
                  (koszulPhiValue D (m+1) (m+1) U (fun _ => 1)
                    (fun i => branchClass D c U hU (branchIndex c K i))).val.val c.chart z := by
  obtain ⟨U,hxU,hUV,hU,l,k,hk,hmodel⟩ :=
    LogarithmicDiagonalLocalCycle.decompose c V hx a ha hd
  refine ⟨U,hxU,hUV,hU,l,k,hk,?_⟩
  intro z hz
  rw [hmodel z hz, cast_add (Nat.zero_add (m+1)), sum_value c U hU (m+1) k z hz]

end CodexAIGC.KoszulDiagonalLocalGenerators

#print axioms CodexAIGC.KoszulDiagonalLocalGenerators.sum_value
#print axioms CodexAIGC.KoszulDiagonalLocalGenerators.local_generators
