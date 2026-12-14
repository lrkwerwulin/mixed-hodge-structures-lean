import CodexAIGCKoszulBranchDlogNormalization
import CodexAIGCKoszulGeneratorDerivative
import CodexAIGCLogarithmicWedgeDeterminant

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
open scoped BigOperators TensorProduct

namespace CodexAIGC.KoszulBranchPhiNormalization

open MixedHodge MixedHodge.PetersSteenbrink.Ch04 HolomorphicCoordinateFunctions
open KoszulBranchDlogNormalization

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {x : X.space} (c : AdaptedChart D.component x)
  (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)

/-- The original Koszul section formula on actual branch generators has
the normalized coordinate determinant, in every exterior degree. -/
theorem value_branch_chart (p q : ℕ) (b : Fin q → Fin c.branches)
    (z : Coordinates X)
    (hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart)
    (v : Fin q → Coordinates X) :
    (koszulPhiValue D p q W (fun _ => 1)
      (fun i => branchClass D c W hW (b i))).val.val c.chart z v =
      (TateComplexLattice.periodBase ^ (q : ℤ))⁻¹ *
        Matrix.det (fun i j : Fin q =>
          (z (Fin.castLE c.branches_le (b i)))⁻¹ * v j (Fin.castLE c.branches_le (b i))) := by
  have hzW : z ∈ chartDomain X W c.chart :=
    ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  unfold koszulPhiValue
  simp only [Finset.prod_const_one]
  change (TateComplexLattice.periodBase ^ (q : ℤ))⁻¹ *
      (logCoefficientMultiply D W q 1 (logarithmicWedgeMany D W q
        (fun i => dlogRationalRaw D W (branchClass D c W hW (b i))))).val.val c.chart z v = _
  rw [LogarithmicExteriorDerivative.coefficient_at D W 1 _ c.chart z hz,
    value_from_coordinates c.chart W 1 z hzW]
  change (TateComplexLattice.periodBase ^ (q : ℤ))⁻¹ *
      ((1 : ℂ) • (logarithmicWedgeMany D W q
        (fun i => dlogRationalRaw D W (branchClass D c W hW (b i)))).val.val c.chart z) v = _
  rw [one_smul,LogarithmicWedgeMap.many_apply D W q _ c.chart z hz v]
  apply congrArg (fun t : ℂ => (TateComplexLattice.periodBase ^ (q : ℤ))⁻¹ * t)
  apply congrArg Matrix.det
  funext i j
  change (dlogRationalRaw D W (branchClass D c W hW (b i))).val.val c.chart z
    (fun _ => v j) = _
  rw [branch_chart D c W hW (b i) z hz]
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- This identifies actual positive-degree generator images of the unique
native comparison chain map, without invoking a residue or quasi-iso admission. -/
theorem comparison_on_branch_generators (p q : ℕ) (hq : q+1 ≤ p)
    (b : Fin (q+1) → Fin c.branches) :
    ∃ a : LogarithmicForm D W (q+1),
      (∀ (z : Coordinates X)
        (hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart)
        (v : Fin (q+1) → Coordinates X),
        a.val.val c.chart z v =
          (TateComplexLattice.periodBase ^ ((q+1 : ℕ) : ℤ))⁻¹ *
            Matrix.det (fun i j : Fin (q+1) =>
              (z (Fin.castLE c.branches_le (b i)))⁻¹ * v j (Fin.castLE c.branches_le (b i)))) ∧
      (((Classical.choose (KoszulPhiChain.exists_comparison D p)).f (q+1)).hom.app (op W)).hom
        ((koszulModel D p).toKoszulTerms.pure (q+1) hq W (fun _ => 1)
          (fun i => branchClass D c W hW (b i))) =
        ((logSectionUnit D (q+1)).app (op W)).hom a := by
  refine ⟨koszulPhiValue D p (q+1) W (fun _ => 1)
    (fun i => branchClass D c W hW (b i)), ?_, ?_⟩
  · exact fun z hz v => value_branch_chart D c W hW p (q+1) b z hz v
  · exact (Classical.choose_spec (KoszulPhiChain.exists_comparison D p)).1
      (q+1) hq W (fun _ => 1) (fun i => branchClass D c W hW (b i))

end CodexAIGC.KoszulBranchPhiNormalization

#print axioms CodexAIGC.KoszulBranchPhiNormalization.value_branch_chart
#print axioms CodexAIGC.KoszulBranchPhiNormalization.comparison_on_branch_generators
