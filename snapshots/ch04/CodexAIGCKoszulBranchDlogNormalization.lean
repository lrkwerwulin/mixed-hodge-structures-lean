import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology TensorProduct

namespace CodexAIGC.KoszulBranchDlogNormalization

open MixedHodge.PetersSteenbrink.Ch04 HolomorphicCoordinateFunctions

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {x : X.space} (c : AdaptedChart D.component x)
  (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)

/-- The actual rationalized group-completion generator of a chart branch. -/
def branchClass (i : Fin c.branches) : DivisorialGroupRationalRaw D W :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
    (Algebra.GrothendieckGroup.of (DivisorialCoordinateOrders.branch c W hW i))

/-- On the punctured chart, the actual dlog comparison sends a branch
generator to dz_i/z_i. This is a coordinate identity, independent of any
global residue uniqueness statement. -/
theorem branch_chart (i : Fin c.branches) (z : Coordinates X)
    (hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart) :
    (dlogRationalRaw D W (branchClass D c W hW i)).val.val c.chart z =
      (z (Fin.castLE c.branches_le i))⁻¹ •
        ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1)
          (ContinuousLinearMap.proj (Fin.castLE c.branches_le i)) := by
  let j := Fin.castLE c.branches_le i
  let m := DivisorialCoordinateOrders.branch c W hW i
  change (Classical.choose (exists_dlogRationalRaw D W)
    ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Algebra.GrothendieckGroup.of m))).val.val c.chart z = _
  rw [(Classical.choose_spec (exists_dlogRationalRaw D W)).1, Rat.cast_one, one_smul]
  change (Classical.choose (exists_dlogGroupRaw D W)
    (Additive.ofMul (Algebra.GrothendieckGroup.of m))).val.val c.chart z = _
  rw [(Classical.choose_spec (exists_dlogGroupRaw D W)).1]
  change (DivisorialDlogCoordinates.raw (D := D) m.val (divisorInverse D W m)).val c.chart z = _
  rw [DivisorialDlogCoordinates.formula m.val (divisorInverse D W m) (fun _ => rfl) c.chart z hz]
  have hzW : z ∈ chartDomain X W c.chart :=
    ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  have hm : m.val = fromCoordinates c.chart W hW (fun w => w j)
      (fun w _ => (ContinuousLinearMap.proj j : Coordinates X →L[ℂ] ℂ).analyticAt w) := rfl
  have he : value c.chart W m.val =ᶠ[𝓝 z] (fun w : Coordinates X => w j) := by
    filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hzW] with w hw
    rw [value_from_coordinates c.chart W m.val w hw, hm, fromCoordinates_at,
      c.chart.val.right_inv hw.1]
  rw [DlogProductRule.congr he]
  change (z j)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates X) ℂ (0 : Fin 1)
      (fderiv ℂ (fun w : Coordinates X => w j) z) = _
  have hd : fderiv ℂ (fun w : Coordinates X => w j) z =
      (ContinuousLinearMap.proj j : Coordinates X →L[ℂ] ℂ) :=
    (ContinuousLinearMap.proj j : Coordinates X →L[ℂ] ℂ).fderiv
  rw [hd]

end CodexAIGC.KoszulBranchDlogNormalization

#print axioms CodexAIGC.KoszulBranchDlogNormalization.branch_chart
