import CodexAIGCProjectiveAnalyticSpace
import CodexAIGCVoisinCh03FubiniStudyCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set Topology

namespace CodexAIGC.FubiniStudyProjectiveAtlas

open ProjectiveAnalyticSpace ProjectiveLineCoordinates
open CodexAIGC.Voisin.Ch03

variable {n : ℕ}

/-- The two coordinate models use the same normalized homogeneous vector. -/
theorem transition_eq (i j : Fin (n + 1)) (z : Fin n → ℂ)
    (hz : representative i z j ≠ 0) : transition i j z = projectiveTransition i j z := by
  have h := affine_projectiveTransition i j z hz
  change representative j (projectiveTransition i j z) = (representative i z j)⁻¹ • representative i z at h
  funext a
  have hval := congrFun h (j.succAbove a)
  rw [representative_succAbove] at hval
  change projectiveTransition i j z a = (representative i z j)⁻¹ * representative i z (j.succAbove a)
    at hval
  change representative i z (j.succAbove a) / representative i z j = _
  rw [hval, div_eq_mul_inv, mul_comm]

/-- The normalized formula agrees as a germ with the actual atlas transition. -/
theorem rawTransition_germ (i j : Fin (n + 1)) {z : Fin n → ℂ}
    (hz : affineInclusion i z ∈ (rawChart j).source) :
    (fun w => rawChart j ((rawChart i).symm w)) =ᶠ[𝓝 z] projectiveTransition i j := by
  let U := (rawChart i).target ∩ (rawChart i).symm ⁻¹' (rawChart j).source
  have hU : IsOpen U := (rawChart i).isOpen_inter_preimage_symm (rawChart j).open_source
  have hzU : z ∈ U := by
    refine ⟨by simp, ?_⟩
    change (rawChart i).symm z ∈ (rawChart j).source
    rw [rawChart_symm_apply]
    exact hz
  filter_upwards [hU.mem_nhds hzU] with w hw
  have hw' : affineInclusion i w ∈ chartSource (K := ℂ) j := by
    have h := hw.2
    change (rawChart i).symm w ∈ (rawChart j).source at h
    simpa only [rawChart_symm_apply, rawChart_source] using h
  have hden := (affineInclusion_mem_source i j w).mp hw'
  rw [rawChart_symm_apply, rawChart_apply j _ hw']
  exact (transition_coordinates i j w hden).symm.trans (transition_eq i j w hden)

/-- The Fubini–Study forms agree on every overlap of the actual projective
coordinate charts used to build the Chapter 4 analytic manifold. -/
theorem coordinateForm_compatible (i j : Fin (n + 1)) {z : Fin n → ℂ}
    (hz : affineInclusion i z ∈ (rawChart j).source) :
    (coordinateFubiniStudy (rawChart j ((rawChart i).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => rawChart j ((rawChart i).symm w)) z) =
      coordinateFubiniStudy z := by
  have hz' : affineInclusion i z ∈ chartSource (K := ℂ) j := rawChart_source j ▸ hz
  have hn := (affineInclusion_mem_source i j z).mp hz'
  let h := rawTransition_germ i j hz
  rw [h.eq_of_nhds, h.fderiv_eq]
  exact coordinateFubiniStudy_compatible i j hn

end CodexAIGC.FubiniStudyProjectiveAtlas

#print axioms CodexAIGC.FubiniStudyProjectiveAtlas.transition_eq
#print axioms CodexAIGC.FubiniStudyProjectiveAtlas.coordinateForm_compatible
