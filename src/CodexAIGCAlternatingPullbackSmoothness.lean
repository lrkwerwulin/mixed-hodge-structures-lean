import CodexAIGCUpstreamAlternatizationCompat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Smoothness of pullback on continuous alternating maps. The factorial
identity follows the actual operator decomposition in mathlib PR43234's
head CPolynomial.lean; composing smooth linear and multilinear maps avoids
the post-pin CPolynomial composition API. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

theorem ContinuousAlternatingMap.contDiff_factorial_compContinuousLinearMapCLM (n : ℕ∞ω) :
    ContDiff 𝕜 n ((Fintype.card ι).factorial •
      ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  classical
  let A : ContinuousMultilinearMap 𝕜 (fun _ : ι => E) G →L[𝕜] (E [⋀^ι]→L[𝕜] G) :=
    ContinuousMultilinearMap.alternatizationL
  let B : ContinuousMultilinearMap 𝕜 (fun _ : ι => (E →L[𝕜] F))
      ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F) G) →L[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ : ι => E) G) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear _ _ _ _
  let C : (F [⋀^ι]→L[𝕜] G) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι => F) G :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜
  let P := ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
    (ContinuousMultilinearMap 𝕜 (fun _ : ι => E) G) (E [⋀^ι]→L[𝕜] G) A
  let Q := (ContinuousLinearMap.compL 𝕜 (F [⋀^ι]→L[𝕜] G)
    (ContinuousMultilinearMap 𝕜 (fun _ : ι => F) G)
    (ContinuousMultilinearMap 𝕜 (fun _ : ι => E) G)).flip C
  have hB : ContDiff 𝕜 n (fun f : ι → (E →L[𝕜] F) => B f) := by
    exact (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      𝕜 (fun _ : ι => E) (fun _ : ι => F) G).contDiff
  have hQ : ContDiff 𝕜 n (fun b :
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F) G) →L[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ : ι => E) G => Q b) := by
    exact contDiff_id.clm_comp contDiff_const
  have hP : ContDiff 𝕜 n (fun b : (F [⋀^ι]→L[𝕜] G) →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : ι => E) G => P b) := by
    exact contDiff_const.clm_comp contDiff_id
  have he : ((Fintype.card ι).factorial • ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) =
      P ∘ Q ∘ (fun f => B (fun _ => f)) := by
    ext f m : 2
    simp only [Pi.smul_apply, _root_.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ← ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap]
    rfl
  rw [he]
  exact hP.comp
    (hQ.comp
      (hB.comp (ContinuousLinearMap.pi
        (fun _ : ι => ContinuousLinearMap.id 𝕜 (E →L[𝕜] F))).contDiff))

theorem ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM [CharZero 𝕜] (n : ℕ∞ω) :
    ContDiff 𝕜 n (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) := by
  have he : (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G)) =
      ((Fintype.card ι).factorial : 𝕜)⁻¹ •
        ((Fintype.card ι).factorial • ContinuousAlternatingMap.compContinuousLinearMapCLM) := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀, one_smul]
    simp [Nat.factorial_ne_zero]
  rw [he]
  exact (ContinuousAlternatingMap.contDiff_factorial_compContinuousLinearMapCLM
    (𝕜 := 𝕜) (E := E) (F := F) (G := G) (ι := ι) n).const_smul
      (((Fintype.card ι).factorial : 𝕜)⁻¹)
