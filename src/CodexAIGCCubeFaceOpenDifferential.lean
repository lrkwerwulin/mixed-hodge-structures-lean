import CodexAIGCExtendedSimplexCubeUpperPullback
import CodexAIGCCubeFaceDifferential
import CodexAIGCManifoldOpenInverseChartDerivative

/-! An actual affine face preimage, with its inherited open-manifold
structure, has the canonical face differential. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms

def cubeFaceOpenDomain {n : ℕ} (V : Opens (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (a : ℝ) : Opens (Fin n → ℝ) :=
  ⟨(fun x : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) a x) ⁻¹' V,
    V.isOpen.preimage (cubeFaceInsert_contDiff_general n i a).continuous⟩

def cubeFaceOpenMap {n : ℕ} (V : Opens (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (a : ℝ) : cubeFaceOpenDomain V i a → V :=
  fun x => ⟨i.insertNth (α := fun _ => ℝ) a x,x.2⟩

theorem cubeFaceOpenMap_contMDiff {n : ℕ} (V : Opens (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (a : ℝ) :
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) ∞ (cubeFaceOpenMap V i a) := by
  apply (ContMDiff.subtypeVal_comp_iff V _).mp
  exact (cubeFaceInsert_contDiff_general n i a).contMDiff.comp contMDiff_subtype_val

theorem cubeFaceOpenMap_mfderiv {n : ℕ} (V : Opens (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (a : ℝ) (x : cubeFaceOpenDomain V i a) :
    mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      (cubeFaceOpenMap V i a) x = cubeFaceDerivative n i := by
  have htarget := mfderiv_comp x
    ((contMDiff_subtype_val (I := 𝓘(ℝ,Fin (n+1) → ℝ)) (U := V) (n := ∞)).mdifferentiableAt (by simp))
    ((cubeFaceOpenMap_contMDiff V i a).mdifferentiableAt (by simp))
  have hsource := mfderiv_comp x
    ((cubeFaceInsert_contDiff_general n i a).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,Fin n → ℝ))
      (U := cubeFaceOpenDomain V i a) (n := ∞)).mdifferentiableAt (by simp))
  have he : (Subtype.val : V → (Fin (n+1) → ℝ)) ∘ cubeFaceOpenMap V i a =
      (fun y : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) a y) ∘ Subtype.val := rfl
  rw [he] at htarget
  rw [hsource] at htarget
  ext v
  have h := congrArg (fun L => L v) htarget
  simp only [mfderiv_eq_fderiv,
    (cubeFaceInsert_hasFDerivAt n i a (x : Fin n → ℝ)).fderiv] at h
  change cubeFaceDerivative n i
      (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) Subtype.val x v) =
    mfderiv 𝓘(ℝ,Fin (n+1) → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) Subtype.val
      (cubeFaceOpenMap V i a x)
      (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
        (cubeFaceOpenMap V i a) x v) at h
  rw [openSubtype_mfderiv_apply, openSubtype_mfderiv_apply] at h
  exact h.symm

theorem cubeFaceOpenMap_pullbackCoefficient {n : ℕ}
    (V : Opens (Fin (n+1) → ℝ)) (i : Fin (n+1)) (a : ℝ)
    (α : SmoothForm (M := V) 𝓘(ℝ,Fin (n+1) → ℝ) n)
    (x : cubeFaceOpenDomain V i a) :
    pullback 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      (cubeFaceOpenMap V i a) (cubeFaceOpenMap_contMDiff V i a) α x
      (fun k : Fin n => Pi.single k 1) =
      α (cubeFaceOpenMap V i a x) (i.removeNth (cubeCoordinateFrame n)) := by
  change α (cubeFaceOpenMap V i a x)
    (fun k => mfderiv _ _ (cubeFaceOpenMap V i a) x (Pi.single k 1)) = _
  rw [cubeFaceOpenMap_mfderiv]
  congr 1
  funext k
  exact cubeFaceDerivative_coordinate n i k


end CodexAIGC.MixedHodge.SmoothSingular
