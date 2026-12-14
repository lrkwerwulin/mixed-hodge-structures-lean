import CodexAIGCCubeFaceOpenDifferential

/-! Affine face maps on any actual open subdomain have canonical
face derivatives; membership in the target is genuine geometric data. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms

def cubeFaceMapOn {n : ℕ} (U : Opens (Fin n → ℝ)) (V : Opens (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (a : ℝ) (h : ∀ x : U, i.insertNth (α := fun _ => ℝ) a x ∈ V) : U → V :=
  fun x => ⟨i.insertNth (α := fun _ => ℝ) a x,h x⟩

theorem cubeFaceMapOn_contMDiff {n : ℕ} (U : Opens (Fin n → ℝ)) (V : Opens (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (a : ℝ) (h : ∀ x : U, i.insertNth (α := fun _ => ℝ) a x ∈ V) :
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) ∞ (cubeFaceMapOn U V i a h) := by
  apply (ContMDiff.subtypeVal_comp_iff V _).mp
  exact (cubeFaceInsert_contDiff_general n i a).contMDiff.comp contMDiff_subtype_val
theorem cubeFaceMapOn_mfderiv {n : ℕ} (U : Opens (Fin n → ℝ)) (V : Opens (Fin (n+1) → ℝ))
    (i : Fin (n+1)) (a : ℝ) (h : ∀ x : U, i.insertNth (α := fun _ => ℝ) a x ∈ V) (x : U) :
    mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      (cubeFaceMapOn U V i a h) x = cubeFaceDerivative n i := by
  have htarget := mfderiv_comp x
    ((contMDiff_subtype_val (I := 𝓘(ℝ,Fin (n+1) → ℝ)) (U := V) (n := ∞)).mdifferentiableAt (by simp))
    ((cubeFaceMapOn_contMDiff U V i a h).mdifferentiableAt (by simp))
  have hsource := mfderiv_comp x
    ((cubeFaceInsert_contDiff_general n i a).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,Fin n → ℝ))
      (U := U) (n := ∞)).mdifferentiableAt (by simp))
  have he : (Subtype.val : V → (Fin (n+1) → ℝ)) ∘ cubeFaceMapOn U V i a h =
      (fun y : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) a y) ∘ Subtype.val := rfl
  rw [he] at htarget
  rw [hsource] at htarget
  ext v
  have hv := congrArg (fun L => L v) htarget
  simp only [mfderiv_eq_fderiv,
    (cubeFaceInsert_hasFDerivAt n i a (x : Fin n → ℝ)).fderiv] at hv
  change cubeFaceDerivative n i
      (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) Subtype.val x v) =
    mfderiv 𝓘(ℝ,Fin (n+1) → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) Subtype.val
      (cubeFaceMapOn U V i a h x)
      (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
        (cubeFaceMapOn U V i a h) x v) at hv
  rw [openSubtype_mfderiv_apply, openSubtype_mfderiv_apply] at hv
  exact hv.symm

theorem cubeFaceMapOn_pullbackCoefficient {n : ℕ}
    (U : Opens (Fin n → ℝ)) (V : Opens (Fin (n+1) → ℝ)) (i : Fin (n+1)) (a : ℝ) (h : ∀ x : U, i.insertNth (α := fun _ => ℝ) a x ∈ V)
    (α : SmoothForm (M := V) 𝓘(ℝ,Fin (n+1) → ℝ) n)
    (x : U) :
    pullback 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      (cubeFaceMapOn U V i a h) (cubeFaceMapOn_contMDiff U V i a h) α x
      (fun k : Fin n => Pi.single k 1) =
      α (cubeFaceMapOn U V i a h x) (i.removeNth (cubeCoordinateFrame n)) := by
  change α (cubeFaceMapOn U V i a h x)
    (fun k => mfderiv _ _ (cubeFaceMapOn U V i a h) x (Pi.single k 1)) = _
  rw [cubeFaceMapOn_mfderiv]
  congr 1
  funext k
  exact cubeFaceDerivative_coordinate n i k


end CodexAIGC.MixedHodge.SmoothSingular



