import CodexAIGCExtendedSimplexCubeTransport

/-! Actual native form pullbacks commute with cubical face restrictions
on their genuine preimage neighborhoods. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

theorem cubeFaceInsert_contDiff_general (n : ℕ) (i : Fin (n+1)) (a : ℝ) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ =>
      i.insertNth (α := fun _ => ℝ) a x) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Fin.insertNth_apply_same] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => a))
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [Fin.insertNth_apply_succAbove] using (contDiff_apply ℝ ℝ k)

def ExtendedSimplex.cubeExtension {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    s.cubeDomain → M := s.extension ∘ s.cubeParameterMap

theorem ExtendedSimplex.cubeExtension_contMDiff {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) :
    ContMDiff 𝓘(ℝ,Fin n → ℝ) I ∞ s.cubeExtension :=
  s.smooth.comp s.cubeParameterMap_contMDiff

def ExtendedSimplex.cubeLowerFaceMap {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1)) :
    (s.face i.succ).cubeDomain → s.cubeDomain :=
  fun x => ⟨i.insertNth 0 x,(s.cubeDomain_lowerFace i x).mpr x.2⟩

theorem ExtendedSimplex.cubeLowerFaceMap_contMDiff {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1)) :
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) ∞ (s.cubeLowerFaceMap i) := by
  apply (ContMDiff.subtypeVal_comp_iff s.cubeDomain _).mp
  exact (cubeFaceInsert_contDiff_general n i 0).contMDiff.comp contMDiff_subtype_val

theorem ExtendedSimplex.cubeLowerFace_extensionSquare {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1)) :
    s.cubeExtension ∘ s.cubeLowerFaceMap i = (s.face i.succ).cubeExtension := by
  funext x
  exact s.cubeExtension_lowerFace i x ((s.cubeDomain_lowerFace i x).mpr x.2)

theorem ExtendedSimplex.cubeLowerFace_pullback {n k : ℕ}
    [IsManifold I ∞ M] [I.Boundaryless]
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1))
    (α : SmoothForm (M := M) I k) :
    pullback 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      (s.cubeLowerFaceMap i) (s.cubeLowerFaceMap_contMDiff i)
      (pullback 𝓘(ℝ,Fin (n+1) → ℝ) I s.cubeExtension s.cubeExtension_contMDiff α) =
    pullback 𝓘(ℝ,Fin n → ℝ) I (s.face i.succ).cubeExtension
      (s.face i.succ).cubeExtension_contMDiff α := by
  rw [←pullback_comp]
  simp only [s.cubeLowerFace_extensionSquare i]

end CodexAIGC.MixedHodge.SmoothSingular
