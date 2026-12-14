import CodexAIGCLocalSmoothDifferentialForms

/-! Actual smooth coordinate-domain forms glue over open covers.
Only agreement on overlaps is assumed; no global smooth representative
or gluing operator is part of the input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open Set Filter Topology
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_smooth_raw_gluing {ι : Type*} {U : Set E}
    (V : ι → Set E) (hV : ∀ i, IsOpen (V i)) (hcover : U = ⋃ i, V i)
    (n : ℕ) (α : ∀ i, SmoothFormOnRaw E (V i) n)
    (hcompat : ∀ i j, EqOn (α i : E → E [⋀^Fin n]→L[ℝ] ℝ) (α j) (V i ∩ V j)) :
    ∃ β : SmoothFormOnRaw E U n,
      ∀ i, EqOn (β : E → E [⋀^Fin n]→L[ℝ] ℝ) (α i) (V i) := by
  classical
  have hex : ∀ x ∈ U, ∃ i, x ∈ V i := by
    intro x hx
    rw [hcover, mem_iUnion] at hx
    exact hx
  let j (x : E) (hx : x ∈ U) : ι := Classical.choose (hex x hx)
  have hj (x : E) (hx : x ∈ U) : x ∈ V (j x hx) := Classical.choose_spec (hex x hx)
  let f (x : E) : E [⋀^Fin n]→L[ℝ] ℝ := if hx : x ∈ U then α (j x hx) x else 0
  have hlocal : ∀ i, EqOn f (α i) (V i) := by
    intro i x hxi
    have hu : x ∈ U := by rw [hcover]; exact mem_iUnion.mpr ⟨i,hxi⟩
    dsimp only [f]
    rw [dif_pos hu]
    exact hcompat (j x hu) i ⟨hj x hu,hxi⟩
  have hf : ContDiffOn ℝ ∞ f U := by
    intro x hx
    obtain ⟨i,hxi⟩ := hex x hx
    have hat : ContDiffAt ℝ ∞ (α i : E → E [⋀^Fin n]→L[ℝ] ℝ) x :=
      ((rawForm_contDiffOn (α i)) x hxi).contDiffAt ((hV i).mem_nhds hxi)
    have hevent : f =ᶠ[𝓝 x] (α i : E → E [⋀^Fin n]→L[ℝ] ℝ) :=
      Filter.mem_of_superset ((hV i).mem_nhds hxi) (fun y hy => hlocal i hy)
    exact (hat.congr_of_eventuallyEq hevent).contDiffWithinAt
  exact ⟨⟨f,hf⟩,hlocal⟩

theorem raw_gluing_unique_eqOn {ι : Type*} {U : Set E}
    (V : ι → Set E) (hcover : U = ⋃ i, V i) (n : ℕ)
    (α : ∀ i, SmoothFormOnRaw E (V i) n) (β γ : SmoothFormOnRaw E U n)
    (hβ : ∀ i, EqOn (β : E → E [⋀^Fin n]→L[ℝ] ℝ) (α i) (V i))
    (hγ : ∀ i, EqOn (γ : E → E [⋀^Fin n]→L[ℝ] ℝ) (α i) (V i)) :
    EqOn (β : E → E [⋀^Fin n]→L[ℝ] ℝ) γ U := by
  intro x hx
  rw [hcover, mem_iUnion] at hx
  obtain ⟨i,hxi⟩ := hx
  exact (hβ i hxi).trans (hγ i hxi).symm

end CodexAIGC.MixedHodge.LocalDifferentialForms
