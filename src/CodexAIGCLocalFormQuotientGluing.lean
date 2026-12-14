import CodexAIGCLocalFormRestriction
import CodexAIGCLocalSmoothFormGluing

/-! Unique open-cover gluing for genuine quotient classes of smooth
forms. Representatives are selected only for the construction, and
overlap equality is derived from equality of their restricted classes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open Set
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance gluingDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cover_subset {ι : Type*} {U : Set E} (V : ι → Set E)
    (hcover : U = ⋃ i, V i) (i : ι) : V i ⊆ U := by
  intro x hx
  rw [hcover]
  exact mem_iUnion.mpr ⟨i,hx⟩

theorem existsUnique_formOn_gluing {ι : Type*} {U : Set E}
    (V : ι → Set E) (hV : ∀ i, IsOpen (V i)) (hcover : U = ⋃ i, V i)
    (n : ℕ) (s : ∀ i, FormOn E (V i) n)
    (hcompat : ∀ i j,
      formRestriction (inter_subset_left : V i ∩ V j ⊆ V i) n (s i) =
      formRestriction (inter_subset_right : V i ∩ V j ⊆ V j) n (s j)) :
    ∃! q : FormOn E U n, ∀ i,
      formRestriction (cover_subset V hcover i) n q = s i := by
  classical
  let α (i : ι) : SmoothFormOnRaw E (V i) n := Quotient.out (s i)
  have hα (i : ι) : (Submodule.Quotient.mk (α i) : FormOn E (V i) n) = s i :=
    Quotient.out_eq _
  have hraw : ∀ i j, EqOn (α i : E → E [⋀^Fin n]→L[ℝ] ℝ) (α j) (V i ∩ V j) := by
    intro i j
    have h := hcompat i j
    rw [←hα i,←hα j,formRestriction_mk,formRestriction_mk] at h
    exact (class_eq_iff _ _).mp h
  obtain ⟨β,hβ⟩ := exists_smooth_raw_gluing V hV hcover n α hraw
  refine ⟨Submodule.Quotient.mk β, ?_, ?_⟩
  · intro i
    rw [formRestriction_mk,←hα i]
    exact (class_eq_iff _ _).mpr (hβ i)
  · intro q hq
    apply formOn_ext
    intro x hx
    have hx' := hx
    rw [hcover,mem_iUnion] at hx'
    obtain ⟨i,hxi⟩ := hx'
    have h := congrArg (evaluation n x hxi) (hq i)
    rw [evaluation_formRestriction] at h
    change evaluation n x hx q = β.val x
    exact h.trans ((congrArg (evaluation n x hxi) (hα i)).symm.trans (hβ i hxi).symm)

end CodexAIGC.MixedHodge.LocalDifferentialForms
