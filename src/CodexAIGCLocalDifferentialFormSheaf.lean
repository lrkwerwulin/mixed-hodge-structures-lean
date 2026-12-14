import CodexAIGCLocalFormQuotientGluing
import CodexAIGCLocalDeRhamPresheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! The actual degreewise ModuleCat-valued differential-form presheaf
satisfies mathlib's native sheaf condition, using quotient-class gluing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def deRhamDegreePresheaf (n : ℕ) : TopCat.Presheaf (ModuleCat.{u} ℝ) (TopCat.of E) :=
  deRhamPresheaf (E := E) ⋙ HomologicalComplex.eval (ModuleCat.{u} ℝ) (ComplexShape.up ℕ) n

theorem deRhamDegreePresheaf_map_apply (n : ℕ) {U V : Opens E}
    (f : U ⟶ V) (q : FormOn E V n) :
    (deRhamDegreePresheaf (E := E) n).map f.op q = formRestriction f.le n q := by
  change pullbackOn U.isOpen.uniqueDiffOn id contDiffOn_id
    (fun _ hx => f.le hx) n q = _
  rw [←formRestriction_eq_pullbackOn U.isOpen.uniqueDiffOn f.le n]

theorem deRhamDegreePresheaf_isSheaf (n : ℕ) :
    (deRhamDegreePresheaf (E := E) n).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hcompat
  have h : ∀ i j,
      formRestriction (Set.inter_subset_left : (U i : Set E) ∩ U j ⊆ U i) n (sf i) =
      formRestriction (Set.inter_subset_right : (U i : Set E) ∩ U j ⊆ U j) n (sf j) := by
    intro i j
    have hij := hcompat i j
    simp only [deRhamDegreePresheaf_map_apply] at hij
    change formRestriction (Set.inter_subset_left : (U i : Set E) ∩ U j ⊆ U i) n (sf i) =
      formRestriction (Set.inter_subset_right : (U i : Set E) ∩ U j ⊆ U j) n (sf j) at hij
    exact hij
  have hg := existsUnique_formOn_gluing (fun i => (U i : Set E))
    (fun i => (U i).isOpen) (Opens.coe_iSup U) n sf h
  change ∃! q : FormOn E ((iSup U : Opens E) : Set E) n,
    ∀ i, (deRhamDegreePresheaf (E := E) n).map (Opens.leSupr U i).op q = sf i
  simpa only [deRhamDegreePresheaf_map_apply] using hg

def differentialFormSheaf (n : ℕ) : TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of E) :=
  ⟨deRhamDegreePresheaf n,deRhamDegreePresheaf_isSheaf n⟩

end CodexAIGC.MixedHodge.LocalDifferentialForms
