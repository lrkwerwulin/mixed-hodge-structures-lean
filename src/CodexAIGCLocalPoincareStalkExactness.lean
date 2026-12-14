import CodexAIGCRealModuleSheafification
import CodexAIGCLocalPoincareNeighborhood
import CodexAIGCLocalDeRhamSheafComplex
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Positive-degree exactness on actual native form
sheaf stalks, derived from germs, neighborhood equality, and constructed
ball primitives. Stalk exactness is not an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def deRhamStalkDifferential (n : ℕ) (x : E) :
    (deRhamDegreePresheaf (E := E) n).stalk x ⟶
      (deRhamDegreePresheaf (E := E) (n + 1)).stalk x := by
  exact (TopCat.Presheaf.stalkFunctor (X := TopCat.of E) (ModuleCat ℝ) x).map
    (show deRhamDegreePresheaf (E := E) n ⟶ deRhamDegreePresheaf (E := E) (n + 1) from
      (formSheafDifferential (E := E) n).hom)
omit [FiniteDimensional ℝ E] in
lemma deRhamStalkDifferential_germ (n : ℕ) (U : Opens E) (x : E) (hx : x ∈ U)
    (α : FormOn E U n) :
    deRhamStalkDifferential n x ((deRhamDegreePresheaf (E := E) n).germ U x hx α) =
      (deRhamDegreePresheaf (E := E) (n + 1)).germ U x hx
        (exteriorDerivativeOn U.isOpen.uniqueDiffOn n α) := by
  have h := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of E) U x hx
    (show deRhamDegreePresheaf (E := E) n ⟶ deRhamDegreePresheaf (E := E) (n + 1) from
      (formSheafDifferential (E := E) n).hom) α
  change deRhamStalkDifferential n x ((deRhamDegreePresheaf (E := E) n).germ U x hx α) =
    (deRhamDegreePresheaf (E := E) (n + 1)).germ U x hx
      ((deRhamComplexOn U.isOpen).d n (n + 1) α) at h
  simp only [deRhamComplexOn_d] at h
  with_reducible_and_instances exact h
/-- Every genuinely closed positive-degree germ has a constructed primitive germ. -/
theorem deRhamStalk_closed_has_primitive (n : ℕ) (x : E)
    (a : (deRhamDegreePresheaf (E := E) (n + 1)).stalk x)
    (ha : deRhamStalkDifferential (n + 1) x a = 0) :
    ∃ b : (deRhamDegreePresheaf (E := E) n).stalk x,
      deRhamStalkDifferential n x b = a := by
  obtain ⟨U, hxU, α, hα⟩ := (deRhamDegreePresheaf (E := E) (n + 1)).exists_germ_eq a
  have hγ : (deRhamDegreePresheaf (E := E) (n + 1 + 1)).germ U x hxU
      (exteriorDerivativeOn U.isOpen.uniqueDiffOn (n + 1) α) =
      (deRhamDegreePresheaf (E := E) (n + 1 + 1)).germ U x hxU 0 := by
    rw [← deRhamStalkDifferential_germ, hα, ha, map_zero]
  obtain ⟨W, hxW, iWU, jWU, heq⟩ :=
    (deRhamDegreePresheaf (E := E) (n + 1 + 1)).germ_eq x hxU hxU _ _ hγ
  let αW := formRestriction iWU.le (n + 1) α
  have hW : exteriorDerivativeOn W.isOpen.uniqueDiffOn (n + 1) αW = 0 := by
    rw [closedZeroExteriorDerivativeOn_formRestriction W.isOpen U.isOpen iWU.le]
    simpa only [deRhamDegreePresheaf_map_apply, map_zero] using heq
  obtain ⟨V, hxV, iVW, β, hβ⟩ := closedForm_locally_exact W x hxW n αW hW
  refine ⟨(deRhamDegreePresheaf (E := E) n).germ V x hxV β, ?_⟩
  rw [deRhamStalkDifferential_germ, hβ]
  calc
    (deRhamDegreePresheaf (E := E) (n + 1)).germ V x hxV
        (formRestriction iVW.le (n + 1) αW) =
        (deRhamDegreePresheaf (E := E) (n + 1)).germ W x hxW αW := by
      rw [← deRhamDegreePresheaf_map_apply]
      exact (deRhamDegreePresheaf (E := E) (n + 1)).germ_res_apply iVW x hxV αW
    _ = (deRhamDegreePresheaf (E := E) (n + 1)).germ U x hxU α := by
      change (deRhamDegreePresheaf (E := E) (n + 1)).germ W x hxW
        (formRestriction iWU.le (n + 1) α) = _
      rw [← deRhamDegreePresheaf_map_apply]
      exact (deRhamDegreePresheaf (E := E) (n + 1)).germ_res_apply iWU x hxW α
    _ = a := hα

omit [FiniteDimensional ℝ E] in
lemma deRhamStalkDifferential_squared_apply (n : ℕ) (x : E)
    (b : (deRhamDegreePresheaf (E := E) n).stalk x) :
    deRhamStalkDifferential (n + 1) x (deRhamStalkDifferential n x b) = 0 := by
  obtain ⟨U, hxU, β, hβ⟩ := (deRhamDegreePresheaf (E := E) n).exists_germ_eq b
  rw [← hβ, deRhamStalkDifferential_germ, deRhamStalkDifferential_germ]
  have hz := congrArg (fun L => L β) (exteriorDerivativeOn_comp U.isOpen n)
  change exteriorDerivativeOn U.isOpen.uniqueDiffOn (n + 1)
      (exteriorDerivativeOn U.isOpen.uniqueDiffOn n β) = 0 at hz
  rw [hz, map_zero]

/-- Exactness is actual range=kernel for the native stalk differential. -/
theorem deRhamStalk_positive_exact (n : ℕ) (x : E) :
    LinearMap.range (deRhamStalkDifferential n x).hom =
      LinearMap.ker (deRhamStalkDifferential (n + 1) x).hom := by
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    exact deRhamStalkDifferential_squared_apply n x b
  · intro a ha
    exact deRhamStalk_closed_has_primitive n x a ha

end CodexAIGC.MixedHodge.LocalDifferentialForms





