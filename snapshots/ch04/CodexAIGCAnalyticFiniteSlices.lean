import CodexAIGCAnalyticSliceReduction
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace CodexAIGC.ComplexAnalysis

def finSplitAt {n : ℕ} (i : Fin (n+1)) :
    (ℂ × (Fin n → ℂ)) ≃L[ℂ] (Fin (n+1) → ℂ) :=
  (Fin.consEquivL ℂ (fun _ : Fin (n+1) => ℂ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin (n+1) => ℂ) (Equiv.swap 0 i))

private theorem finSplitAt_apply_swap {n : ℕ} (i k : Fin (n+1)) (z : ℂ) (w : Fin n → ℂ) :
    finSplitAt i (z, w) (Equiv.swap 0 i k) = Fin.cons (α := fun _ : Fin (n+1) => ℂ) z w k := by
  change Equiv.piCongrLeft (fun _ : Fin (n+1) => ℂ) (Equiv.swap 0 i)
    (Fin.cons (α := fun _ : Fin (n+1) => ℂ) z w) (Equiv.swap 0 i k) = _
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

private theorem finSplitAt_symm_fst {n : ℕ} (i : Fin (n+1)) (z : Fin (n+1) → ℂ) :
    ((finSplitAt i).symm z).1 = z i := by
  let w := (finSplitAt i).symm z
  have hw : finSplitAt i (w.1, w.2) = z := (congrArg (finSplitAt i) (Prod.eta w)).trans
    ((finSplitAt i).apply_symm_apply z)
  have h := finSplitAt_apply_swap i 0 w.1 w.2
  rw [hw, Equiv.swap_apply_left, Fin.cons_zero] at h
  exact h.symm

theorem finSplitAt_inl {n : ℕ} (i : Fin (n+1)) (z : ℂ) :
    finSplitAt i (z, 0) = Pi.single i z := by
  funext k
  obtain ⟨j, rfl⟩ := (Equiv.swap 0 i).surjective k
  rw [finSplitAt_apply_swap]
  have h : Equiv.swap 0 i j = i ↔ j = 0 := by
    constructor
    · intro he
      exact (Equiv.swap 0 i).injective (he.trans (Equiv.swap_apply_left 0 i).symm)
    · rintro rfl
      exact Equiv.swap_apply_left 0 i
  simp only [Pi.single_apply, h]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

private theorem exists_fin_derivative_entry {m n : ℕ}
    (D : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (hD : D ≠ 0) :
    ∃ (i : Fin m) (j : Fin n), D (Pi.single i 1) j ≠ 0 := by
  classical
  by_contra! h
  apply hD
  ext x j
  have hx := pi_eq_sum_univ' x
  calc
    D x j = D (∑ i : Fin m, (x i) • Pi.single i (1 : ℂ)) j :=
      congrArg (fun y => D y j) hx
    _ = 0 := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, h, smul_zero,
        Finset.sum_const_zero]

theorem scalarCLM_bijective_of_apply_one_ne_zero
    (L : ℂ →L[ℂ] ℂ) (hL : L 1 ≠ 0) : Function.Bijective L := by
  have h (z : ℂ) : L z = z * L 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul L z (1 : ℂ)
  constructor
  · intro x y he
    rw [h x, h y] at he
    exact mul_right_cancel₀ hL he
  · intro y
    exact ⟨y / L 1, (h _).trans (div_mul_cancel₀ _ hL)⟩

section CoordinateEquivalences

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']
variable (A : E' ≃L[ℂ] E) (B : F ≃L[ℂ] F') {f : E → F} {p : E'}

private theorem change_coordinates_local_properties (h : LocallyInjectiveOpenAnalytic f (A p)) :
    LocallyInjectiveOpenAnalytic (B ∘ f ∘ A) p := by
  refine ⟨(B.toContinuousLinearMap.analyticAt _).comp
    (h.analyticAt.comp (A.toContinuousLinearMap.analyticAt p)), ?_, ?_⟩
  · obtain ⟨U, hU, hj⟩ := h.injOn_nhds
    refine ⟨A ⁻¹' U, A.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro x hx y hy he
    exact A.injective (hj hx hy (B.injective he))
  · have ha : Filter.map A (𝓝 p) = 𝓝 (A p) := A.toHomeomorph.map_nhds_eq p
    have hb : Filter.map B (𝓝 (f (A p))) = 𝓝 (B (f (A p))) :=
      B.toHomeomorph.map_nhds_eq (f (A p))
    rw [← Filter.map_map, ← Filter.map_map, ha, h.map_nhds_eq, hb]
    rfl

private theorem change_coordinates_fderiv (h : AnalyticAt ℂ f (A p)) :
    fderiv ℂ (B ∘ f ∘ A) p =
      B.toContinuousLinearMap.comp ((fderiv ℂ f (A p)).comp A.toContinuousLinearMap) :=
  ((B.toContinuousLinearMap.hasFDerivAt (x := f (A p))).comp p
    (h.differentiableAt.hasFDerivAt.comp p A.toContinuousLinearMap.hasFDerivAt)).fderiv

private theorem change_coordinates_fderiv_injective (h : AnalyticAt ℂ f (A p)) :
    Function.Injective (fderiv ℂ (B ∘ f ∘ A) p) ↔ Function.Injective (fderiv ℂ f (A p)) := by
  rw [change_coordinates_fderiv A B h]
  constructor
  · intro hinj x y heq
    obtain ⟨u, rfl⟩ := A.surjective x
    obtain ⟨v, rfl⟩ := A.surjective y
    exact congrArg A (hinj (congrArg B heq))
  · intro hinj x y heq
    exact A.injective (hinj (B.injective heq))

end CoordinateEquivalences

/-- At a point with nonzero derivative, an analytic coordinate comparison on
finite-dimensional complex spaces reduces to an analytic comparison with
one fewer coordinate on each side. -/
theorem exists_analytic_fin_slice_of_fderiv_ne_zero {m n : ℕ}
    {f : (Fin (m+1) → ℂ) → Fin (n+1) → ℂ} {p : Fin (m+1) → ℂ}
    (h : LocallyInjectiveOpenAnalytic f p) (hD : fderiv ℂ f p ≠ 0) :
    ∃ (g : (Fin m → ℂ) → Fin n → ℂ) (q : Fin m → ℂ),
      LocallyInjectiveOpenAnalytic g q ∧
      (Function.Injective (fderiv ℂ f p) ↔ Function.Injective (fderiv ℂ g q)) := by
  obtain ⟨i, j, hij⟩ := exists_fin_derivative_entry _ hD
  let A := finSplitAt i
  let B := (finSplitAt j).symm
  let p' := A.symm p
  let F := B ∘ f ∘ A
  have hp : A p' = p := A.apply_symm_apply p
  have h' : LocallyInjectiveOpenAnalytic f (A p') := hp.symm ▸ h
  have hF : LocallyInjectiveOpenAnalytic F p' := change_coordinates_local_properties A B h'
  have hLin : firstDerivativeBlock (fderiv ℂ F p') 1 = fderiv ℂ f p (Pi.single i 1) j := by
    have hd : fderiv ℂ F p' = B.toContinuousLinearMap.comp
        ((fderiv ℂ f (A p')).comp A.toContinuousLinearMap) :=
      change_coordinates_fderiv A B h'.analyticAt
    rw [hd, hp]
    change (B (fderiv ℂ f p (A (1, 0)))).1 = _
    rw [finSplitAt_symm_fst j, finSplitAt_inl i]
  have hBD : Function.Bijective (firstDerivativeBlock (fderiv ℂ F p')) :=
    scalarCLM_bijective_of_apply_one_ne_zero _ (hLin.symm ▸ hij)
  obtain ⟨g, hg, he⟩ := exists_analytic_lowerDimensionalSlice hF hBD
  have hC : Function.Injective (fderiv ℂ F p') ↔ Function.Injective (fderiv ℂ f p) := by
    have hC' := change_coordinates_fderiv_injective A B h'.analyticAt
    rw [hp] at hC'
    exact hC'
  exact ⟨g, p'.2, hg, hC.symm.trans he⟩

#print axioms exists_analytic_fin_slice_of_fderiv_ne_zero

end CodexAIGC.ComplexAnalysis
