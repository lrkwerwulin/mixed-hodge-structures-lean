import CodexAIGCAnalyticCoordinateReplacement
import CodexAIGCAnalyticFiniteSlices

noncomputable section
set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace CodexAIGC.ComplexAnalysis

/-- Analyticity and injectivity on a neighborhood of the specified point. -/
structure LocallyInjectiveAnalytic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : Prop where
  analyticAt : AnalyticAt ℂ f p
  injOn_nhds : ∃ U : Set E, U ∈ 𝓝 p ∧ Set.InjOn f U

section Product
variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
variable {F : E × H → E × K} {p : E × H}

private theorem analyticAt_verticalSlice (hF : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (verticalSlice F p) p.2 := by
  let j : H → E × H := fun u => (p.1, u)
  have hp : j p.2 = p := Prod.eta p
  have hj : AnalyticAt ℂ j p.2 := analyticAt_const.prod analyticAt_id
  have hF' : AnalyticAt ℂ F (j p.2) := hp.symm ▸ hF
  exact ((ContinuousLinearMap.snd ℂ E K).analyticAt _).comp (hF'.comp hj)

theorem LocallyInjectiveAnalytic.verticalSlice
    (hF : LocallyInjectiveAnalytic F p)
    (hfst : (fun q => (F q).1) =ᶠ[𝓝 p] Prod.fst) :
    LocallyInjectiveAnalytic (verticalSlice F p) p.2 := by
  refine ⟨analyticAt_verticalSlice hF.analyticAt, ?_⟩
  obtain ⟨U, hU, hinj⟩ := hF.injOn_nhds
  let j : H → E × H := fun z => (p.1, z)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hp : j p.2 = p := Prod.eta p
  let S : Set (E × H) := {q | (F q).1 = q.1}
  have hS : S ∈ 𝓝 p := hfst
  refine ⟨j ⁻¹' (U ∩ S), hj.continuousAt.preimage_mem_nhds (hp.symm ▸ inter_mem hU hS), ?_⟩
  intro a ha b hb heq
  have hab : F (j a) = F (j b) :=
    Prod.ext ((show (F (j a)).1 = p.1 from ha.2).trans
      (show (F (j b)).1 = p.1 from hb.2).symm) heq
  exact congrArg Prod.snd (hinj ha.1 hb.1 hab)

end Product

section Straightening

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
variable [CompleteSpace E] [CompleteSpace H]

private theorem exists_locallyInjective_slice
    {F : E × H → E × K} {p : E × H}
    (hF : LocallyInjectiveAnalytic F p)
    (hD : Function.Bijective (firstDerivativeBlock (fderiv ℂ F p))) :
    ∃ g : H → K, LocallyInjectiveAnalytic g p.2 ∧
      (Function.Injective (fderiv ℂ F p) ↔ Function.Injective (fderiv ℂ g p.2)) := by
  obtain ⟨c, hpc, hc, hs, hcD⟩ := exists_analytic_firstCoordinateReplacement hF.analyticAt hD
  let G := F ∘ c.symm
  let q := c p
  have hq : q ∈ c.target := c.map_source hpc
  have hcoord : q = ((F p).1, p.2) := hc p
  have hq₂ : q.2 = p.2 := by
    have h₂ := congrArg (@Prod.snd E H) hcoord
    exact h₂
  have hcp : c.symm q = p := c.left_inv hpc
  have hsMap : Filter.map c.symm (𝓝 q) = 𝓝 p :=
    (c.symm.map_nhds_eq hq).trans (congrArg nhds hcp)
  have hG : LocallyInjectiveAnalytic G q := by
    refine ⟨(hcp.symm ▸ hF.analyticAt).comp hs, ?_⟩
    obtain ⟨U, hU, hUi⟩ := hF.injOn_nhds
    have hUs : c.symm ⁻¹' U ∈ 𝓝 q := by
      have hMap : U ∈ Filter.map c.symm (𝓝 q) := hsMap.symm ▸ hU
      exact Filter.mem_map.mp hMap
    refine ⟨c.target ∩ c.symm ⁻¹' U, inter_mem (c.open_target.mem_nhds hq) hUs, ?_⟩
    intro a ha b hb heq
    exact c.symm.injOn ha.1 hb.1 (hUi ha.2 hb.2 heq)
  have hfirst : (fun x => (G x).1) =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [c.open_target.mem_nhds hq] with x hx
    exact (congrArg Prod.fst (hc (c.symm x))).symm.trans (congrArg Prod.fst (c.right_inv hx))
  have hCAt : AnalyticAt ℂ c p :=
    (analyticAt_congr (Filter.Eventually.of_forall hc)).mpr
      ((((ContinuousLinearMap.fst ℂ E K).analyticAt (F p)).comp hF.analyticAt).prod
        ((ContinuousLinearMap.snd ℂ E H).analyticAt p))
  have hGC : G ∘ c =ᶠ[𝓝 p] F := by
    filter_upwards [c.open_source.mem_nhds hpc] with x hx
    exact congrArg F (c.left_inv hx)
  have hDcomp : fderiv ℂ F p = (fderiv ℂ G q).comp (fderiv ℂ c p) :=
    hGC.fderiv_eq.symm.trans
      (fderiv_comp p hG.analyticAt.differentiableAt hCAt.differentiableAt)
  have hinj_eq : Function.Injective (fderiv ℂ F p) ↔ Function.Injective (fderiv ℂ G q) := by
    rw [hDcomp]
    constructor
    · intro hi a b hab
      obtain ⟨a', rfl⟩ := hcD.2 a
      obtain ⟨b', rfl⟩ := hcD.2 b
      exact congrArg (fderiv ℂ c p) (hi hab)
    · intro hi a b hab
      exact hcD.1 (hi hab)
  let g := verticalSlice G q
  have hsmall : LocallyInjectiveAnalytic g q.2 := hG.verticalSlice hfirst
  refine ⟨g, hq₂ ▸ hsmall, ?_⟩
  exact hinj_eq.trans (hq₂ ▸ fderiv_injective_iff_verticalSlice hG.analyticAt hfirst)

end Straightening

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

section CoordinateEquivalences

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']
variable (A : E' ≃L[ℂ] E) (B : F ≃L[ℂ] F') {f : E → F} {p : E'}

theorem LocallyInjectiveAnalytic.changeCoordinates (h : LocallyInjectiveAnalytic f (A p)) :
    LocallyInjectiveAnalytic (B ∘ f ∘ A) p := by
  refine ⟨(B.toContinuousLinearMap.analyticAt _).comp
    (h.analyticAt.comp (A.toContinuousLinearMap.analyticAt p)), ?_⟩
  obtain ⟨U, hU, hj⟩ := h.injOn_nhds
  refine ⟨A ⁻¹' U, A.continuousAt.preimage_mem_nhds hU, ?_⟩
  intro x hx y hy he
  exact A.injective (hj hx hy (B.injective he))

private theorem change_coordinates_fderiv (h : AnalyticAt ℂ f (A p)) :
    fderiv ℂ (B ∘ f ∘ A) p =
      B.toContinuousLinearMap.comp ((fderiv ℂ f (A p)).comp A.toContinuousLinearMap) :=
  ((B.toContinuousLinearMap.hasFDerivAt (x := f (A p))).comp p
    (h.differentiableAt.hasFDerivAt.comp p A.toContinuousLinearMap.hasFDerivAt)).fderiv

theorem fderiv_injective_changeCoordinates (h : AnalyticAt ℂ f (A p)) :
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

/-- A nonzero derivative entry splits off one coordinate from each space,
preserving local injectivity and reducing the derivative injectivity test. -/
theorem exists_locallyInjective_fin_slice_of_fderiv_ne_zero {m n : ℕ}
    {f : (Fin (m+1) → ℂ) → Fin (n+1) → ℂ} {p : Fin (m+1) → ℂ}
    (h : LocallyInjectiveAnalytic f p) (hD : fderiv ℂ f p ≠ 0) :
    ∃ (g : (Fin m → ℂ) → Fin n → ℂ) (q : Fin m → ℂ),
      LocallyInjectiveAnalytic g q ∧
      (Function.Injective (fderiv ℂ f p) ↔ Function.Injective (fderiv ℂ g q)) := by
  obtain ⟨i, j, hij⟩ := exists_fin_derivative_entry _ hD
  let A := finSplitAt i
  let B := (finSplitAt j).symm
  let p' := A.symm p
  let F := B ∘ f ∘ A
  have hp : A p' = p := A.apply_symm_apply p
  have h' : LocallyInjectiveAnalytic f (A p') := hp.symm ▸ h
  have hF : LocallyInjectiveAnalytic F p' := h'.changeCoordinates A B
  have hLin : firstDerivativeBlock (fderiv ℂ F p') 1 = fderiv ℂ f p (Pi.single i 1) j := by
    have hd : fderiv ℂ F p' = B.toContinuousLinearMap.comp
        ((fderiv ℂ f (A p')).comp A.toContinuousLinearMap) :=
      change_coordinates_fderiv A B h'.analyticAt
    rw [hd, hp]
    change (B (fderiv ℂ f p (A (1, 0)))).1 = _
    rw [finSplitAt_symm_fst j, finSplitAt_inl i]
  have hBD : Function.Bijective (firstDerivativeBlock (fderiv ℂ F p')) :=
    scalarCLM_bijective_of_apply_one_ne_zero _ (hLin.symm ▸ hij)
  obtain ⟨g, hg, he⟩ := exists_locallyInjective_slice hF hBD
  have hC : Function.Injective (fderiv ℂ F p') ↔ Function.Injective (fderiv ℂ f p) := by
    have hC' := fderiv_injective_changeCoordinates A B h'.analyticAt
    rw [hp] at hC'
    exact hC'
  exact ⟨g, p'.2, hg, hC.symm.trans he⟩

#print axioms LocallyInjectiveAnalytic.changeCoordinates
#print axioms fderiv_injective_changeCoordinates
#print axioms exists_locallyInjective_fin_slice_of_fderiv_ne_zero

end CodexAIGC.ComplexAnalysis
