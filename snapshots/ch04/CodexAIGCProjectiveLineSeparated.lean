import CodexAIGCProjectiveLineTopology
import Mathlib.Topology.Maps.OpenQuotient

noncomputable section
set_option autoImplicit false

open Set Topology
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ProjectiveLineCoordinates

variable {K : Type*} [NormedField K] {n : ℕ}

private theorem nonzero_coordinate (v : NonzeroVector K n) : ∃ i, v.val i ≠ 0 := by
  classical
  by_contra! h
  exact v.property (funext h)

private theorem multiple_of_spanLine_eq {v w : NonzeroVector K n}
    (h : spanLine v = spanLine w) : ∃ c : K, c • w.val = v.val := by
  apply Submodule.mem_span_singleton.1
  change v.val ∈ (spanLine w).val
  rw [← h]
  exact Submodule.subset_span (Set.mem_singleton _)

private theorem spanLine_eq_of_multiple {v w : NonzeroVector K n} {c : K}
    (h : c • w.val = v.val) : spanLine v = spanLine w := by
  apply Subtype.ext
  apply span_eq_of_mem _ v.property
  rw [← h]
  exact (spanLine w).val.smul_mem c (Submodule.subset_span (Set.mem_singleton _))

private def scale (c : Kˣ) (v : NonzeroVector K n) : NonzeroVector K n :=
  ⟨(c : K) • v.val, smul_ne_zero c.ne_zero v.property⟩

private theorem continuous_scale (c : Kˣ) : Continuous (scale (n := n) c) :=
  (continuous_const.smul continuous_subtype_val).subtype_mk _

theorem isOpenQuotientMap_spanLine : IsOpenQuotientMap (spanLine (K := K) (n := n)) := by
  refine ⟨spanLine_surjective, isQuotientMap_spanLine.continuous, ?_⟩
  intro U hU
  rw [← isQuotientMap_spanLine.isOpen_preimage]
  have hu : spanLine ⁻¹' (spanLine '' U) = ⋃ c : Kˣ, scale c ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨v, hv, he⟩
      obtain ⟨c, hc⟩ := multiple_of_spanLine_eq he
      have hn : c ≠ 0 := by
        intro h
        apply v.property
        simpa [h] using hc.symm
      have he' : scale (Units.mk0 c hn) w = v := Subtype.ext hc
      have hx : scale (Units.mk0 c hn) w ∈ U := by
        rw [he']
        exact hv
      exact mem_iUnion.2 ⟨Units.mk0 c hn, hx⟩
    · intro h
      obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact ⟨scale c w, hc, spanLine_eq_of_multiple (c := (c : K)) rfl⟩
  rw [hu]
  exact isOpen_iUnion fun c => hU.preimage (continuous_scale c)

/-- Equality of two projective points is the vanishing of every two-by-two
minor formed by their homogeneous representatives. -/
theorem spanLine_eq_iff_minors (v w : NonzeroVector K n) :
    spanLine v = spanLine w ↔ ∀ i j, v.val i * w.val j = v.val j * w.val i := by
  constructor
  · intro h i j
    obtain ⟨c, hc⟩ := multiple_of_spanLine_eq h
    rw [← hc]
    change c * w.val i * w.val j = c * w.val j * w.val i
    ac_rfl
  · intro h
    obtain ⟨i, hi⟩ := nonzero_coordinate w
    apply spanLine_eq_of_multiple (c := v.val i / w.val i)
    funext j
    change (v.val i / w.val i) * w.val j = v.val j
    rw [div_mul_eq_mul_div, h i j, mul_div_cancel_right₀ _ hi]

theorem t2Space_line : T2Space (Line K n) := by
  apply (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_spanLine).2
  let V := NonzeroVector K n
  have h : {q : V × V | spanLine q.1 = spanLine q.2} =
      ⋂ i : Fin (n+1), ⋂ j : Fin (n+1),
        {q : V × V | q.1.val i * q.2.val j = q.1.val j * q.2.val i} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, spanLine_eq_iff_minors]
  rw [h]
  have hcoord (i : Fin (n+1)) : Continuous (fun v : V => v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((hcoord i).comp continuous_fst |>.mul ((hcoord j).comp continuous_snd))
      ((hcoord j).comp continuous_fst |>.mul ((hcoord i).comp continuous_snd))

end CodexAIGC.ProjectiveLineCoordinates
