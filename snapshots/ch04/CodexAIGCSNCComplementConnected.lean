import CodexAIGCCh04Sec01StatementsBase
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology TopologicalSpace Metric

namespace CodexAIGC.SNCComplementConnected
open MixedHodge.PetersSteenbrink.Ch04

theorem puncturedBall (z a : ℂ) (r : ℝ) (hr : 0 < r) :
    IsConnected (ball z r \ {a}) := by
  by_cases ha : a ∈ ball z r
  · let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall z r
    have hs : e.source = univ := OpenPartialHomeomorph.univBall_source z r
    have ht : e.target = ball z r := OpenPartialHomeomorph.univBall_target z hr
    have ha' : a ∈ e.target := ht ▸ ha
    have hinj : Function.Injective e := by
      intro x y h
      exact e.injOn (by rw [hs]; trivial) (by rw [hs]; trivial) h
    have himg : e '' ({e.symm a}ᶜ : Set ℂ) = ball z r \ {a} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨ht ▸ e.map_source (by rw [hs]; trivial), ?_⟩
        intro hy
        have hxy := hinj ((Set.mem_singleton_iff.mp hy).trans (e.right_inv ha').symm)
        exact hx (Set.mem_singleton_iff.mpr hxy)
      · intro hy
        have hy' : y ∈ e.target := ht ▸ hy.1
        refine ⟨e.symm y, ?_, e.right_inv hy'⟩
        intro h
        apply hy.2
        apply Set.mem_singleton_iff.mpr
        exact (e.right_inv hy').symm.trans
          ((congrArg e (Set.mem_singleton_iff.mp h)).trans (e.right_inv ha'))
    rw [← himg]
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    exact (isConnected_compl_singleton_of_one_lt_rank hrank (e.symm a)).image _
      (OpenPartialHomeomorph.continuous_univBall z r).continuousOn
  · rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr ha)]
    exact isConnected_ball hr

private theorem mem_complement_iff {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {x y : X.space} (c : AdaptedChart D.component x) (hy : y ∈ c.chart.val.source) :
    y ∈ D.openComplement ↔ ∀ a : Fin c.branches, c.chart.val y (Fin.castLE c.branches_le a) ≠ 0 := by
  change y ∉ ⋃ i, D.component i ↔ _
  constructor
  · intro h a ha
    exact h (mem_iUnion.mpr ⟨c.label a, (c.component_equation (c.label a) y hy).2 ⟨a, rfl, ha⟩⟩)
  · intro h hy'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy'
    obtain ⟨a, _, ha⟩ := (c.component_equation i y hy).1 hi
    exact h a ha

theorem neighborhoods {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (x : X.space) (V : Opens X.space) (hx : x ∈ V) :
    ∃ W : Opens X.space, x ∈ W ∧ W ≤ V ∧ IsConnected ((W ⊓ D.openComplement : Opens X.space) : Set X.space) := by
  classical
  obtain ⟨c⟩ := D.adapted x
  let e := c.chart.val
  let O := e.target ∩ e.symm ⁻¹' (V : Set X.space)
  have hO : IsOpen O := e.isOpen_inter_preimage_symm V.isOpen
  have hxO : e x ∈ O := ⟨e.map_source c.contains, by
    change e.symm (e x) ∈ V
    rw [e.left_inv c.contains]
    exact hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (e x) hxO
  let W : Opens X.space := ⟨e.source ∩ e ⁻¹' ball (e x) r, e.isOpen_inter_preimage isOpen_ball⟩
  refine ⟨W, ⟨c.contains, mem_ball_self hr⟩, ?_, ?_⟩
  · intro y hy
    have h := (hball hy.2).2
    change e.symm (e y) ∈ V at h
    rwa [e.left_inv hy.1] at h
  let punctured (i : Fin X.dimension) : Prop := ∃ a : Fin c.branches, Fin.castLE c.branches_le a = i
  let axis (i : Fin X.dimension) : Set ℂ :=
    if punctured i then ball (e x i) r \ {0} else ball (e x i) r
  let P : Set (Coordinates X) := Set.pi univ axis
  have hP : IsConnected P := by
    apply isConnected_univ_pi.mpr
    intro i
    by_cases hi : punctured i
    · simpa only [axis, if_pos hi] using puncturedBall (e x i) 0 r hr
    · simpa only [axis, if_neg hi] using (isConnected_ball (x := e x i) hr)
  have hP' (z : Coordinates X) :
      z ∈ P ↔ z ∈ ball (e x) r ∧ ∀ a : Fin c.branches, z (Fin.castLE c.branches_le a) ≠ 0 := by
    change z ∈ Set.pi univ axis ↔ _
    rw [ball_pi _ hr]
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hz
      refine ⟨fun i => ?_, fun a => ?_⟩
      · have hi := hz i
        by_cases hb : punctured i
        · rw [show axis i = ball (e x i) r \ {0} by simp only [axis, if_pos hb]] at hi
          exact hi.1
        · simpa only [axis, if_neg hb] using hi
      · have hi := hz (Fin.castLE c.branches_le a)
        have ha : punctured (Fin.castLE c.branches_le a) := ⟨a, rfl⟩
        simp only [axis, if_pos ha] at hi
        exact fun he => hi.2 (Set.mem_singleton_iff.mpr he)
    · rintro ⟨hb, hne⟩ i
      by_cases hi : punctured i
      · rw [show axis i = ball (e x i) r \ {0} by simp only [axis, if_pos hi]]
        obtain ⟨a, rfl⟩ := hi
        exact ⟨hb _, fun h => hne a (Set.mem_singleton_iff.mp h)⟩
      · simpa only [axis, if_neg hi] using hb i
  have ht : P ⊆ e.target := fun z hz => (hball ((hP' z).1 hz).1).1
  have heq : (↑(W ⊓ D.openComplement) : Set X.space) = e.symm '' P := by
    ext y
    change (y ∈ W ∧ y ∈ D.openComplement) ↔ _
    constructor
    · rintro ⟨hy, hdy⟩
      have hs : y ∈ e.source := hy.1
      exact ⟨e y, (hP' (e y)).2 ⟨hy.2, (mem_complement_iff D c hs).1 hdy⟩, e.left_inv hs⟩
    · rintro ⟨z, hz, rfl⟩
      have hs := e.map_target (ht hz)
      have h' := (hP' z).1 hz
      refine ⟨⟨hs, ?_⟩, (mem_complement_iff D c hs).2 ?_⟩
      · change e (e.symm z) ∈ ball (e x) r
        rw [e.right_inv (ht hz)]
        exact h'.1
      · change ∀ a : Fin c.branches, e (e.symm z) (Fin.castLE c.branches_le a) ≠ 0
        rw [e.right_inv (ht hz)]
        exact h'.2
  rw [heq]
  exact hP.image _ (e.continuousOn_invFun.mono ht)

end CodexAIGC.SNCComplementConnected
