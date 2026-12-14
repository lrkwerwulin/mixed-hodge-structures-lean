import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.ContinuousTorusQuotient

variable {B ι : Type} [TopologicalSpace B]

abbrev Circle := AddCircle (1 : ℝ)

/-- Reduce the normal coordinates modulo their integral periods, retaining
all remaining coordinates. -/
def projection (z : B × (ι → ℝ)) : B × (ι → Circle) :=
  (z.1, fun i => (z.2 i : Circle))

private theorem circle_quotient : IsOpenQuotientMap ((↑) : ℝ → Circle) := by
  let h := AddCircle.isCoveringMap_coe (1 : ℝ)
  exact ⟨QuotientAddGroup.mk_surjective, h.continuous, h.isOpenMap⟩

theorem isOpenQuotientMap : IsOpenQuotientMap (projection (B := B) (ι := ι)) := by
  change IsOpenQuotientMap (Prod.map id (Pi.map (fun _ : ι => ((↑) : ℝ → Circle))))
  exact IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.piMap (fun _ => circle_quotient))

/-- Two points represent the same point of the torus exactly when their
angular coordinates differ by integral shifts. -/
theorem projection_eq {z w : B × (ι → ℝ)} : projection z = projection w ↔
    z.1 = w.1 ∧ ∃ k : ι → ℤ, ∀ i, w.2 i = z.2 i + (k i : ℝ) := by
  constructor
  · intro h
    have he (i : ι) : ∃ n : ℤ, w.2 i = z.2 i + (n : ℝ) := by
      have hq : (z.2 i : Circle) = (w.2 i : Circle) := congrArg (fun t => t.2 i) h
      have hq' : ((w.2 i - z.2 i : ℝ) : Circle) = 0 := by
        rw [AddCircle.coe_sub, hq, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hq'
      have hn' : (n : ℝ) = w.2 i - z.2 i := by simpa only [zsmul_eq_mul, mul_one] using hn
      exact ⟨n, by rw [hn']; ring⟩
    choose k hk using he
    have hB : (projection z).1 = (projection w).1 := congrArg Prod.fst h
    exact ⟨hB, k, hk⟩
  · rintro ⟨h, k, hk⟩
    refine Prod.ext h (funext (fun i => ?_))
    change (z.2 i : Circle) = (w.2 i : Circle)
    have hq : ((k i : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k i, by simp only [zsmul_eq_mul, mul_one]⟩
    rw [hk, AddCircle.coe_add, hq, add_zero]

/-- Lift a circle-valued map from the torus to an ordinary real-valued map
on the simply connected parameter space before imposing periods. -/
theorem exists_lift [SimplyConnectedSpace (B × (ι → ℝ))] [LocPathConnectedSpace (B × (ι → ℝ))]
    (f : C(B × (ι → Circle), Circle)) (z₀ : B × (ι → ℝ)) :
    ∃ u : C(B × (ι → ℝ), ℝ), ∀ z, (u z : Circle) = f (projection z) := by
  let h := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F := f.comp ⟨projection, isOpenQuotientMap.continuous⟩
  obtain ⟨a, ha⟩ := circle_quotient.surjective (F z₀)
  obtain ⟨u, ⟨_, hu⟩, _⟩ := h.existsUnique_continuousMap_lifts F z₀ a ha
  exact ⟨u, congrFun hu⟩

#print axioms projection_eq
#print axioms exists_lift

end CodexAIGC.ContinuousTorusQuotient
