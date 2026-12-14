import CodexAIGCLogarithmicWeightChartExpansion

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicCommonDenominator

open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicCoordinateWeight LogarithmicWeightChartExpansion
  MixedHodge.PetersSteenbrink.Ch04

variable {d p m : ℕ}

private theorem remaining_coordinates {A B K : Finset (Fin d)} (hK : K ⊆ A) :
    (B \ K) \ (A \ K) = B \ A := by
  ext j
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hB,hnK⟩, hn⟩
    exact ⟨hB, fun hA => hn ⟨hA,hnK⟩⟩
  · rintro ⟨hB,hnA⟩
    exact ⟨⟨hB,fun h => hnA (hK h)⟩, fun h => hnA h.1⟩

/-- The same weight expansion works after clearing more coordinate
denominators. Its previous numerator acquires precisely the new factors. -/
theorem enlarge {A B : Finset (Fin d)} {x : E d} {f : E d → ℂ}
    (hAB : A ⊆ B) (h : Expansion A m x f) : Expansion B m x f := by
  obtain ⟨a, ha, he⟩ := h
  let a' (K : Finset (Fin d)) (z : E d) := if K ∈ allowed A m then a K z else 0
  have hsets : allowed A m ⊆ allowed B m := fun K hK =>
    mem_allowed.2 ⟨(mem_allowed.1 hK).1.trans hAB,(mem_allowed.1 hK).2⟩
  refine ⟨a', ?_, ?_⟩
  · intro K _
    by_cases hK : K ∈ allowed A m
    · simpa only [a', if_pos hK] using ha K hK
    · simp only [a', if_neg hK]
      exact analyticAt_const
  · filter_upwards [he] with z hz hn
    have hA : ∀ i ∈ A, z i ≠ 0 := fun i hi => hn i (hAB hi)
    rw [← Finset.prod_sdiff hAB (f := z), mul_assoc, hz hA, Finset.mul_sum]
    calc
      _ = ∑ K ∈ allowed A m, (∏ i ∈ B \ K, z i) * a' K z := by
        apply Finset.sum_congr rfl
        intro K hK
        have hKA : K ⊆ A := (mem_allowed.1 hK).1
        have hsub : A \ K ⊆ B \ K := fun i hi =>
          Finset.mem_sdiff.2 ⟨hAB (Finset.mem_sdiff.1 hi).1,(Finset.mem_sdiff.1 hi).2⟩
        rw [← Finset.prod_sdiff hsub (f := z), remaining_coordinates hKA, mul_assoc]
        simp only [a', if_pos hK]
      _ = _ := Finset.sum_subset hsets (fun K _ hK => by simp only [a', if_neg hK, mul_zero])

private theorem sum {A : Type} (I : Finset A) {B : Finset (Fin d)} {x : E d}
    (f : A → E d → ℂ) (h : ∀ i ∈ I, Expansion B m x (f i)) :
    Expansion B m x (fun z => ∑ i ∈ I, f i z) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using Expansion.of_analytic B m
      (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  | @insert i I hi ih =>
    have he : (fun z => ∑ j ∈ insert i I, f j z) = fun z => f i z + ∑ j ∈ I, f j z :=
      funext (fun z => Finset.sum_insert hi)
    rw [he]
    exact (h i (Finset.mem_insert_self i I)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Finite coordinate expansion extends the weight bound from the sorted
coordinate basis to every tuple of vectors. -/
theorem all_vectors {B : Finset (Fin d)} {x : E d}
    (f : E d → E d [⋀^Fin p]→L[ℂ] ℂ)
    (h : ∀ J : SortedIndex d p, Expansion B m x (fun z => f z (coordinateTuple J.val)))
    (v : Fin p → E d) : Expansion B m x (fun z => f z v) := by
  let S := SortedIndex d p
  let c (J : S) : ℂ := Matrix.det (fun i j => v j (J.val i))
  have he : (fun z => f z v) = (fun z => ∑ J : S, c J * f z (coordinateTuple J.val)) := by
    funext z
    have hh := sorted_expansion (f z).toAlternatingMap v
    change f z v = ∑ J : S, f z (coordinateTuple J.val) * c J at hh
    simpa only [mul_comm] using hh
  rw [he]
  exact sum Finset.univ (fun J z => c J * f z (coordinateTuple J.val)) (fun J _ => (h J).scale (c J))

/-- The evaluation of an original logarithmic expression on any vectors
has the original weight bound with all chart branches as common denominator. -/
theorem expression {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
    {x : X.space} {c : AdaptedChart D x} {V : Set X.space} (z₀ : Coordinates X)
    (hz₀ : z₀ ∈ chartDomain X V c.chart) (e : LocalLogExpression c V p m)
    (v : Fin p → Coordinates X) :
    Expansion (Finset.univ.filter (fun j : Fin X.dimension => j.val < c.branches)) m z₀
      (fun z => e.evaluate z v) := by
  apply all_vectors e.evaluate
  intro J
  have h := normalized z₀ hz₀ e J.val J.property.injective
  refine enlarge (fun i hi => ?_) h
  exact Finset.mem_filter.2 ⟨Finset.mem_univ i,(Finset.mem_filter.1 hi).2⟩

#print axioms enlarge
#print axioms all_vectors
#print axioms expression

end CodexAIGC.LogarithmicCommonDenominator
