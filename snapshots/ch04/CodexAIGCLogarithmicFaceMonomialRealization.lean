import CodexAIGCLogarithmicChartMonomials
import CodexAIGCLogarithmicCoordinateTuple

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.LogarithmicFaceMonomialRealization

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  CoordinateDeterminantWedge LogarithmicMonomialRealization
  LogarithmicWeightChartExpansion

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
  {x : X.space} {c : AdaptedChart D x} {V : Opens X.space}

private theorem on_split {q n p : ℕ} (hqp : q+n = p)
    (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (J : Fin p → Fin X.dimension) (e : Fin q ⊕ Fin n ≃ Fin p)
    (K : Fin n → Fin c.branches)
    (hK : ∀ i, Fin.castLE c.branches_le (K i) = J (e (Sum.inr i)))
    (g : Coordinates X → ℂ) (hg : AnalyticOnNhd ℂ g (chartDomain X V c.chart)) :
    ∃ b : LocalLogExpression c V p n, ∀ z ∈ chartDomain X V c.chart,
      b.evaluate z = ((∏ i : Fin n, (z (Fin.castLE c.branches_le (K i)))⁻¹) * g z) •
        determinant J := by
  subst p
  let R (i : Fin q) := J (e (Sum.inl i))
  let σ : Equiv.Perm (Fin (q+n)) := finSumFinEquiv.symm.trans e
  obtain ⟨b, hb⟩ := LogarithmicChartMonomials.from_analytic hV R n K g hg
  have hJ : appendCoordinates c R n K = J ∘ σ := by
    funext i
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    cases a with
    | inl j =>
      rw [finSumFinEquiv_apply_left, LogarithmicCoordinateTuple.append_left]
      change R j = J (e (finSumFinEquiv.symm (Fin.castAdd n j)))
      rw [finSumFinEquiv_symm_apply_castAdd]
    | inr j =>
      rw [finSumFinEquiv_apply_right, LogarithmicCoordinateTuple.append_right, hK]
      change J (e (Sum.inr j)) = J (e (finSumFinEquiv.symm (Fin.natAdd q j)))
      rw [finSumFinEquiv_symm_apply_natAdd]
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs : s ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign σ))
  refine ⟨LocalLogExpression.scale s⁻¹ b, fun z hz => ?_⟩
  rw [LocalLogExpression.evaluate, hb z hz, hJ, LogarithmicChartMonomials.determinant_perm]
  change s⁻¹ • (((∏ i : Fin n, (z (Fin.castLE c.branches_le (K i)))⁻¹) * g z) •
      (s • determinant J)) = _
  rw [smul_smul, smul_smul, mul_right_comm s⁻¹, inv_mul_cancel₀ hs, one_mul]

/-- Every normalized term on a coordinate tuple is the evaluation of an
original logarithmic expression with exactly the indicated weight. -/
theorem realize {p : ℕ} (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (J : Fin p → Fin X.dimension) (hJ : Function.Injective J)
    (A : Finset (Fin X.dimension)) (hA : A ⊆ tupleBranches c J)
    (g : Coordinates X → ℂ) (hg : AnalyticOnNhd ℂ g (chartDomain X V c.chart)) :
    ∃ b : LocalLogExpression c V p A.card, ∀ z ∈ chartDomain X V c.chart,
      b.evaluate z = ((∏ i ∈ A, (z i)⁻¹) * g z) • determinant J := by
  obtain ⟨q, e, a, K, hK, hJ'⟩ := LogarithmicCoordinateTuple.split J hJ A hA
  have hqp : q + A.card = p := by
    simpa using Fintype.card_congr e
  obtain ⟨b, hb⟩ := on_split hqp hV J e K (fun i => (hK i).trans (hJ' i).symm) g hg
  refine ⟨b, fun z hz => ?_⟩
  have hp : (∏ i : Fin A.card, (z (Fin.castLE c.branches_le (K i)))⁻¹) =
      ∏ i ∈ A, (z i)⁻¹ := by
    calc
      _ = ∏ j : ↥A, (z j)⁻¹ := Fintype.prod_equiv a _ _ (fun i =>
        congrArg (fun k => (z k)⁻¹) (hK i))
      _ = _ := Finset.prod_coe_sort A (fun j => (z j)⁻¹)
  rw [hb z hz, hp]

#print axioms realize

end CodexAIGC.LogarithmicFaceMonomialRealization
