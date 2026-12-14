import CodexAIGCLogarithmicNormalNumerator
import CodexAIGCLogarithmicCoordinateTuple
import CodexAIGCLogarithmicChartMonomials

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CodexAIGC.LogarithmicDeterminantAppend

open MixedHodge.PetersSteenbrink.Ch04 ComplexAlternatingWedge CoordinateDeterminantWedge
  LogarithmicMonomialRealization LogarithmicFactorDerivative LogarithmicNormalNumerator
  LogarithmicWeightChartExpansion

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
  {x : X.space} (c : AdaptedChart D x)

private theorem regular {q : ℕ} (J : Fin q → Fin X.dimension) (s : ℂ) :
    ∀ (m : ℕ) (K : Fin m → Fin c.branches),
      appendRegular (s • determinant J) m (fun i => Fin.castLE c.branches_le (K i)) =
        s • determinant (appendCoordinates c J m K) := by
  intro m
  induction m with
  | zero => intro K; rfl
  | succ m ih =>
    intro K
    let j := Fin.castLE c.branches_le (K (Fin.last m))
    let l := RightWedgeAlternatize.one (ContinuousLinearMap.proj j : Coordinates X →L[ℂ] ℂ)
    change wedge (p := q+m) (q := 1)
        (appendRegular (s • determinant J) m (fun i => Fin.castLE c.branches_le (Fin.init K i))) l =
      s • determinant (Fin.snoc (appendCoordinates c J m (Fin.init K)) j)
    rw [ih (Fin.init K), wedge_smul_left]
    rw [show l = RightWedgeAlternatize.one (ContinuousLinearMap.proj j : Coordinates X →L[ℂ] ℂ) from rfl, wedge_coordinate]

private theorem block_coordinates {q m : ℕ} (J : Fin (q+m) → Fin X.dimension)
    (e : Fin q ⊕ Fin m ≃ Fin (q+m)) (K : Fin m → Fin c.branches)
    (hK : ∀ i, Fin.castLE c.branches_le (K i) = J (e (Sum.inr i))) :
    appendCoordinates c (fun i => J (e (Sum.inl i))) m K =
      J ∘ (finSumFinEquiv.symm.trans e) := by
  funext i
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j =>
    rw [finSumFinEquiv_apply_left, LogarithmicCoordinateTuple.append_left]
    change J (e (Sum.inl j)) = J (e (finSumFinEquiv.symm (Fin.castAdd m j)))
    rw [finSumFinEquiv_symm_apply_castAdd]
  | inr j =>
    rw [finSumFinEquiv_apply_right, LogarithmicCoordinateTuple.append_right, hK]
    change J (e (Sum.inr j)) = J (e (finSumFinEquiv.symm (Fin.natAdd q j)))
    rw [finSumFinEquiv_symm_apply_natAdd]

/-- On the actual adapted chart, one coordinate determinant numerator
can be written with the prescribed ordering of its normal coordinates
and an analytic coefficient form of the complementary degree. -/
theorem from_coefficient {q : ℕ} (A : Finset (Fin X.dimension))
    (J : Fin (q+A.card) → Fin X.dimension) (hJ : Function.Injective J)
    (hA : A ⊆ tupleBranches c J) (eA : Fin A.card ≃ ↥A)
    (g : Coordinates X → ℂ) {z₀ : Coordinates X} (hg : AnalyticAt ℂ g z₀) :
    ∃ a : Coordinates X → Alt X q, AnalyticAt ℂ a z₀ ∧ ∀ z,
      append a A.card (fun i => (eA i : Fin X.dimension)) z =
        ((∏ i ∈ A, (z i)⁻¹) * g z) • determinant J := by
  obtain ⟨r,e',eA',K',hK',hJ'⟩ := LogarithmicCoordinateTuple.split J hJ A hA
  have hr : r + A.card = q + A.card := by simpa using Fintype.card_congr e'
  have hr' : r = q := by omega
  subst r
  let μ := eA.trans eA'.symm
  let e : Fin q ⊕ Fin A.card ≃ Fin (q+A.card) := (Equiv.sumCongr (Equiv.refl _) μ).trans e'
  let K := K' ∘ μ
  have hμ (i : Fin A.card) : eA' (μ i) = eA i := eA'.apply_symm_apply (eA i)
  have hK (i : Fin A.card) : Fin.castLE c.branches_le (K i) = (eA i : Fin X.dimension) :=
    (hK' (μ i)).trans (congrArg Subtype.val (hμ i))
  have hJ₀ (i : Fin A.card) : Fin.castLE c.branches_le (K i) = J (e (Sum.inr i)) :=
    (hK' (μ i)).trans (hJ' (μ i)).symm
  let R (i : Fin q) := J (e (Sum.inl i))
  let σ : Equiv.Perm (Fin (q+A.card)) := finSumFinEquiv.symm.trans e
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs : s ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign σ))
  let a (z : Coordinates X) : Alt X q := (s⁻¹ * g z) • determinant R
  refine ⟨a, (analyticAt_const.mul hg).smul analyticAt_const, fun z => ?_⟩
  have he : (fun i => (eA i : Fin X.dimension)) = fun i => Fin.castLE c.branches_le (K i) :=
    funext (fun i => (hK i).symm)
  have hp : (∏ i : Fin A.card, (z (Fin.castLE c.branches_le (K i)))⁻¹) = ∏ i ∈ A, (z i)⁻¹ := by
    calc
      _ = ∏ j : ↥A, (z j)⁻¹ := Fintype.prod_equiv eA _ _ (fun i =>
        congrArg (fun k => (z k)⁻¹) (hK i))
      _ = _ := Finset.prod_coe_sort A (fun j => (z j)⁻¹)
  rw [he, append_eq_scale, hp]
  change _ • appendRegular ((s⁻¹ * g z) • determinant R) A.card
      (fun i => Fin.castLE c.branches_le (K i)) = _
  rw [regular c R, block_coordinates c J e K hJ₀, LogarithmicChartMonomials.determinant_perm]
  change _ • ((s⁻¹ * g z) • (s • determinant J)) = _
  rw [smul_smul, smul_smul]
  congr 1
  calc
    _ = (∏ i ∈ A, (z i)⁻¹) * (g z * (s⁻¹ * s)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs, mul_one]

theorem from_coefficient_card {q m : ℕ} (A : Finset (Fin X.dimension)) (hcard : A.card = m)
    (J : Fin (q+m) → Fin X.dimension) (hJ : Function.Injective J)
    (hA : A ⊆ tupleBranches c J) (eA : Fin m ≃ ↥A)
    (g : Coordinates X → ℂ) {z₀ : Coordinates X} (hg : AnalyticAt ℂ g z₀) :
    ∃ a : Coordinates X → Alt X q, AnalyticAt ℂ a z₀ ∧ ∀ z,
      append a m (fun i => (eA i : Fin X.dimension)) z =
        ((∏ i ∈ A, (z i)⁻¹) * g z) • determinant J := by
  subst m
  exact from_coefficient c A J hJ hA eA g hg

#print axioms from_coefficient_card

end CodexAIGC.LogarithmicDeterminantAppend
