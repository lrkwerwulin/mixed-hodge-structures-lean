import CodexAIGCPolarizedCategory

/-! Actual rational polarizations of the zero object and binary products. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CodexAIGC.MixedHodge
open Complexification
universe u
namespace RationalPolarization
variable {k : ℤ} {X Y : PureHodgeCat.{u} k}

def productForm (P : RationalPolarization X.hodge) (Q : RationalPolarization Y.hodge) :
    LinearMap.BilinForm ℚ (X.carrier × Y.carrier) :=
  P.form.compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) +
    Q.form.compl₁₂ (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)

theorem productForm_complex (P : RationalPolarization X.hodge) (Q : RationalPolarization Y.hodge)
    (x y : Carrier (X.carrier × Y.carrier)) :
    (productForm P Q).baseChange ℂ x y =
      P.form.baseChange ℂ (PureHodgeCat.productComplexEquiv X Y x).1
        (PureHodgeCat.productComplexEquiv X Y y).1 +
      Q.form.baseChange ℂ (PureHodgeCat.productComplexEquiv X Y x).2
        (PureHodgeCat.productComplexEquiv X Y y).2 := by
  rw [PureHodgeCat.productComplexEquiv_fst, PureHodgeCat.productComplexEquiv_fst,
    PureHodgeCat.productComplexEquiv_snd, PureHodgeCat.productComplexEquiv_snd]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [productForm, LinearMap.BilinForm.baseChange_tmul, add_smul]
    | add y z hy hz => simp only [map_add, hy, hz]; ring
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]; ring

theorem productForm_weil (P : RationalPolarization X.hodge) (Q : RationalPolarization Y.hodge)
    (x y : Carrier (X.carrier × Y.carrier)) :
    weilHermitian (PureHodgeCat.productObject X Y).hodge (productForm P Q) x y =
      weilHermitian X.hodge P.form (PureHodgeCat.productComplexEquiv X Y x).1
        (PureHodgeCat.productComplexEquiv X Y y).1 +
      weilHermitian Y.hodge Q.form (PureHodgeCat.productComplexEquiv X Y x).2
        (PureHodgeCat.productComplexEquiv X Y y).2 := by
  unfold weilHermitian
  change (productForm P Q).baseChange ℂ ((PureHodgeCat.productObject X Y).hodge.weilOperator x) (conj y) = _
  rw [productForm_complex P Q, PureHodgeCat.productComplexEquiv_conj]
  have hf := congrArg (fun t => t x)
    ((PureHodgeCat.productObject X Y).hodge.weilOperator_natural X.hodge
      (PureHodgeCat.productFst X Y))
  have hs := congrArg (fun t => t x)
    ((PureHodgeCat.productObject X Y).hodge.weilOperator_natural Y.hodge
      (PureHodgeCat.productSnd X Y))
  change (LinearMap.fst ℚ X.carrier Y.carrier).baseChange ℂ
    ((PureHodgeCat.productObject X Y).hodge.weilOperator x) =
      X.hodge.weilOperator ((LinearMap.fst ℚ X.carrier Y.carrier).baseChange ℂ x) at hf
  change (LinearMap.snd ℚ X.carrier Y.carrier).baseChange ℂ
    ((PureHodgeCat.productObject X Y).hodge.weilOperator x) =
      Y.hodge.weilOperator ((LinearMap.snd ℚ X.carrier Y.carrier).baseChange ℂ x) at hs
  simp only [PureHodgeCat.productComplexEquiv_fst, PureHodgeCat.productComplexEquiv_snd,
    hf, hs]

theorem hermitian_nonneg (P : RationalPolarization X.hodge) (x : Carrier X.carrier) :
    0 ≤ (weilHermitian X.hodge P.form x x).re := by
  by_cases hx : x=0
  · simp [hx, weilHermitian]
  · exact le_of_lt (P.positive x hx)

def product (P : RationalPolarization X.hodge) (Q : RationalPolarization Y.hodge) :
    RationalPolarization (PureHodgeCat.productObject X Y).hodge where
  form := productForm P Q
  parity_symmetry := by
    intro x y
    change P.form x.1 y.1 + Q.form x.2 y.2 =
      (-1 : ℚ)^k * (P.form y.1 x.1 + Q.form y.2 x.2)
    rw [P.parity_symmetry, Q.parity_symmetry, mul_add]
  hodge_orthogonal := by
    intro p
    ext x
    change (∀ y ∈ (PureHodgeCat.productObject X Y).hodge.hodge.step p,
      (productForm P Q).baseChange ℂ y x = 0) ↔
      x ∈ (PureHodgeCat.productObject X Y).hodge.hodge.step (k-p+1)
    change _ ↔ (PureHodgeCat.productComplexEquiv X Y x).1 ∈ X.hodge.hodge.step (k-p+1) ∧
      (PureHodgeCat.productComplexEquiv X Y x).2 ∈ Y.hodge.hodge.step (k-p+1)
    rw [← P.hodge_orthogonal, ← Q.hodge_orthogonal]
    constructor
    · intro hx
      constructor
      · intro y hy
        change _ = 0
        have hm : (PureHodgeCat.productComplexEquiv X Y).symm (y,0) ∈
            (PureHodgeCat.productObject X Y).hodge.hodge.step p := by
          change (PureHodgeCat.productComplexEquiv X Y
            ((PureHodgeCat.productComplexEquiv X Y).symm (y,0))) ∈ (X.hodge.hodge.step p).prod (Y.hodge.hodge.step p)
          simpa using (show (y, (0 : Carrier Y.carrier)) ∈
            (X.hodge.hodge.step p).prod (Y.hodge.hodge.step p) from ⟨hy, Submodule.zero_mem _⟩)
        have hh := hx _ hm
        simpa only [productForm_complex, LinearEquiv.apply_symm_apply, map_zero,
          LinearMap.zero_apply, add_zero] using hh
      · intro y hy
        change _ = 0
        have hm : (PureHodgeCat.productComplexEquiv X Y).symm (0,y) ∈
            (PureHodgeCat.productObject X Y).hodge.hodge.step p := by
          change (PureHodgeCat.productComplexEquiv X Y
            ((PureHodgeCat.productComplexEquiv X Y).symm (0,y))) ∈ (X.hodge.hodge.step p).prod (Y.hodge.hodge.step p)
          simpa using (show ((0 : Carrier X.carrier), y) ∈
            (X.hodge.hodge.step p).prod (Y.hodge.hodge.step p) from ⟨Submodule.zero_mem _,hy⟩)
        have hh := hx _ hm
        simpa only [productForm_complex, LinearEquiv.apply_symm_apply, map_zero,
          LinearMap.zero_apply, zero_add] using hh
    · rintro ⟨hx,hy⟩ z hz
      change (PureHodgeCat.productComplexEquiv X Y z).1 ∈ X.hodge.hodge.step p ∧
        (PureHodgeCat.productComplexEquiv X Y z).2 ∈ Y.hodge.hodge.step p at hz
      rw [productForm_complex, hx _ hz.1, hy _ hz.2, add_zero]
  positive_hermitian := by
    constructor
    · intro x y
      rw [productForm_weil, productForm_weil, star_add]
      exact congrArg₂ (· + ·) (P.hermitian_symmetry _ _) (Q.hermitian_symmetry _ _)
    · intro x hx
      rw [productForm_weil, Complex.add_re]
      have hn : PureHodgeCat.productComplexEquiv X Y x ≠ 0 := by
        exact fun h => hx ((PureHodgeCat.productComplexEquiv X Y).injective (by simpa using h))
      by_cases hfst : (PureHodgeCat.productComplexEquiv X Y x).1=0
      · have hsnd : (PureHodgeCat.productComplexEquiv X Y x).2 ≠ 0 := by
          intro hs; exact hn (Prod.ext hfst hs)
        exact add_pos_of_nonneg_of_pos (P.hermitian_nonneg _) (Q.positive _ hsnd)
      · exact add_pos_of_pos_of_nonneg (P.positive _ hfst) (Q.hermitian_nonneg _)
/-- The actual rational zero object carries its unique bilinear polarization. -/
def zero (k : ℤ) : RationalPolarization (PureHodgeCat.zeroObject.{u} k).hodge := by
  letI : Subsingleton (Carrier (PureHodgeCat.zeroObject.{u} k).carrier) :=
    PureHodgeCat.zeroCarrier_subsingleton
  refine { form := 0
           parity_symmetry := ?_
           hodge_orthogonal := ?_
           positive_hermitian := ?_ }
  · intro x y
    simp
  · intro p
    apply Subsingleton.elim
  · constructor
    · intro x y
      simp [weilHermitian, LinearMap.BilinForm.baseChange_zero]
    · intro x hx
      exact (hx (Subsingleton.elim x 0)).elim
end RationalPolarization
end CodexAIGC.MixedHodge