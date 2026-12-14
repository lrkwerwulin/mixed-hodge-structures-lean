import CodexAIGCAlternatingCoordinateIndependence
import CodexAIGCCoordinatePoleIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.LogCoordinateBasis
open AlternatingCoordinateExpansion CoordinatePoleIdentity ComplexAlternatingWedge
attribute [local instance] Classical.propDecidable

def scale {d : ℕ} (S : Finset (Fin d)) (z : E d) (i : Fin d) : ℂ :=
  if i ∈ S then (z i)⁻¹ else 1

def factor {d p : ℕ} (S : Finset (Fin d)) (z : E d) (J : SortedIndex d p) : ℂ :=
  ∏ j, scale S z (J.val j)

def value {d p : ℕ} (S : Finset (Fin d)) (z : E d) (J : SortedIndex d p)
    (v : Fin p → E d) : ℂ := Matrix.det (fun i j => scale S z (J.val i) * v j (J.val i))

def omitted {d p : ℕ} (S : Finset (Fin d)) (J : SortedIndex d p) : Finset (Fin d) :=
  S.filter (fun i => i ∉ Set.range J.val)

theorem value_factor {d p : ℕ} (S : Finset (Fin d)) (z : E d) (J : SortedIndex d p)
    (v : Fin p → E d) :
    value S z J v = factor S z J * Matrix.det (fun i j => v j (J.val i)) :=
  Matrix.det_mul_column (fun i => scale S z (J.val i)) (fun i j => v j (J.val i))

theorem factor_nonzero {d p : ℕ} (S : Finset (Fin d)) (z : E d)
    (hz : product S z ≠ 0) (J : SortedIndex d p) : factor S z J ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  by_cases h : J.val j ∈ S
  · simp only [scale,if_pos h]
    exact inv_ne_zero (Finset.prod_ne_zero_iff.mp hz (J.val j) h)
  · simp only [scale,if_neg h]
    exact one_ne_zero

theorem factor_product {d p : ℕ} (S : Finset (Fin d)) (z : E d)
    (hz : product S z ≠ 0) (J : SortedIndex d p) :
    product S z * factor S z J = product (omitted S J) z := by
  let T : Finset (Fin d) := Finset.univ.image J.val
  have hT : T.filter (fun i => i ∈ S) = S.filter (fun i => i ∈ Set.range J.val) := by
    ext i
    simp only [T,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]
    exact and_comm
  have hf : factor S z J = (product (S.filter (fun i => i ∈ Set.range J.val)) z)⁻¹ := by
    calc
      factor S z J = ∏ i ∈ T, scale S z i := by
        dsimp only [factor,T]
        rw [Finset.prod_image J.property.injective.injOn]
      _ = ∏ i ∈ T.filter (fun i => i ∈ S), (z i)⁻¹ := by
        rw [Finset.prod_filter]
        rfl
      _ = (product (S.filter (fun i => i ∈ Set.range J.val)) z)⁻¹ := by
        rw [hT,Finset.prod_inv_distrib]
        rfl
  have hsplit : product S z = product (S.filter (fun i => i ∈ Set.range J.val)) z *
      product (omitted S J) z :=
    (Finset.prod_filter_mul_prod_filter_not S (fun i => i ∈ Set.range J.val) z).symm
  have hn : product (S.filter (fun i => i ∈ Set.range J.val)) z ≠ 0 :=
    (mul_ne_zero_iff.mp (hsplit ▸ hz)).1
  rw [hf,hsplit,mul_right_comm,mul_inv_cancel₀ hn,one_mul]

theorem determinant_sorted_basis {d p : ℕ} (J K : SortedIndex d p) :
    Matrix.det (fun i j => (Pi.single (K.val j) (1 : ℂ) : E d) (J.val i)) =
      if J=K then (1 : ℂ) else 0 := by
  have h := AlternatingCoordinateIndependence.determinant_basis
    (sortedEquiv d p J) (sortedEquiv d p K)
  simpa only [determinant,enumerate_sorted,(sortedEquiv d p).injective.eq_iff] using h

theorem value_basis {d p : ℕ} (S : Finset (Fin d)) (z : E d) (J K : SortedIndex d p) :
    value S z J (fun j => Pi.single (K.val j) 1) =
      if J=K then factor S z J else 0 := by
  rw [value_factor,determinant_sorted_basis]
  by_cases h : J=K <;> simp only [h,if_true,if_false,mul_one,mul_zero]

theorem unique {d p : ℕ} (S : Finset (Fin d)) (z : E d) (hz : product S z ≠ 0)
    (f g : SortedIndex d p → ℂ)
    (he : ∀ v : Fin p → E d, (∑ J, f J * value S z J v) = ∑ J, g J * value S z J v) :
    f=g := by
  funext J
  have h := he (fun j => Pi.single (J.val j) 1)
  have hg : f J * factor S z J = g J * factor S z J := by
    simpa only [value_basis,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h
  exact mul_right_cancel₀ (factor_nonzero S z hz J) hg

theorem expansion {d p : ℕ} (S : Finset (Fin d)) (z : E d) (hz : product S z ≠ 0)
    (A B : Alt p (E d)) (f : SortedIndex d p → ℂ)
    (hB : B = product S z • A)
    (hcoef : ∀ J, B (fun j => Pi.single (J.val j) 1) = product (omitted S J) z * f J)
    (v : Fin p → E d) : A v = ∑ J, f J * value S z J v := by
  apply mul_left_cancel₀ hz
  calc
    product S z * A v = B v := by rw [hB]; rfl
    _ = ∑ J : SortedIndex d p,
        B (fun j => Pi.single (J.val j) 1) * Matrix.det (fun i j => v j (J.val i)) :=
      sorted_expansion B.toAlternatingMap v
    _ = ∑ J : SortedIndex d p, product S z * (f J * value S z J v) := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [hcoef J,value_factor,← factor_product S z hz J]
      ring
    _ = product S z * ∑ J : SortedIndex d p, f J * value S z J v :=
      (Finset.mul_sum _ _ _).symm

end CodexAIGC.LogCoordinateBasis
