import CodexAIGCExteriorGradedSigns
import CodexAIGCUpstreamExteriorWedgePairing
import Mathlib.Tactic.Linarith

/-! Prepared complement-sign product from actual exterior products.
No block-permutation parity or Hodge-star-square statement is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Module Set
namespace CodexAIGC.MixedHodge.ExteriorGradedSigns
variable {M ι : Type*} [AddCommGroup M] [Module ℝ M]
  [Fintype ι] [LinearOrder ι] {k l : ℕ}

omit [Fintype ι] in
lemma basis_mul_swap (b : Basis ι ℝ M)
    (s : powersetCard ι k) (t : powersetCard ι l) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      (-1 : ℝ)^(k*l) • (b.ExteriorAlgebra t * b.ExteriorAlgebra s) := by
  simpa only [ExteriorAlgebra.basis_apply_powersetCard,ExteriorAlgebra.ιMulti_family] using
    ιMulti_mul_swap k l (b ∘ powersetCard.ofFinEmbEquiv.symm s)
      (b ∘ powersetCard.ofFinEmbEquiv.symm t)

lemma basis_mul_top_sign (b : Basis ι ℝ M) (hkl : k+l=Fintype.card ι)
    (s : powersetCard ι k) (t : powersetCard ι l) (hst : Disjoint s.val t.val) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      powersetCard.sign s • b.ExteriorAlgebra Finset.univ := by
  have huniv : s.val ∪ t.val = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hst,hkl])
  rw [ExteriorAlgebra.basis_mul_of_disjoint b s t hst,
    ← powersetCard.sign_eq_permOfDisjoint_sign hkl s t hst]
  simp only [powersetCard.coe_disjUnion,Finset.disjUnion_eq_union,huniv]

lemma disjoint_sign_product (b : Basis ι ℝ M) (hkl : k+l=Fintype.card ι)
    (s : powersetCard ι k) (t : powersetCard ι l) (hst : Disjoint s.val t.val) :
    ((powersetCard.sign s : ℤ) : ℝ) * ((powersetCard.sign t : ℤ) : ℝ) =
      (-1 : ℝ)^(k*l) := by
  have hswap := basis_mul_swap b s t
  rw [basis_mul_top_sign b hkl s t hst,
    basis_mul_top_sign b (by omega) t s hst.symm] at hswap
  have hc : ((powersetCard.sign s : ℤ) : ℝ) =
      (-1 : ℝ)^(k*l) * ((powersetCard.sign t : ℤ) : ℝ) := by
    have h := congrArg ((b.ExteriorAlgebra).coord Finset.univ) hswap
    change (b.ExteriorAlgebra.coord Finset.univ) (((powersetCard.sign s : ℤ) : ℝ) • b.ExteriorAlgebra Finset.univ) =
      (b.ExteriorAlgebra.coord Finset.univ) ((-1 : ℝ)^(k*l) • (((powersetCard.sign t : ℤ) : ℝ) • b.ExteriorAlgebra Finset.univ)) at h
    simpa only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] using h
  rcases Int.units_eq_one_or (powersetCard.sign t) with ht | ht
  · simpa [ht] using hc
  · simp [ht] at hc ⊢
    linarith

lemma complement_sign_product (b : Basis ι ℝ M) (hkl : k+l=Fintype.card ι)
    (s : powersetCard ι k) :
    ((powersetCard.sign s : ℤ) : ℝ) *
      ((powersetCard.sign ((powersetCard.compl hkl).symm s) : ℤ) : ℝ) =
      (-1 : ℝ)^(k*l) := by
  apply disjoint_sign_product b hkl
  exact (powersetCard.disjoint_iff_eq_compl hkl).mpr (by simp)
end CodexAIGC.MixedHodge.ExteriorGradedSigns

