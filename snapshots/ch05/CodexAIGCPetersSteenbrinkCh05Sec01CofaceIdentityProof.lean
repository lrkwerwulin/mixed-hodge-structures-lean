import CodexAIGCPetersSteenbrinkCh05Sec01GodementStatements

/-!
# Peters–Steenbrink V §5.1.2: real semisimplicial coface identity

The semisimplicial face maps are defined by order embeddings.
This proof uses the actual faithful functor from SemiSimplexCategory
to SimplexCategory and mathlib's proved cosimplicial relations.

It is the combinatorial prerequisite for removing the sorry in
GodementSemiSimplicialModel.alternating_sq_zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory Opposite
open CategoryTheory.Preadditive
open Simplicial
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

/-- Faithfully transported ordinary cosimplicial coface law,
for STRICT face embeddings in the semi-simplex category. -/
theorem semiFace_comp_semiFace (n : ℕ)
    {i j : Fin (n+2)} (h : i ≤ j) :
    semiFace n i ≫ semiFace (n+1) j.succ =
      semiFace n j ≫ semiFace (n+1) (Fin.castSucc i) := by
  apply SemiSimplexCategory.toSimplexCategory.map_injective
  simp only [Functor.map_comp, semiFace,
    SemiSimplexCategory.toSimplexCategory_map_homOfMono]
  exact SimplexCategory.δ_comp_δ h

/-- Alternating semisimplicial cofaces square to zero,
using the actual strictly-increasing face map functor.
This removes a *combinatorial* proof obligation of equation (V–5). -/
theorem alternating_sq_zero_via_semiFace
    (R : Type) [CommRing R]
    (X : SemiSimplexCategoryᵒᵖ ⥤ TopCat)
    (G : GodementSemiSimplicialModel R X) (n : ℕ) :
    GodementSemiSimplicialModel.alternating R X G n ≫
      GodementSemiSimplicialModel.alternating R X G (n+1) = 0 := by
  simp only [GodementSemiSimplicialModel.alternating]
  rw [sum_comp]
  simp only [comp_sum, ← Finset.sum_product']
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2
      (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),
      ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using!
        congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    dsimp
    simp only [zsmul_comp, comp_zsmul, smul_smul, ← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, pow_add, pow_one, mul_neg, neg_neg, mul_one]
      simp only [Fin.val_castLT, neg_mul, neg_neg]
      ring
    · dsimp [GodementSemiSimplicialModel.coface]
      simp only [← Functor.map_comp]
      congr 1
      let j' : Fin (n+2) := Fin.castLT j
        (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt i))
      have hj : Fin.castSucc j' = j := by ext; rfl
      have hji : j' ≤ i := by
        simpa [j', Fin.le_iff_val_le_val] using
          (Finset.mem_filter.mp hij).right
      change semiFace n i ≫ semiFace (n+1) j =
        semiFace n j' ≫ semiFace (n+1) i.succ
      rw [← hj]
      exact (semiFace_comp_semiFace n hji).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
