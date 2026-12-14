import CodexAIGCKahlerPairedFrame

/-! The actual pointwise Lefschetz bracket on the entire exterior algebra,
including all cross-pair cancellations and the actual degree action. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators

section RingIdentity
variable {A : Type*} [Ring A]
theorem car_disjoint_pair (a b c d : A)
    (hbd : b * d = -(d * b)) (had : a * d = -(d * a))
    (hbc : b * c = -(c * b)) (hac : a * c = -(c * a)) :
    (a * b) * (d * c) = (d * c) * (a * b) := by
  calc
    (a * b) * (d * c) = a * (b * d) * c := by noncomm_ring
    _ = -(a * d * b * c) := by rw [hbd]; noncomm_ring
    _ = d * a * b * c := by
      rw [show a * d * b * c = (a * d) * b * c by noncomm_ring, had]
      noncomm_ring
    _ = -(d * a * c * b) := by
      rw [show d * a * b * c = d * a * (b * c) by noncomm_ring, hbc]
      noncomm_ring
    _ = (d * c) * (a * b) := by
      rw [show d * a * c * b = d * (a * c) * b by noncomm_ring, hac]
      noncomm_ring
end RingIdentity

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem frame_creation_contraction_offdiag (b : PairedFrame n M)
    {i j : Fin n × Fin 2} (hij : i ≠ j) :
    frameCreation b i * frameContraction b j = -(frameContraction b j * frameCreation b i) := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa [Ne.symm hij, add_comm] using frame_contraction_creation b j i

theorem frame_cross_pair_commutes (b : PairedFrame n M)
    {a c : Fin n} (hac : a ≠ c) :
    pairRaising b (a, 0) (a, 1) * pairLowering b (c, 0) (c, 1) =
      pairLowering b (c, 0) (c, 1) * pairRaising b (a, 0) (a, 1) := by
  have hcross (i j : Fin 2) : (a, i) ≠ (c, j) := fun h => hac (congrArg Prod.fst h)
  apply car_disjoint_pair
  · exact frame_creation_contraction_offdiag b (hcross 1 1)
  · exact frame_creation_contraction_offdiag b (hcross 0 1)
  · exact frame_creation_contraction_offdiag b (hcross 1 0)
  · exact frame_creation_contraction_offdiag b (hcross 0 0)

theorem frame_lefschetz_bracket (b : PairedFrame n M) :
    frameLefschetzRaising b * frameLefschetzLowering b -
      frameLefschetzLowering b * frameLefschetzRaising b = frameDegreeCartan b := by
  have hrow (a : Fin n) :
      pairRaising b (a, 0) (a, 1) * frameLefschetzLowering b -
        frameLefschetzLowering b * pairRaising b (a, 0) (a, 1) =
          pairCartan b (a, 0) (a, 1) := by
    rw [frameLefschetzLowering, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a]
    · exact frame_pairCartan_bracket b a
    · intro c _ hca
      exact sub_eq_zero.mpr (frame_cross_pair_commutes b (Ne.symm hca))
    · simp
  rw [frameLefschetzRaising, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun a _ => hrow a)

theorem frame_lefschetz_bracket_degree (b : PairedFrame n M)
    (k : ℕ) (x : ⋀[ℝ]^k M) :
    (frameLefschetzRaising b * frameLefschetzLowering b -
      frameLefschetzLowering b * frameLefschetzRaising b) (x : ExteriorAlgebra ℝ M) =
        ((k : ℝ) - n) • (x : ExteriorAlgebra ℝ M) := by
  rw [frame_lefschetz_bracket]
  exact frameDegreeCartan_degree b k x

end CodexAIGC.MixedHodge.KahlerCovectorOperators