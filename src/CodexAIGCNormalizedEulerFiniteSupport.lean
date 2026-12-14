import CodexAIGCNormalizedEulerE2Weights

/-! Finite E1 support actually implies finite total-cohomology support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge

namespace IncreasingFiltration
 theorem subsingleton_of_graded_subsingleton {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (W : IncreasingFiltration K V)
    (hz : ∀ k, Subsingleton (W.Graded k)) : Subsingleton V := by
  have hdown : ∀ k, W.step k ≤ W.step (k-1) := by
    intro k x hx
    letI : Subsingleton (GradedQuotient (W.step k) (W.step (k-1))) := hz k
    exact (Submodule.Quotient.mk_eq_zero (relativeSubspace (W.step k) (W.step (k-1)))).mp
      (Subsingleton.elim (gradedClass (W.step k) (W.step (k-1)) ⟨x,hx⟩) 0)
  obtain ⟨a,b,ha,hb⟩ := W.bounded
  have hn : ∀ N : ℕ, W.step (a+N)=⊥ := by
    intro N
    induction N with
    | zero => simpa using ha
    | succ N ih =>
      apply eq_bot_iff.mpr
      have h := hdown (a+(↑(N+1):ℤ))
      have he : a+(↑(N+1):ℤ)-1=a+N := by omega
      rw [he,ih] at h
      exact h
  let N := (b-a).toNat
  have hzero : ∀ x : V, x=0 := by
    intro x
    have hx : x ∈ W.step b := by rw [hb]; trivial
    have hba : b≤a+N := by dsimp [N]; omega
    have hx' := W.monotone hba hx
    rw [hn N] at hx'
    exact hx'
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
end IncreasingFiltration

namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

/-- Total finite support is derived through the actual E2/weight comparison. -/
def FiniteEOneSupport.toCohomologySupport (S : H.FiniteEOneSupport) :
    H.FiniteCohomologySupport where
  degrees := S.indices.image Prod.snd
  outside_zero n hn := by
    apply (H.cohomologyMixed n).weight.subsingleton_of_graded_subsingleton
    intro k
    apply H.totalGraded_subsingleton_outside S n k
    intro hk
    obtain ⟨i,hi,_⟩ := Finset.mem_image.mp hk
    obtain ⟨his,hin⟩ := Finset.mem_filter.mp hi
    apply hn
    exact Finset.mem_image.mpr ⟨i,his,hin⟩

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
