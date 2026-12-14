import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Generic long-exact-sequence direction: an actual short exact sequence
of nonnegative chain complexes with acyclic quotient has QI first map.
The acyclicity premise is only an intermediate algebraic helper input. -/
noncomputable section
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.RelativeAcyclicQuasiIso
variable {A : Type*} [Category* A] [Abelian A]
  {S : ShortComplex (ChainComplex A ℕ)}

lemma quasiIso_of_acyclic_quotient (hS : S.ShortExact) (hQ : S.X₃.Acyclic) :
    QuasiIso S.f := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz : IsZero (S.X₃.homology n) :=
    (exactAt_iff_isZero_homology _ _).mp (hQ n)
  letI : Epi (homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f (hz.eq_of_tgt _ _)
  have hz' : IsZero (S.X₃.homology (n+1)) :=
    (exactAt_iff_isZero_homology _ _).mp (hQ (n+1))
  letI : Mono (homologyMap S.f n) :=
    (hS.homology_exact₁ (n+1) n (by simp)).mono_g (hz'.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

end CodexAIGC.MixedHodge.RelativeAcyclicQuasiIso


