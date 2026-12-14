import CodexAIGCNativeSheafFilteredComplexData
import Mathlib.Data.Set.Finite.Lattice

/-! Prepared and unverified: the degree-dependent bounds of an actual
native filtration give bounds on any finite collection of degrees. The
lower and upper propagation are derived from actual monomorphic layer
inclusions. No bound uniform over all degrees is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
variable {R : Type} [CommRing R] {X : TopCat} {K : Complex R X}

theorem Increasing.zeroStep_of_le (W : Increasing R X K) (n a b : ℤ)
    (hab : a ≤ b) (hb : IsZero ((W.step b : Complex R X).X n)) :
    IsZero ((W.step a : Complex R X).X n) :=
  IsZero.of_mono ((Subobject.ofLE (W.step a) (W.step b) (W.monotone hab)).f n) hb

theorem Increasing.isoStep_of_le (W : Increasing R X K) (n a b : ℤ)
    (hab : a ≤ b) [IsIso ((W.step a).arrow.f n)] :
    IsIso ((W.step b).arrow.f n) := by
  have h := congrArg (fun f => f.f n) (Subobject.ofLE_arrow (W.monotone hab))
  change (Subobject.ofLE (W.step a) (W.step b) (W.monotone hab)).f n ≫
    (W.step b).arrow.f n = (W.step a).arrow.f n at h
  letI : Epi ((W.step b).arrow.f n) := epi_of_epi_fac h
  exact isIso_of_mono_of_epi _

theorem Increasing.finite_degree_lower (W : Increasing R X K) (s : Finset ℤ) :
    ∃ a : ℤ, ∀ n ∈ s, IsZero ((W.step a : Complex R X).X n) := by
  classical
  choose b hb using W.degree_lower
  obtain ⟨a, ha⟩ := (s.finite_toSet.image b).bddBelow
  refine ⟨a, fun n hn => W.zeroStep_of_le n a (b n) ?_ (hb n)⟩
  exact ha ⟨n, hn, rfl⟩

theorem Increasing.finite_degree_upper (W : Increasing R X K) (s : Finset ℤ) :
    ∃ a : ℤ, ∀ n ∈ s, IsIso ((W.step a).arrow.f n) := by
  classical
  choose b hb using W.degree_upper
  obtain ⟨a, ha⟩ := (s.finite_toSet.image b).bddAbove
  refine ⟨a, fun n hn => ?_⟩
  letI := hb n
  exact W.isoStep_of_le n (b n) a (ha ⟨n, hn, rfl⟩)

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
