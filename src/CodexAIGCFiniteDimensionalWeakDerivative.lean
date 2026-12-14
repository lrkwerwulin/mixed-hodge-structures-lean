import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! In finite dimension a separating family of actual linear functionals
detects vector-valued derivatives. No differentiability of the curve is
assumed before deriving it from its scalar evaluations. -/
noncomputable section
namespace CodexAIGC.MixedHodge
abbrev CanonicalRealDerivativeAt (f : ℝ → ℝ) (d t : ℝ) : Prop :=
  @HasDerivAt ℝ inferInstance ℝ Real.normedAddCommGroup.toAddCommGroup
    NormedField.toNormedSpace.toModule inferInstance inferInstance f d t

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem separating_functionals_span (φ : ι → Module.Dual ℝ V)
    (hsep : ∀ x : V, (∀ i, φ i x = 0) → x = 0) :
    Submodule.span ℝ (Set.range φ) = ⊤ := by
  let S := Submodule.span ℝ (Set.range φ)
  have hS : S.dualCoannihilator = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply hsep x
    intro i
    exact (Submodule.mem_dualCoannihilator x).mp hx (φ i)
      (Submodule.subset_span ⟨i, rfl⟩)
  have hd : S.dualCoannihilator.dualAnnihilator = S :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [hS, Submodule.dualAnnihilator_bot] at hd
  exact hd.symm

theorem hasDerivAt_of_separating_functionals (φ : ι → Module.Dual ℝ V)
    (hsep : ∀ x : V, (∀ i, φ i x = 0) → x = 0)
    (f : ℝ → V) (d : V) (t : ℝ)
    (hφ : ∀ i, CanonicalRealDerivativeAt (fun s : ℝ => φ i (f s)) (φ i d) t) :
    HasDerivAt f d t := by
  classical
  have hall (ψ : Module.Dual ℝ V) :
      CanonicalRealDerivativeAt (fun s : ℝ => ψ (f s)) (ψ d) t := by
    have hm : ψ ∈ Submodule.span ℝ (Set.range φ) := by
      rw [separating_functionals_span φ hsep]
      trivial
    refine Submodule.span_induction (p := fun ψ _ =>
      CanonicalRealDerivativeAt (fun s : ℝ => ψ (f s)) (ψ d) t) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      exact hφ i
    · simpa using hasDerivAt_const t (0 : ℝ)
    · intro ψ χ _ _ hψ hχ
      convert hψ.add hχ using 1
      · ext s; simp only [LinearMap.add_apply, Pi.add_apply]
      · simp only [LinearMap.add_apply]
    · intro c ψ _ hψ
      convert hψ.const_mul c using 1
      · ext s; simp only [LinearMap.smul_apply, smul_eq_mul]
      · simp only [LinearMap.smul_apply, smul_eq_mul]
  let b := Module.finBasis ℝ V
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hall (b.coord i)).smul_const (b i))
  simpa only [Module.Basis.coord_apply, b.sum_repr] using hs

end CodexAIGC.MixedHodge


