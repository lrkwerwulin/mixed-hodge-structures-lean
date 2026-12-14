import CodexAIGCSl2SpectralProducts

/-! A nilpotent finite spectral product gives actual generalized eigenspaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

theorem commuting_noncommProd_pow {ι B : Type*} [Monoid B]
    (f : ι → B) (hc : ∀ i j,Commute (f i) (f j)) (s : Finset ι) (n : ℕ) :
    (s.noncommProd f (fun i _ j _ _ => hc i j))^n=
      s.noncommProd (fun i => (f i)^n) (fun i _ j _ _ => (hc i j).pow_pow n n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    have hh := s.noncommProd_commute f (fun i _ j _ _ => hc i j) (f i)
      (fun j _ => hc i j)
    rw [hh.mul_pow,ih]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem generalized_eigenspaces_span_of_spectralProduct_nilpotent {ι : Type*}
    (C : Module.End ℝ V) (s : Finset ι) (μ : ι → ℝ) (hi : Function.Injective μ)
    (hn : IsNilpotent (spectralProduct C s μ)) :
    ∃ n : ℕ,(⨆ j ∈ s,C.genEigenspace (μ j) n)=⊤ := by
  obtain ⟨n,hn⟩ := hn
  have hind : s.SupIndep (fun j => LinearMap.ker ((spectralFactor C (μ j))^n)) := by
    simpa only [spectralFactor,Algebra.algebraMap_eq_smul_one,Module.End.genEigenspace_nat,
      Function.comp_def] using (C.independent_genEigenspace n |>.comp hi).supIndep' s
  have hk := LinearMap.ker_noncommProd_eq_of_supIndep_ker s
    (fun i _ j _ _ => (spectralFactor_commute C (μ i) (μ j)).pow_pow n n) hind
  rw [← commuting_noncommProd_pow (fun j => spectralFactor C (μ j))
      (fun i j => spectralFactor_commute C (μ i) (μ j)) s n] at hk
  change LinearMap.ker ((spectralProduct C s μ)^n)=_ at hk
  rw [hn,LinearMap.ker_zero] at hk
  refine ⟨n,?_⟩
  simpa only [spectralFactor,Algebra.algebraMap_eq_smul_one,Module.End.genEigenspace_nat] using hk.symm

end CodexAIGC.MixedHodge.Sl2Lefschetz
