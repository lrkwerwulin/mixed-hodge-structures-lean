import CodexAIGCSl2CollectedWeightDecomposition

/-! The source initially uses generalized weight spaces. The actual derived
Cartan eigenbasis proves that these are ordinary eigenspaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem eigenbasis_maxGenEigenspace_eq {ι : Type*}
    (basis : Module.Basis ι ℝ V) (B : Module.End ℝ V) (ν : ι → ℝ)
    (hB : ∀ i, B (basis i) = ν i • basis i) (μ : ℝ) :
    B.maxGenEigenspace μ = B.eigenspace μ := by
  classical
  have hc (i : ι) (x : V) :
      basis.repr ((B - μ • (1 : Module.End ℝ V)) x) i =
        (ν i - μ) * basis.repr x i := by
    let c : V →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp basis.repr.toLinearMap
    have he : c.comp (B - μ • (1 : Module.End ℝ V)) = (ν i - μ) • c := by
      apply basis.ext
      intro j
      simp [c, hB, Finsupp.single_apply]
      split_ifs with hij
      · subst j; ring
      · simp
    exact LinearMap.congr_fun he x
  have hp (n : ℕ) (i : ι) (x : V) :
      basis.repr (((B - μ • (1 : Module.End ℝ V)) ^ n) x) i =
        (ν i - μ) ^ n * basis.repr x i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hc, ih, pow_succ']; ring
  apply le_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := (B.mem_maxGenEigenspace μ x).mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    apply basis.repr.injective
    ext i
    have hz : (ν i - μ) ^ n * basis.repr x i = 0 := by
      rw [← hp, hn]; simp
    have hz' : (ν i - μ) * basis.repr x i = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · have hd : ν i - μ = 0 := by
          by_contra hd
          exact (pow_ne_zero n hd) h
        simp [hd]
      · simp [h]
    have h := hc i x
    have he : basis.repr (B x) i - μ * basis.repr x i = 0 := by
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        hz'] using h
    simpa using sub_eq_zero.mp he
  · exact B.eigenspace_le_maxGenEigenspace

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_maxGenEigenspace_eq_eigenspace (μ : ℝ) :
    (LieModule.toEnd ℝ RealSl2 V b).maxGenEigenspace μ =
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ :=
  eigenbasis_maxGenEigenspace_eq (collectedPrimitiveBasis (V := V)) _
    (collectedPrimitiveWeight (V := V)) collectedPrimitiveBasis_cartan μ

end CodexAIGC.MixedHodge.Sl2Lefschetz

