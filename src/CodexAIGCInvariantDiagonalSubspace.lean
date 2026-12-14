import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Actual invariant subspaces of an operator with a genuine eigenbasis split
into intersections with its eigenspaces. No diagonalizability assumption is
inserted into a geometric structure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.InvariantDiagonalSubspace
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem eigenbasis_maxGenEigenspace_eq {ι : Type*}
    (basis : Module.Basis ι K V) (B : Module.End K V) (ν : ι → K)
    (hB : ∀ i, B (basis i) = ν i • basis i) (μ : K) :
    B.maxGenEigenspace μ = B.eigenspace μ := by
  classical
  have hc (i : ι) (x : V) :
      basis.repr ((B - μ • (1 : Module.End K V)) x) i =
        (ν i - μ) * basis.repr x i := by
    let c : V →ₗ[K] K := (Finsupp.lapply i).comp basis.repr.toLinearMap
    have he : c.comp (B - μ • (1 : Module.End K V)) = (ν i - μ) • c := by
      apply basis.ext
      intro j
      simp [c, hB, Finsupp.single_apply]
      split_ifs with hij
      · subst j; ring
      · simp
    exact LinearMap.congr_fun he x
  have hp (n : ℕ) (i : ι) (x : V) :
      basis.repr (((B - μ • (1 : Module.End K V)) ^ n) x) i =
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


/-- A stable subspace is the sum of its actual intersections with ordinary
spectral spaces; generalized spaces of the restriction are computed inside
those of the original diagonal operator. -/
theorem iSup_inf_eigenspace_eq [IsAlgClosed K] [FiniteDimensional K V]
    {ι : Type*} (basis : Module.Basis ι K V) (T : Module.End K V) (ν : ι → K)
    (hT : ∀ i,T (basis i)=ν i • basis i) (D : Submodule K V)
    (hD : ∀ x ∈ D,T x ∈ D) :
    (⨆ μ : K,D ⊓ T.eigenspace μ)=D := by
  have he (μ : K) : D ⊓ T.eigenspace μ =
      (Module.End.maxGenEigenspace (T.restrict hD) μ).map D.subtype := by
    rw [← eigenbasis_maxGenEigenspace_eq basis T ν hT μ]
    exact D.inf_genEigenspace T hD
  simp_rw [he]
  rw [← Submodule.map_iSup,Module.End.iSup_maxGenEigenspace_eq_top,
    Submodule.map_top,Submodule.range_subtype]

end CodexAIGC.MixedHodge.InvariantDiagonalSubspace