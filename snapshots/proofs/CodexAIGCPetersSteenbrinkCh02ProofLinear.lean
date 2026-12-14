import CodexAIGCPetersSteenbrinkCh02Statements

/-! Intermediate assertions in the proofs of 2.4, 2.12, 2.22, 2.27,
2.29 and 2.43. These assertions retain the actual maps and filtrations.
Pending theorem proofs are distinguished from undefined data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02
open CategoryTheory Ch04 NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

section Linear
variable {K U V U' V' : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']

/-- The valid transfer argument used instead of the false assertion
that every smooth surjection has injective cohomological pullback. -/
theorem injective_of_scalar_retraction (f : U →ₗ[K] V) (t : V →ₗ[K] U)
    (c : K) (hc : c ≠ 0) (h : t.comp f = c • LinearMap.id) :
    Function.Injective f := by
  intro x y hxy
  have he := congrArg t hxy
  have hx := LinearMap.congr_fun h x
  have hy := LinearMap.congr_fun h y
  change t (f x) = c • x at hx
  change t (f y) = c • y at hy
  rw [hx,hy] at he
  have hcancel := congrArg (fun z : U => c⁻¹ • z) he
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hcancel

/-- Detection of a nonzero class by a perfect pairing proves
injectivity when pullback preserves the pairing up to a nonzero degree. -/
theorem injective_of_pairing (P : U →ₗ[K] U' →ₗ[K] K)
    (Q : V →ₗ[K] V' →ₗ[K] K) (f : U →ₗ[K] V) (g : U' →ₗ[K] V')
    (c : K) (hc : c ≠ 0)
    (hP : ∀ x : U, x ≠ 0 → ∃ y : U', P x y ≠ 0)
    (hcompat : ∀ x y, Q (f x) (g y) = c * P x y) :
    Function.Injective f := by
  intro x y hxy
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨v,hv⟩ := hP (x-y) hn
  have hz := hcompat (x-y) v
  have hzero : c * P (x-y) v = 0 := by simpa [map_sub,hxy] using hz.symm
  exact (mul_ne_zero hc hv) hzero

theorem disjoint_of_injective_map (f : U →ₗ[K] V) (hf : Function.Injective f)
    (A B : Submodule K U) (C D : Submodule K V)
    (hA : A.map f ≤ C) (hB : B.map f ≤ D) (hCD : Disjoint C D) :
    Disjoint A B := by
  rw [Submodule.disjoint_def] at hCD ⊢
  intro x hxA hxB
  apply hf
  simpa using hCD (f x) (hA ⟨x,hxA,rfl⟩) (hB ⟨x,hxB,rfl⟩)

end Linear

section Pure
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {k : ℤ}

/-- 2.4: the conjugate filtration is preserved before taking
intersections. The printed image/intersection equality is unnecessary. -/
theorem p2_4_conjugate (H : RealPureHodgeStructure V k)
    (G : RealPureHodgeStructure U k) (f : V →ₗ[ℝ] U)
    (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) (q : ℤ) :
    (RealComplexification.conjSubmodule (H.hodge.step q)).map (f.baseChange ℂ) ≤
      RealComplexification.conjSubmodule (G.hodge.step q) := by
  rintro y ⟨x,hx,rfl⟩
  exact (RealPureHodgeMorphism.mk f hf).preserves_conj_step q hx

theorem p2_4_component (H : RealPureHodgeStructure V k)
    (G : RealPureHodgeStructure U k) (f : V →ₗ[ℝ] U)
    (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) (p q : ℤ) :
    (H.component p q).map (f.baseChange ℂ) ≤ G.component p q :=
  (RealPureHodgeMorphism.mk f hf).component_map_le p q

/-- 2.27: disjointness and the dimension equality together give
opposedness. No implication from disjointness alone is inserted. -/
theorem p2_27_opposed_from_dimensions
    (F : DecreasingFiltration ℂ (RealComplexification.Carrier V)) (n : ℤ)
    (hd : ∀ p, Disjoint (F.step p)
      (RealComplexification.conjSubmodule (F.step (n-p+1))))
    (hdim : ∀ p, Module.finrank ℂ (F.step p) +
      Module.finrank ℂ (RealComplexification.conjSubmodule (F.step (n-p+1))) =
        Module.finrank ℂ (RealComplexification.Carrier V)) : IsRealPure n F := by
  sorry

end Pure

/-- 2.22/2.27: E1 degeneration makes the actual truncation map
injective and identifies its image, rather than choosing an unrelated
subspace with the right dimension. -/
theorem p2_22_truncation (X : AnalyticManifold) [CompactSpace X.space]
    (h : DeRhamDegeneratesAtEOne X) (p n : ℤ) :
    let F := filteredHolomorphicDeRham X
    let inclusion := hodgeInclusion F.source F.hodge p
    let j := ((hypercohomologyComparisonFunctor X.space ℂ n).map inclusion).hom
    Function.Injective j ∧ LinearMap.range j = (putativeHodgeFiltration X n).step p := by
  sorry

/-- The tail-dimension identity used in 2.22 and in the numerical
argument of 2.27, with the actual Dolbeault cohomology groups. -/
theorem p2_27_filtration_dimension (X : AnalyticManifold) [CompactSpace X.space]
    (h : DeRhamDegeneratesAtEOne X) (p n : ℤ) :
    Module.finrank ℂ ((putativeHodgeFiltration X n).step p) =
      ∑ r ∈ (Finset.range (X.dimension+1)).filter (fun r : ℕ => p ≤ (r : ℤ)),
        Module.finrank ℂ (DolbeaultCohomology X r (n-(r : ℤ))) := by
  sorry

/-- Serre duality supplies the complementary-degree equality used
to turn the two dimension inequalities in 2.27 into equalities. -/
theorem p2_27_serre_dimensions (X : AnalyticManifold) [CompactSpace X.space]
    (p : ℕ) (hp : p ≤ X.dimension) (q : ℤ) :
    Module.finrank ℂ (DolbeaultCohomology X p q) =
      Module.finrank ℂ (DolbeaultCohomology X (X.dimension-p) ((X.dimension : ℤ)-q)) := by
  sorry

/-- Corrected index in the proof: the complementary cutoff is
n−k+p, rather than the printed n−k−p. -/
theorem p2_27_complementary_tail (X : AnalyticManifold) [CompactSpace X.space]
    (k p : ℤ) :
    (∑ r ∈ (Finset.range (X.dimension+1)).filter
        (fun r : ℕ => (X.dimension : ℤ)-k+p ≤ (r : ℤ)),
      Module.finrank ℂ (DolbeaultCohomology X r (2*(X.dimension : ℤ)-k-(r : ℤ)))) =
      ∑ r ∈ (Finset.range (X.dimension+1)).filter (fun r : ℕ => (r : ℤ) ≤ k-p),
        Module.finrank ℂ (DolbeaultCohomology X r (k-(r : ℤ))) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02
