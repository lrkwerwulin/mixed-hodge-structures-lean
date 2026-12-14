import CodexAIGCGenericWeightedCohomologyFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

theorem weightedCohomology_inverse_step {C D : BoundedWeightedCochain K}
    (g : C ⟶ D) (hg : filteredQuasiIso g) (n a : ℤ) :
    letI := filteredQuasiIso_inverted_weightedCohomology n g hg
    ((D.weighted.cohomologyWeight n).step a).map
      (inv ((weightedCohomologyFunctor n).map g)).hom =
        (C.weighted.cohomologyWeight n).step a := by
  letI := filteredQuasiIso_inverted_weightedCohomology n g hg
  have hf : ((C.weighted.cohomologyWeight n).step a).map
      ((weightedCohomologyFunctor n).map g).hom =
        (D.weighted.cohomologyWeight n).step a := by
    rw [weightedCohomologyFunctor_map]
    exact (filteredQuasiIso_cohomology_bijective_strict g hg n).2 a
  have hc : (inv ((weightedCohomologyFunctor n).map g)).hom.comp
      ((weightedCohomologyFunctor n).map g).hom = LinearMap.id := by
    exact congrArg ModuleCat.Hom.hom (IsIso.hom_inv_id ((weightedCohomologyFunctor n).map g))
  rw [← hf,← Submodule.map_comp,hc]
  simp

theorem chain_weightedCohomology_step {s : Shape} {C D : BoundedWeightedCochain K}
    (c : Chain (filteredQuasiIso (K:=K)) s C D) (n a : ℤ) :
    ((C.weighted.cohomologyWeight n).step a).map
      (c.toIso (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)).hom.hom =
        (D.weighted.cohomologyWeight n).step a := by
  induction c with
  | nil X => simp [Chain.toIso]
  | @forward s X M Y f hf tail ih =>
    letI := filteredQuasiIso_inverted_weightedCohomology n f hf
    change ((X.weighted.cohomologyWeight n).step a).map
      (((tail.toIso (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)).hom.hom).comp
        ((weightedCohomologyFunctor n).map f).hom) = _
    have hfm : ((X.weighted.cohomologyWeight n).step a).map
        ((weightedCohomologyFunctor n).map f).hom =
          (M.weighted.cohomologyWeight n).step a := by
      rw [weightedCohomologyFunctor_map]
      exact (filteredQuasiIso_cohomology_bijective_strict f hf n).2 a
    rw [Submodule.map_comp,hfm,ih]
  | @backward s X M Y f hf tail ih =>
    letI := filteredQuasiIso_inverted_weightedCohomology n f hf
    change ((X.weighted.cohomologyWeight n).step a).map
      (((tail.toIso (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)).hom.hom).comp
        (inv ((weightedCohomologyFunctor n).map f)).hom) = _
    rw [Submodule.map_comp,weightedCohomology_inverse_step f hf n a,ih]


theorem pseudo_weightedCohomology_preserves {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (n a : ℤ) :
    ((C.weighted.cohomologyWeight n).step a).map
      (b.realize (weightedCohomologyFunctor n)
        (filteredQuasiIso_inverted_weightedCohomology n)).hom ≤
          (D.weighted.cohomologyWeight n).step a := by
  have hf : ((C.weighted.cohomologyWeight n).step a).map
      ((weightedCohomologyFunctor n).map b.first).hom ≤
        (b.intermediate.weighted.cohomologyWeight n).step a := by
    rw [weightedCohomologyFunctor_map]
    exact b.first.cohomologyLinear_preserves_weight n a
  change ((C.weighted.cohomologyWeight n).step a).map
    (((b.tail.toIso (weightedCohomologyFunctor n)
      (filteredQuasiIso_inverted_weightedCohomology n)).hom.hom).comp
        ((weightedCohomologyFunctor n).map b.first).hom) ≤ _
  rw [Submodule.map_comp]
  exact (Submodule.map_mono hf).trans_eq (chain_weightedCohomology_step b.tail n a)

end CodexAIGC.MixedHodge.BoundedWeightedCochain