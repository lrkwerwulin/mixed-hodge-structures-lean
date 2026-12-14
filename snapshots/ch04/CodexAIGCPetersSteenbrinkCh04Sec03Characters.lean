import CodexAIGCCh04HolomorphicHypercohomology
import CodexAIGCCoefficientTateComponents
import CodexAIGCPetersSteenbrinkCh04Sec03RationalResidue
import CodexAIGCCoefficientTateTensorNormalization
import CodexAIGCCoefficientPureGrothendieckRing
import CodexAIGCFieldMixedGrothendieckGroup
import CodexAIGCCompactStratumOrdinaryFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

def ordinaryDeRhamFiltered (X : AnalyticManifold) :
    SingleFilteredSheafComplex (X := X.space) where
  source := holomorphicPlus X
  hodge := {
    step := stupidSubcomplex (holomorphicDeRham X)
    antitone := by
      intro p q hpq
      exact CodexAIGC.SubcomplexOfDegreeSubobjects.stupid_antitone p q hpq
        (stupidSubcomplex (holomorphicDeRham X) p) (stupidSubcomplex (holomorphicDeRham X) q)
        (Classical.choose_spec (exists_stupidSubcomplex (holomorphicDeRham X) p))
        (Classical.choose_spec (exists_stupidSubcomplex (holomorphicDeRham X) q))
    degree_lower := by
      intro n
      exact ⟨n, (Classical.choose_spec
        (exists_stupidSubcomplex (holomorphicDeRham X) n) n).1 le_rfl⟩
    degree_upper := by
      intro n
      exact ⟨n+1, (Classical.choose_spec
        (exists_stupidSubcomplex (holomorphicDeRham X) (n+1)) n).2 (by omega)⟩ }

theorem stratumCohomology_finite {U : SmoothVariety}
    (C : GoodCompactification U) (m : ℕ) (k : ℤ) :
    Module.Finite ℚ (ordinaryCohomology ℚ
      (multipleIntersectionModel C.divisor.analytic m).analytic.space k) := by
  letI : CompactSpace C.ambient.analytic.space := C.compact
  exact CodexAIGC.MixedHodge.ContinuousSingular.compactStratum_ordinaryCohomologyFinite
    ℚ C.divisor.analytic m k

def stratumDeRhamComparison {U : SmoothVariety}
    (C : GoodCompactification U) (m : ℕ) (k : ℤ) :
    ℂ ⊗[ℚ] (ordinaryCohomology ℚ (multipleIntersectionModel C.divisor.analytic m).analytic.space k)
      →ₗ[ℂ] hypercohomology ℂ (multipleIntersectionModel C.divisor.analytic m).analytic.space
        (holomorphicPlus (multipleIntersectionModel C.divisor.analytic m).analytic) k :=
  ((ordinaryHolomorphicHyperIso (multipleIntersectionModel C.divisor.analytic m).analytic k).hom.hom).comp
    (ordinaryComplexification (multipleIntersectionModel C.divisor.analytic m).analytic.space k)

theorem exists_stratumPureHodge {U : SmoothVariety}
    (C : GoodCompactification U) (m : ℕ) (k : ℤ) :
    letI := stratumCohomology_finite C m k
    ∃ H : CoefficientHodgeStructure ℚ
      (ordinaryCohomology ℚ (multipleIntersectionModel C.divisor.analytic m).analytic.space k),
      H.IsWeight k ∧ ∀ p : ℤ, H.hodge.step p =
        (((ordinaryDeRhamFiltered
          (multipleIntersectionModel C.divisor.analytic m).analytic).hypercohomologyHodge k).step p).comap
            (stratumDeRhamComparison C m k) := by sorry

def stratumPureHodgeCat {U : SmoothVariety}
    (C : GoodCompactification U) (m : ℕ) (k : ℤ) : CoefficientHodgeCat ℚ where
  carrier := ordinaryCohomology ℚ (multipleIntersectionModel C.divisor.analytic m).analytic.space k
  finite := stratumCohomology_finite C m k
  hodge := Classical.choose (exists_stratumPureHodge C m k)

def rationalTateHodgeCat (w : ℤ) : CoefficientHodgeCat ℚ where
  carrier := ModuleCat.of ℚ (TateComplexLattice.Carrier ℚ w)
  finite := by infer_instance
  hodge := TateComplexLattice.hodge ℚ w

def twistedStratumHodgeCat {U : SmoothVariety}
    (C : GoodCompactification U) (m q : ℕ) : CoefficientHodgeCat ℚ :=
  CoefficientHodgeCat.tensorObject (stratumPureHodgeCat C m q) (rationalTateHodgeCat (-(m : ℤ)))

theorem rationalGradedMate_isIso {U : SmoothVariety}
    (C : GoodCompactification U) (m : ℕ) (k : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate C.ambient.analytic.space (algebraMap ℚ ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
      ((hodgeDeRhamBeta C.divisor.analytic (algebraMap ℚ ℂ)).graded m) k) := by sorry

def eOneHodgeComparison {U : SmoothVariety}
    (C : GoodCompactification U) (m q : ℕ) :
    ℂ ⊗[ℚ] ((rationalWeightComplex C.divisor.analytic).weighted.SpectralPage 1 m (m+q))
      →ₗ[ℂ] hypercohomology ℂ C.ambient.analytic.space
        (weightedGradedPlus (logBifiltered C.divisor.analytic).weightFrontend m) (m+q) :=
  (NativeFieldSheafHodgeComplexData.cohomologyEquiv
    (D := (logBifiltered C.divisor.analytic).gradedSingleFilteredSheafComplex m)
    ((hodgeDeRhamBeta C.divisor.analytic (algebraMap ℚ ℂ)).graded m)
    (rationalGradedMate_isIso C m) (m+q)).toLinearMap.comp
      ((rationalEOneHyperIso C.divisor.analytic m q).hom.hom.baseChange ℂ)

theorem eOneCohomology_finite {U : SmoothVariety} (C : GoodCompactification U) (m q : ℕ) :
    Module.Finite ℚ ((rationalWeightComplex C.divisor.analytic).weighted.SpectralPage 1 m (m+q)) :=
  by
    letI := stratumCohomology_finite C m q
    let e := (rationalWeightResidueEquiv C.divisor.analytic m q).trans
      (RationalTateTensor.basisEquiv ℚ (-(m : ℤ))
        (ordinaryCohomology ℚ (multipleIntersectionModel C.divisor.analytic m).analytic.space q))
    exact Module.Finite.of_injective e.toLinearMap e.injective

theorem exists_eOnePureHodge {U : SmoothVariety}
    (C : GoodCompactification U) (m q : ℕ) :
    letI := eOneCohomology_finite C m q
    ∃ H : CoefficientHodgeStructure ℚ
      ((rationalWeightComplex C.divisor.analytic).weighted.SpectralPage 1 m (m+q)),
      H.IsWeight ((q : ℤ)+2*(m : ℤ)) ∧ ∀ p : ℤ, H.hodge.step p =
        ((((logBifiltered C.divisor.analytic).gradedSingleFilteredSheafComplex m).hypercohomologyHodge (m+q)).step p).comap (eOneHodgeComparison C m q) := by sorry

def eOnePureHodgeCat {U : SmoothVariety} (C : GoodCompactification U) (m q : ℕ) :
    CoefficientHodgeCat ℚ where
  carrier := ModuleCat.of ℚ ((rationalWeightComplex C.divisor.analytic).weighted.SpectralPage 1 m (m+q))
  finite := eOneCohomology_finite C m q
  hodge := Classical.choose (exists_eOnePureHodge C m q)

def residueToNativeTensor {U : SmoothVariety} (C : GoodCompactification U) (m q : ℕ) :
    TwistedCohomology ℚ (multipleIntersectionModel C.divisor.analytic m).analytic.space q (-(m : ℤ))
      →ₗ[ℚ] (twistedStratumHodgeCat C m q).carrier :=
  (CoefficientTate.basisEquiv
    (V := ordinaryCohomology ℚ (multipleIntersectionModel C.divisor.analytic m).analytic.space q)
    (-(m : ℤ)) (algebraMap ℚ ℂ).injective).symm.toLinearMap.comp
      (RationalTateTensor.basisEquiv ℚ (-(m : ℤ))
        (ordinaryCohomology ℚ (multipleIntersectionModel C.divisor.analytic m).analytic.space q)).toLinearMap

/-- The actual residue, with its canonical Tate basis normalization, is a Hodge isomorphism. -/
theorem lemma_4_9_3_residue_hodge_isomorphism {U : SmoothVariety}
    (C : GoodCompactification U) (m q : ℕ) :
    ∃ e : eOnePureHodgeCat C m q ≅ twistedStratumHodgeCat C m q,
      (CoefficientHodgeCat.forget ℚ).map e.hom =
        ModuleCat.ofHom ((residueToNativeTensor C m q).comp
          (rationalWeightResidueEquiv C.divisor.analytic m q).toLinearMap) := by sorry

def cohomologyMixedHodgeCat {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    FieldMixedHodgeCat ℚ where
  carrier := ordinaryCohomology ℚ (TopCat.of C.divisor.analytic.openComplement) k
  finite := complementCohomologyFinite C k
  hodge := cohomologyMHS C k

def lefschetzClass : CoefficientPureGrothendieckGroup ℚ :=
  CoefficientPureGrothendieckGroup.objectClass ℚ (rationalTateHodgeCat (-1))

def stratumHodgeEuler {U : SmoothVariety} (C : GoodCompactification U) (m : ℕ) :
    CoefficientPureGrothendieckGroup ℚ :=
  ∑ q ∈ Finset.range (2*C.ambient.analytic.dimension+1),
    (-1 : ℤ)^q • CoefficientPureGrothendieckGroup.objectClass ℚ (stratumPureHodgeCat C m q)

def gradedHodgeComplexEuler {U : SmoothVariety} (C : GoodCompactification U) (m : ℕ) :
    CoefficientPureGrothendieckGroup ℚ :=
  ∑ q ∈ Finset.range (2*C.ambient.analytic.dimension+1),
    (-1 : ℤ)^(m+q) • CoefficientPureGrothendieckGroup.objectClass ℚ (eOnePureHodgeCat C m q)

/-- Lemma 4.9(4), in the existing full pure-Hodge Grothendieck tensor ring. -/
theorem lemma_4_9_4 {U : SmoothVariety} (C : GoodCompactification U) (m : ℕ) :
    gradedHodgeComplexEuler C m = (-1 : ℤ)^m • (stratumHodgeEuler C m * lefschetzClass^m) := by sorry

def openHodgeEuler {U : SmoothVariety} (C : GoodCompactification U) :
    CoefficientPureGrothendieckGroup ℚ :=
  ∑ k ∈ Finset.range (2*C.ambient.analytic.dimension+1),
    (-1 : ℤ)^k • FieldMixedHodgeCat.pureGrothendieckClass (cohomologyMixedHodgeCat C k)

/-- Formula IV-5. -/
theorem proposition_4_11_hodge_grothendieck_character {U : SmoothVariety}
    (C : GoodCompactification U) :
    openHodgeEuler C = ∑ m ∈ Finset.range (C.divisor.analytic.count+1),
      (-1 : ℤ)^m • (stratumHodgeEuler C m * lefschetzClass^m) := by sorry

def openHodgeEulerPolynomial {U : SmoothVariety} (C : GoodCompactification U) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  CoefficientPureGrothendieckGroup.hodgePolynomialRingHom ℚ (openHodgeEuler C)

def stratumHodgeEulerPolynomial {U : SmoothVariety} (C : GoodCompactification U) (m : ℕ) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  CoefficientPureGrothendieckGroup.hodgePolynomialRingHom ℚ (stratumHodgeEuler C m)

def hodgeUV : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  CoefficientPureGrothendieckGroup.hodgePolynomialRingHom ℚ lefschetzClass

theorem hodgeUV_eq_monomial :
    hodgeUV = (Finsupp.single (1,1) (1 : ℤ) : AddMonoidAlgebra ℤ (ℤ × ℤ)) := by
  unfold hodgeUV lefschetzClass
  rw [CoefficientPureGrothendieckGroup.hodgePolynomialRingHom_objectClass]
  apply Finsupp.ext
  rintro ⟨p, q⟩
  rw [CoefficientHodgeStructure.hodgePolynomial_apply,
    CoefficientHodgeStructure.hodgeNumber_eq_finrank_native]
  change (Module.finrank ℂ ((TateComplexLattice.hodge ℚ (-1)).component (p,q)) : ℤ) = _
  rw [TateComplexLattice.hodge_component]
  by_cases hpq : (p,q) = (1,1)
  · have hp := congrArg Prod.fst hpq
    have hq := congrArg Prod.snd hpq
    dsimp only at hp hq
    subst p
    subst q
    have hQ : Function.Injective (algebraMap ℚ ℂ) := Rat.cast_injective
    have hr := (CoefficientTate.coefficientComplexEquiv (-1) hQ).finrank_eq
    simp [finrank_top, hr, CommSemiring.finrank_self]
  · simp [hpq]

/-- Formula IV-6, as an exact equality of Laurent polynomials; hodgeUV=u*v. -/
theorem proposition_4_11_hodge_euler_polynomial {U : SmoothVariety}
    (C : GoodCompactification U) :
    openHodgeEulerPolynomial C =
      ∑ m ∈ Finset.range (C.divisor.analytic.count+1),
        (-1 : ℤ)^m • (stratumHodgeEulerPolynomial C m *
          hodgeUV^m) := by
  unfold openHodgeEulerPolynomial
  rw [proposition_4_11_hodge_grothendieck_character C]
  simp only [map_sum, map_zsmul, map_mul, map_pow, stratumHodgeEulerPolynomial, hodgeUV]

theorem proposition_4_11_hodge_number_identity {U : SmoothVariety}
    (C : GoodCompactification U) (p q : ℕ) :
    (∑ k ∈ Finset.range (2*C.ambient.analytic.dimension+1),
      (-1 : ℤ)^k * ((cohomologyMHS C k).hodgeNumber p q : ℤ)) =
    (-1 : ℤ)^(p+q) *
      ∑ m ∈ Finset.range (C.divisor.analytic.count+1),
        (-1 : ℤ)^m *
          ((stratumPureHodgeCat C m ((p : ℤ)+(q : ℤ)-2*(m : ℤ))).hodge.hodgeNumber
            ((p : ℤ)-(m : ℤ)) ((q : ℤ)-(m : ℤ)) : ℤ) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
