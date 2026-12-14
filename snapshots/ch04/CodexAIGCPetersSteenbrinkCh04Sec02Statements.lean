import CodexAIGCSmoothNativePullbackCore
import CodexAIGCOrdinaryCohomologyDisjointProduct
import CodexAIGCSec02TateBranchPeriod
import CodexAIGCStratumImmersionGeometry
import CodexAIGCPetersSteenbrinkCh04Sec02SmoothResidue
import CodexAIGCSmoothDeRhamPullback

/-! IV.2, (IV-3), Propositions 4.7 and 4.8.
The printed target twist in 4.7 is corrected to -m+1.
The standard-complex-orientation sign correction in 4.8 is recorded separately. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

theorem exists_cohomologyPullbackComplex (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (k : ℕ) :
    ∃! L : ordinaryCohomology ℂ Y.space k →ₗ[ℂ] ordinaryCohomology ℂ X.space k,
      ∀ (a : SmoothForms Y ⊤ k) (ha : smoothD Y ⊤ k a=0),
        L (deRhamClass Y k a ha) =
          deRhamClass X k (smoothPullback X Y f hf k a) (by exact CodexAIGC.SmoothDeRhamPullback.closed X Y f hf k a ha) := by
  exact CodexAIGC.SmoothDeRhamPullback.exists_map X Y f hf k

def cohomologyPullbackComplex (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (k : ℕ) :=
  Classical.choose (exists_cohomologyPullbackComplex X Y f hf k)

theorem exists_stratumTwistedProductEquiv {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (w : ℤ) :
    ∃! e : TwistedCohomology ℂ (multipleIntersectionModel D m).analytic.space q w ≃ₗ[ℂ]
      ((I : IntersectionIndex D m) →
        TwistedCohomology ℂ (intersectionModel D I.val).analytic.space q w),
      ∀ x (I : IntersectionIndex D m),
        twistComplexRealization (intersectionModel D I.val).analytic.space q w (e x I) =
          cohomologyPullbackComplex (intersectionModel D I.val).analytic
            (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I)
            (stratumCoproductInclusion_holomorphic D m I) q
            (twistComplexRealization (multipleIntersectionModel D m).analytic.space q w x) :=
  by
    let S := (multipleIntersectionModel D m).analytic.space
    let T := fun I : IntersectionIndex D m => (intersectionModel D I.val).analytic.space
    let f := fun I : IntersectionIndex D m => stratumCoproductInclusion D m I
    let e₀ := twistComplexRealization S q w
    let e₁ := fun I => twistComplexRealization (T I) q w
    let B : ordinaryCohomology ℂ S q →ₗ[ℂ] (∀ I, ordinaryCohomology ℂ (T I) q) :=
      LinearMap.pi (fun I => (CodexAIGC.CoefficientContinuousCore.pullback ℂ (f I) q).hom)
    have hB : Function.Bijective B := CodexAIGC.OrdinaryCohomologyDisjointProduct.stratum_pullbacks_bijective ℂ D m q
    let e := e₀.trans ((LinearEquiv.ofBijective B hB).trans (LinearEquiv.piCongrRight (fun I => (e₁ I).symm)))
    have he (x : TwistedCohomology ℂ S q w) (I : IntersectionIndex D m) :
        e₁ I (e x I) = cohomologyPullbackComplex (intersectionModel D I.val).analytic
          (multipleIntersectionModel D m).analytic (f I) (stratumCoproductInclusion_holomorphic D m I) q (e₀ x) := by
      change e₁ I ((e₁ I).symm ((CodexAIGC.CoefficientContinuousCore.pullback ℂ (f I) q).hom (e₀ x))) = _
      let hf := stratumCoproductInclusion_holomorphic D m I
      have hchoice : cohomologyPullbackComplex _ _ (f I) hf q =
          CodexAIGC.SmoothDeRhamPullback.cohomologyMap _ _ (f I) hf q :=
        ((Classical.choose_spec (exists_cohomologyPullbackComplex _ _ (f I) hf q)).2 _
          (CodexAIGC.SmoothDeRhamPullback.class_formula _ _ (f I) hf q)).symm
      rw [LinearEquiv.apply_symm_apply,
        CodexAIGC.SmoothNativePullback.continuous_eq_deRham (f I) hf q, ← hchoice]
    refine ⟨e, he, ?_⟩
    intro g hg
    apply LinearEquiv.ext
    intro x
    funext I
    apply (e₁ I).injective
    exact (hg x I).trans (he x I).symm

def stratumTwistedProductEquiv {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (w : ℤ) :=
  Classical.choose (exists_stratumTwistedProductEquiv D m q w)

def eraseIntersection {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {m : ℕ} (I : IntersectionIndex D m) (j : Fin I.val.card) :
    IntersectionIndex D (m-1) :=
  ⟨I.val.erase (orderedLabel I.val j), by
    rw [Finset.card_erase_of_mem (orderedLabel_mem I.val j), I.property]⟩

def boundaryStratumMap {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {m : ℕ} (I : IntersectionIndex D m) (j : Fin I.val.card) :=
  stratumSubsetMap D (Finset.erase_subset (orderedLabel I.val j) I.val)

theorem boundaryStratumMap_immersion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {m : ℕ}
    (I : IntersectionIndex D m) (j : Fin I.val.card) :
    IsHolomorphicImmersion (intersectionModel D I.val).analytic
      (intersectionModel D (eraseIntersection D I j).val).analytic
      (boundaryStratumMap D I j) := by
  exact CodexAIGC.StratumImmersionGeometry.immersion D (Finset.erase_subset (orderedLabel I.val j) I.val)


theorem boundaryStratumMap_closed {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {m : ℕ}
    (I : IntersectionIndex D m) (j : Fin I.val.card) :
    Topology.IsClosedEmbedding (boundaryStratumMap D I j) := by
  exact CodexAIGC.StratumImmersionGeometry.closed D (Finset.erase_subset (orderedLabel I.val j) I.val)


theorem boundaryStratumMap_codimension {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {m : ℕ}
    (I : IntersectionIndex D m) (j : Fin I.val.card) :
    (intersectionModel D I.val).analytic.dimension+1 =
      (intersectionModel D (eraseIntersection D I j).val).analytic.dimension ∨
        IsEmpty (intersectionModel D I.val).analytic.space := by
  classical
  by_cases he : IsEmpty (intersectionModel D I.val).analytic.space
  · exact Or.inr he
  left
  haveI : Nonempty (intersectionModel D I.val).analytic.space := not_isEmpty_iff.mp he
  let y := Classical.choice (inferInstance : Nonempty (intersectionModel D I.val).analytic.space)
  have hb := SNCIntersectionPatch.bound D I.val ((intersectionModel D I.val).underlying y)
  rw [(intersectionModel D I.val).dimension_eq,
    (intersectionModel D (eraseIntersection D I j).val).dimension_eq]
  have hc : (eraseIntersection D I j).val.card = I.val.card-1 :=
    Finset.card_erase_of_mem (orderedLabel_mem I.val j)
  rw [hc]
  have hj := j.isLt
  omega


def boundaryGysinComplex {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {m : ℕ} (I : IntersectionIndex D m) (j : Fin I.val.card) (q : ℕ) :=
  gysinComplex (intersectionModel D I.val).analytic
    (intersectionModel D (eraseIntersection D I j).val).analytic
    (boundaryStratumMap D I j) (boundaryStratumMap_immersion D I j)
    (boundaryStratumMap_closed D I j) (boundaryStratumMap_codimension D I j) q

/-- The twisted Gysin map is the ordinary integral-oriented Gysin in Tate
LATTICE coordinates. In physical complex coordinates it includes 2*pi*i. -/
def boundaryTwistedGysin {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {m : ℕ} (I : IntersectionIndex D m) (j : Fin I.val.card) (q : ℕ) :
    TwistedCohomology ℂ (intersectionModel D I.val).analytic.space q (-(m : ℤ)) →ₗ[ℂ]
      TwistedCohomology ℂ (intersectionModel D (eraseIntersection D I j).val).analytic.space
        (q+2) (-(m : ℤ)+1) :=
  ((RationalTateTensor.basisEquiv ℂ (-(m : ℤ)+1)
    (ordinaryCohomology ℂ (intersectionModel D (eraseIntersection D I j).val).analytic.space
      (q+2))).symm.toLinearMap).comp
    ((boundaryGysinComplex D I j q).comp
      (RationalTateTensor.basisEquiv ℂ (-(m : ℤ))
        (ordinaryCohomology ℂ (intersectionModel D I.val).analytic.space q)).toLinearMap)

theorem boundaryTwistedGysin_period {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) {m : ℕ}
    (I : IntersectionIndex D m) (j : Fin I.val.card) (q : ℕ) (x) :
    twistComplexRealization (intersectionModel D (eraseIntersection D I j).val).analytic.space
      (q+2) (-(m : ℤ)+1) (boundaryTwistedGysin D I j q x) =
        TateComplexLattice.periodBase •
          boundaryGysinComplex D I j q
            (twistComplexRealization (intersectionModel D I.val).analytic.space q (-(m : ℤ)) x) := by
  exact Sec02TateBranchPeriod.map_realization _ _ _ _ _ (boundaryGysinComplex D I j q) x

def alternatingGysinProduct {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    ((I : IntersectionIndex D m) →
      TwistedCohomology ℂ (intersectionModel D I.val).analytic.space q (-(m : ℤ))) →ₗ[ℂ]
    ((J : IntersectionIndex D (m-1)) →
      TwistedCohomology ℂ (intersectionModel D J.val).analytic.space (q+2) (-(m : ℤ)+1)) where
  toFun x := ∑ I : IntersectionIndex D m, ∑ j : Fin I.val.card,
    (-1 : ℂ)^j.val • Pi.single (eraseIntersection D I j) (boundaryTwistedGysin D I j q (x I))
  map_add' := by
    intro x y
    simp only [Pi.add_apply, map_add, Pi.single_add, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [Pi.smul_apply, map_smul, Pi.single_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm ((-1 : ℂ)^j.val) r _

/-- (IV-3): j is zero-based here, so (-1)^j is the book's (-1)^(j-1). -/
def alternatingGysin {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    TwistedCohomology ℂ (multipleIntersectionModel D m).analytic.space q (-(m : ℤ)) →ₗ[ℂ]
      TwistedCohomology ℂ (multipleIntersectionModel D (m-1)).analytic.space
        (q+2) (-(m : ℤ)+1) :=
  (stratumTwistedProductEquiv D (m-1) (q+2) (-(m : ℤ)+1)).symm.toLinearMap.comp
    ((alternatingGysinProduct D m q).comp
      (stratumTwistedProductEquiv D m q (-(m : ℤ))).toLinearMap)

/-- Proposition 4.7, all nonzero source degrees k=m+q.
Negative residue degree sources are zero, recorded separately below.
Target twist is -m+1, consistent with IV-3 and Proposition 4.10. -/
theorem proposition_4_7 {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (hm : 1 ≤ m)
    (x : (smoothLogWeighted D).SpectralPage 1 m (m+q)) :
    (by
      have he : -((m-1 : ℕ) : ℤ) = -(m : ℤ)+1 := by omega
      exact he ▸ weightResidueEquiv D (m-1) (q+2)
        ((smoothLogWeighted D).spectralDifferentialTo 1 m (m+q) (m-1 : ℕ)
          ((m-1 : ℕ)+(q+2) : ℕ) (by omega) (by omega) x)) =
      - alternatingGysin D m q (weightResidueEquiv D m q x) := by sorry

theorem weightEOne_negative_residue_degree {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (k : ℤ) (hk : k < m) :
    Subsingleton ((smoothLogWeighted D).SpectralPage 1 m k) := by
  let C := smoothLogWeighted D
  have hw : (C.weight k).step m ≤ (C.weight k).step ((m : ℤ)-1) := by
    change (smoothWeightFiltration D k).step m ≤ (smoothWeightFiltration D k).step ((m : ℤ)-1)
    rw [smoothWeightFiltration_step, smoothWeightFiltration_step]
    by_cases hn : 0 ≤ k
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, (p : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hn⟩
      rw [CodexSmoothWeight76.term_nat, CodexSmoothWeight76.term_nat,
        CodexSmoothRelativeBoundariesProof.weight_top D ⊤ p ((m : ℤ)-1) (by omega)]
      exact Submodule.map_mono le_top
    · simp only [smoothWeightTerm, dif_neg hn, le_rfl]
  have hz (z : C.SpectralPage 1 m k) : z = 0 := by
    obtain ⟨x, rfl⟩ := (relativeSubspace (C.spectralCycles 1 m k)
      (C.spectralBoundaries 1 m k)).mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero _).2
    change x.val ∈ C.spectralBoundaries 1 m k
    exact Submodule.mem_sup_left (hw x.property.1)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Proposition 4.8 with the standard complex orientation and the printed
left-residue convention. The printed plus is contradicted by chi(|z|) dz/z on P^1;
the corrected minus, independently identified, is explicitly labeled. -/
theorem proposition_4_8_standard_orientation {X : AnalyticManifold} [CompactSpace X.space]
    (D : SimpleNormalCrossingDivisor X) (hD : D.count=1)
    (hX : 1 ≤ X.dimension)
    (I : Finset (Fin D.count)) (hI : I=Finset.univ)
    (n : ℕ) (hn : (intersectionModel D I).analytic.dimension=n)
    (theta : SmoothWeightForm D (I.card+2*n) I.card)
    (eta : SmoothForms X ⊤ (2*X.dimension))
    (hdtheta :
      (smoothLogD D ⊤ (I.card+2*n) theta.val).val =
        (by
          have he : 2*X.dimension=I.card+2*n+1 := by
            have hcard : I.card=1 := by simpa [hI] using hD
            have hdim := (intersectionModel D I).dimension_eq
            omega
          exact he ▸ smoothRestrict X (show (⊤ ⊓ D.openComplement : Opens X.space) ≤ ⊤ from le_top)
            (2*X.dimension) eta)) :
    integrateTop (intersectionModel D I).analytic
      (by simpa only [hn] using smoothResidue D I (2*n) theta) =
      -(TateComplexLattice.periodBase)⁻¹ * integrateTop X eta := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
