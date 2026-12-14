import CodexAIGCSmoothStratumGluing
import CodexAIGCPetersSteenbrinkCh04GysinFoundations
import CodexAIGCGenericSpectralSequence
import CodexAIGCNativeGodementSectionsFiltrationRealization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData ManifoldDifferentialForms

/-- Coefficients of a genuine smooth form in any analytic coordinate chart. -/
def smoothCoordinateValue (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)
    (a : SmoothForms X V p) (c : Chart X) (x : V)
    (v : Fin p → Coordinates X) : ℂ := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact a x (fun j => tangentCoordinateInverse X V x
    (fderiv ℝ (fun z => (selectedAtlasChart X x.val).val (c.val.symm z))
      (c.val x.val) (v j)))

abbrev SmoothWeightForm {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p m : ℕ) :=
  ↥(smoothWeightSubmodule D ⊤ p m)

/-- Literal left normal contraction of the smooth extension of
(z_1 ... z_m)*theta, tested on the dense clean stratum. -/
def SmoothResidueLaw {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (q : ℕ)
    (r : SmoothWeightForm D (I.card+q) I.card →ₗ[ℂ]
      SmoothForms (intersectionModel D I).analytic ⊤ q) : Prop :=
  ∀ a (y : (intersectionModel D I).analytic.space),
    (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I →
    ∀ c : IntersectionAdaptedChart D I ((intersectionModel D I).underlying y),
    c.adapted.branches=I.card →
    ∀ (O : Opens X.space) (hy : (intersectionModel D I).map y ∈ O),
    (O : Set X.space) ⊆ c.adapted.chart.val.source →
    ∀ b : SmoothForms X O (I.card+q),
    (∀ (x : O) (hx : x.val ∈ D.openComplement) (v : Fin (I.card+q) → Coordinates X),
      smoothCoordinateValue X O (I.card+q) b c.adapted.chart x v =
        (∏ i : Fin I.card, c.adapted.chart.val x.val
          (Fin.castLE (le_trans c.enough c.adapted.branches_le) i)) *
        smoothCoordinateValue X (⊤ ⊓ D.openComplement) (I.card+q) a.val.val
          c.adapted.chart ⟨x.val, by exact ⟨by simp, hx⟩⟩ v) →
    ∀ (e : Chart (intersectionModel D I).analytic), y ∈ e.val.source →
    ∀ v : Fin q → Coordinates (intersectionModel D I).analytic,
      smoothCoordinateValue (intersectionModel D I).analytic ⊤ q (r a) e ⟨y, by simp⟩ v =
        smoothCoordinateValue X O (I.card+q) b c.adapted.chart
          ⟨(intersectionModel D I).map y, hy⟩
          (Fin.addCases
            (fun i : Fin I.card => Pi.single
              (Fin.castLE (le_trans c.enough c.adapted.branches_le) i) 1)
            (fun j : Fin q => fderiv ℂ
              (fun z => c.adapted.chart.val ((intersectionModel D I).map (e.val.symm z)))
                (e.val y) (v j)))

theorem exists_smoothResidue {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (q : ℕ) :
    ∃! r : SmoothWeightForm D (I.card+q) I.card →ₗ[ℂ]
      SmoothForms (intersectionModel D I).analytic ⊤ q,
      SmoothResidueLaw D I q r := by sorry

def smoothResidue {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (q : ℕ) :=
  Classical.choose (exists_smoothResidue D I q)

theorem exists_smoothResidueSum {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    ∃! r : SmoothWeightForm D (m+q) m →ₗ[ℂ]
      SmoothForms (multipleIntersectionModel D m).analytic ⊤ q,
      ∀ I : IntersectionIndex D m, ∀ a,
        smoothPullback (intersectionModel D I.val).analytic
          (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I)
          (stratumCoproductInclusion_holomorphic D m I) q (r a) =
            smoothResidue D I.val q (by simpa only [I.property] using a) := by
  let branch (I : IntersectionIndex D m) : SmoothWeightForm D (m+q) m →ₗ[ℂ]
      SmoothForms (intersectionModel D I.val).analytic ⊤ q := by
    rcases I with ⟨I, hI⟩
    subst m
    exact smoothResidue D I q
  have hbranch (I : IntersectionIndex D m) (a : SmoothWeightForm D (m+q) m) :
      branch I a = smoothResidue D I.val q (by simpa only [I.property] using a) := by
    rcases I with ⟨I, hI⟩
    subst m
    rfl
  simpa only [hbranch] using CodexAIGC.SmoothStratumGluing.existsUnique_map D m q branch

def smoothResidueSum {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :=
  Classical.choose (exists_smoothResidueSum D m q)

def smoothLogGlobalInt {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℂ)).obj (smoothLogGlobal D)

def smoothWeightTerm {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (n m : ℤ) : Submodule ℂ ((smoothLogGlobalInt D).X n) :=
  if hn : 0 ≤ n then
    (smoothWeightSubmodule D ⊤ n.toNat m).map
      (((smoothLogGlobal D).extendXIso ComplexShape.embeddingUpNat
        (show (n.toNat : ℤ)=n by omega)).inv.hom)
    else ⊥

namespace CodexSmoothWeight76

variable {X : AnalyticManifold}

theorem term_nat (D : SimpleNormalCrossingDivisor X) (p : ℕ) (a : ℤ) :
    smoothWeightTerm D (p : ℤ) a =
      (smoothWeightSubmodule D ⊤ p a).map
        ((smoothLogGlobal D).extendXIso ComplexShape.embeddingUpNat rfl).inv.hom := by
  simp only [smoothWeightTerm, Int.natCast_nonneg, dif_pos, Int.toNat_natCast]

private theorem term_mono (D : SimpleNormalCrossingDivisor X) (n : ℤ) :
    Monotone (smoothWeightTerm D n) := by
  intro m k h
  by_cases hn : 0 ≤ n
  · simp only [smoothWeightTerm, dif_pos hn]
    exact Submodule.map_mono (CodexSmoothRelativeBoundariesProof.weight_mono_nat D ⊤ n.toNat h)
  · simp only [smoothWeightTerm, dif_neg hn, le_rfl]

private theorem term_bounded (D : SimpleNormalCrossingDivisor X) (n : ℤ) :
    ∃ a b : ℤ, smoothWeightTerm D n a = ⊥ ∧ smoothWeightTerm D n b = ⊤ := by
  by_cases hn : 0 ≤ n
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, (p : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn⟩
    refine ⟨-1, p, ?_, ?_⟩
    · rw [term_nat, CodexSmoothRelativeBoundariesProof.weight_bot D ⊤ p (-1) (by omega),
        Submodule.map_bot]
    · let e := (smoothLogGlobal D).extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
      rw [term_nat, CodexSmoothRelativeBoundariesProof.weight_top D ⊤ p p le_rfl,
        Submodule.map_top, LinearMap.range_eq_top]
      exact (ConcreteCategory.bijective_of_isIso e.inv).2
  · have hzero : IsZero ((smoothLogGlobalInt D).X n) :=
      (smoothLogGlobal D).isZero_extend_X ComplexShape.embeddingUpNat n (by
        intro i
        change (i : ℤ) ≠ n
        omega)
    haveI : Subsingleton ((smoothLogGlobalInt D).X n) := ModuleCat.isZero_iff_subsingleton.1 hzero
    exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem term_differential (D : SimpleNormalCrossingDivisor X) (i j a : ℤ) :
    (smoothWeightTerm D i a).map ((smoothLogGlobalInt D).d i j).hom ≤ smoothWeightTerm D j a := by
  by_cases hij : j = i+1
  · subst j
    by_cases hi : 0 ≤ i
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, (p : ℤ) = i := ⟨i.toNat, Int.toNat_of_nonneg hi⟩
      rw [show (p : ℤ)+1 = ((p+1 : ℕ) : ℤ) by omega, term_nat, term_nat]
      let K := smoothLogGlobal D
      let e := ComplexShape.embeddingUpNat
      let e₁ := K.extendXIso e (show e.f p = (p : ℤ) from rfl)
      let e₂ := K.extendXIso e (show e.f (p+1) = ((p+1 : ℕ) : ℤ) from rfl)
      have hd : ((K.extend e).d (p : ℤ) ((p+1 : ℕ) : ℤ)) =
          e₁.hom ≫ K.d p (p+1) ≫ e₂.inv :=
        K.extend_d_eq e (show e.f p = (p : ℤ) from rfl)
          (show e.f (p+1) = ((p+1 : ℕ) : ℤ) from rfl)
      intro x hx
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_map.1 hx
      refine ⟨smoothLogD D ⊤ p z, CodexSmoothRelativeBoundariesProof.differential_stable_nat D ⊤ p a hz, ?_⟩
      have h : e₁.hom.hom (e₁.inv.hom z) = z :=
        congrArg (fun f : K.X p ⟶ K.X p => f.hom z) e₁.inv_hom_id
      have hd' := congrArg (fun f : (K.extend e).X (p : ℤ) ⟶
        (K.extend e).X ((p+1 : ℕ) : ℤ) => f.hom (e₁.inv.hom z)) hd
      change ((K.extend e).d (p : ℤ) ((p+1 : ℕ) : ℤ)).hom (e₁.inv.hom z) =
        e₂.inv.hom ((K.d p (p+1)).hom (e₁.hom.hom (e₁.inv.hom z))) at hd'
      have hK : (K.d p (p+1)).hom = smoothLogD D ⊤ p := by
        simp only [K, smoothLogGlobal, CochainComplex.of_d, ModuleCat.hom_ofHom]
      rw [h, hK] at hd'
      exact hd'.symm
    · rw [smoothWeightTerm, dif_neg hi, Submodule.map_bot]
      exact bot_le
  · have hd := (smoothLogGlobalInt D).shape i j (show ¬ (ComplexShape.up ℤ).Rel i j from Ne.symm hij)
    rw [hd]
    simp

end CodexSmoothWeight76

theorem exists_smoothWeightFiltration {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (n : ℤ) :
    ∃ W : IncreasingFiltration ℂ ((smoothLogGlobalInt D).X n),
      ∀ m : ℤ, W.step m = smoothWeightTerm D n m := by
  exact ⟨⟨smoothWeightTerm D n, CodexSmoothWeight76.term_mono D n,
    CodexSmoothWeight76.term_bounded D n⟩, fun _ => rfl⟩

def smoothWeightFiltration {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (n : ℤ) :=
  Classical.choose (exists_smoothWeightFiltration D n)

theorem smoothWeightFiltration_step {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (n m : ℤ) : (smoothWeightFiltration D n).step m = smoothWeightTerm D n m :=
  Classical.choose_spec (exists_smoothWeightFiltration D n) m

/-- This is an actual filtered complex of smooth global log forms, whose
E_1 is the holomorphic weight E_1 by Remark 4.4. -/
def smoothLogWeighted {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    WeightedCochainComplex ℂ where
  complex := smoothLogGlobalInt D
  weight := smoothWeightFiltration D
  weight_preserves := by
    intro i j a
    rw [smoothWeightFiltration_step, smoothWeightFiltration_step]
    exact CodexSmoothWeight76.term_differential D i j a

def smoothWeightRepresentative {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ)
    (x : (smoothLogWeighted D).spectralCycles 1 m (m+q)) :
    SmoothWeightForm D (m+q) m := by
  let e := (smoothLogGlobal D).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f (m+q) = ((m+q : ℕ) : ℤ) from rfl)
  refine ⟨e.hom.hom x.val, ?_⟩
  have hx : x.val ∈ (smoothWeightFiltration D ((m+q : ℕ) : ℤ)).step m := x.property.1
  rw [smoothWeightFiltration_step, CodexSmoothWeight76.term_nat] at hx
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.1 hx
  change e.inv.hom z = x.val at he
  rw [← he]
  have h : e.hom.hom (e.inv.hom z) = z :=
    congrArg (fun f : (smoothLogGlobal D).X (m+q) ⟶ (smoothLogGlobal D).X (m+q) => f.hom z)
      e.inv_hom_id
  rw [h]
  exact hz

theorem smoothResidueSum_closed {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ)
    (x : (smoothLogWeighted D).spectralCycles 1 m (m+q)) :
    smoothD (multipleIntersectionModel D m).analytic ⊤ q
      (smoothResidueSum D m q (smoothWeightRepresentative D m q x)) = 0 := by sorry

/-- Every E_1 class is represented by a relative cycle. This law fixes the
comparison completely, including its (2*pi*i)^(-m) rational Tate normalization. -/
theorem exists_weightResidueEquiv {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    ∃! e : (smoothLogWeighted D).SpectralPage 1 m (m+q) ≃ₗ[ℂ]
      TwistedCohomology ℂ (multipleIntersectionModel D m).analytic.space q (-(m : ℤ)),
      ∀ x : (smoothLogWeighted D).spectralCycles 1 m (m+q),
        e (gradedClass ((smoothLogWeighted D).spectralCycles 1 m (m+q))
          ((smoothLogWeighted D).spectralBoundaries 1 m (m+q)) x) =
          (twistComplexRealization (multipleIntersectionModel D m).analytic.space q (-(m : ℤ))).symm
            (deRhamClass (multipleIntersectionModel D m).analytic q
              (smoothResidueSum D m q (smoothWeightRepresentative D m q x))
              (smoothResidueSum_closed D m q x)) := by sorry

def weightResidueEquiv {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :=
  Classical.choose (exists_weightResidueEquiv D m q)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
