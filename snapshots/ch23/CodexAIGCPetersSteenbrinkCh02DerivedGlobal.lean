import CodexAIGCNativeGeneralSheafHodgeCohomology
import CodexAIGCGeneralHodgeComplexCohomology
import CodexAIGCBifilteredHomologyMaps
import CodexAIGCCoefficientPureGrothendieckGroup
import CodexAIGCNativeGodementSourceLinearComparison

/-! The Godement representative of the derived global sections in Proposition 2.33.
The scalar comparison is obtained by applying the same Godement functor to
the actual comparison zigzag, including its coefficient restriction. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {X : TopCat} {m : ℤ}

/-- The three pieces of the Godement construction must agree with the
derived sections of the corresponding pieces of the input Hodge complex. -/
def IsGodementHodgeRealization (H : NativeGeneralSheafHodgeComplex R X m)
    (G : GeneralCoefficientHodgeComplex R m) : Prop :=
  G.source = (nativeGodementSectionsBoundedFunctor R X).obj H.source ∧
    G.native = H.native.godementNative ∧
    HEq G.comparison (H.comparison.godementSections X (algebraMap R ℂ))

/-- The filtered Godement representative of the derived global sections.
The comparison is obtained by applying Godement sections to the input zigzag. -/
def godementHodgeComplex (H : NativeGeneralSheafHodgeComplex R X m) :
    GeneralCoefficientHodgeComplex R m where
  source := (nativeGodementSectionsBoundedFunctor R X).obj H.source
  native := H.native.godementNative
  differential_strict := H.differential_strict
  comparison := H.comparison.godementSections X (algebraMap R ℂ)
  comparison_iso := by sorry
  cohomology_finite n := by
    letI := H.cohomology_finite n
    let e : (hypercohomologyComparisonFunctor X R n).obj H.source ≅
        ((nativeGodementSectionsBoundedFunctor R X).obj H.source).complex.homology n :=
      nativeGodementHypercohomologyComputedIso R X H.source n
    exact Module.Finite.equiv e.toLinearEquiv
  cohomology_pure := by sorry

/-- Proposition 2.33 on the explicit Godement representative of derived
global sections, with both complexes and the comparison identified. -/
theorem proposition_2_33_godement (H : NativeGeneralSheafHodgeComplex R X m) :
    ∃ G : GeneralCoefficientHodgeComplex R m, IsGodementHodgeRealization H G :=
  ⟨godementHodgeComplex H, rfl, rfl, HEq.rfl⟩

/-- The identification on original-coefficient cohomology uses the natural
Godement computation isomorphism associated to the input sheaf complex. -/
def godementHodgeCohomologyIso (H : NativeGeneralSheafHodgeComplex R X m)
    {G : GeneralCoefficientHodgeComplex R m} (hG : IsGodementHodgeRealization H G)
    (n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).obj H.source ≅ G.source.complex.homology n :=
  nativeGodementHypercohomologyComputedIso R X H.source n ≪≫
    (BoundedCochain.cohomologyFunctor (ModuleCat R) n).mapIso (eqToIso hG.1.symm)



/-- The pushforward to the point gives the actual original-\(R\)
hypercohomology with the Hodge structure induced by the sheaf data. -/
def pushforwardHodgeObject (H : NativeGeneralSheafHodgeComplex R X m) (n : ℤ) :
    CoefficientHodgeCat R where
  carrier := (hypercohomologyComparisonFunctor X R n).obj H.source
  finite := H.cohomology_finite n
  hodge := H.cohomologyHodgeStructure n

/-- The Hodge structure on the cohomology of a realized \(R\Gamma\). -/
def derivedGlobalHodgeObject (G : GeneralCoefficientHodgeComplex R m) (n : ℤ) :
    CoefficientHodgeCat R where
  carrier := G.source.complex.homology n
  finite := G.cohomology_finite n
  hodge := G.cohomologyHodge n

/-- The Hodge isomorphism must lift the canonical underlying
hypercohomology computation, on the original coefficients. -/
theorem proposition_2_33_hodgeIso (H : NativeGeneralSheafHodgeComplex R X m)
    {G : GeneralCoefficientHodgeComplex R m} (hG : IsGodementHodgeRealization H G)
    (n : ℤ) :
    ∃ e : pushforwardHodgeObject H n ≅ derivedGlobalHodgeObject G n,
      e.hom.linear = (godementHodgeCohomologyIso H hG n).hom.hom := by
  sorry

/-- The Euler class of a bounded-cohomology pushforward is the alternating
sum of the actual original-coefficient Hodge objects. Equality holds over
any common finite sum, in particular one containing the full support. -/
theorem proposition_2_33_eulerClass (H : NativeGeneralSheafHodgeComplex R X m)
    {G : GeneralCoefficientHodgeComplex R m} (hG : IsGodementHodgeRealization H G)
    (support : Finset ℤ) :
    (∑ n ∈ support, (if Even n then (1 : ℤ) else -1) •
      CoefficientPureGrothendieckGroup.objectClass R (derivedGlobalHodgeObject G n)) =
    ∑ n ∈ support, (if Even n then (1 : ℤ) else -1) •
      CoefficientPureGrothendieckGroup.objectClass R (pushforwardHodgeObject H n) := by
  apply Finset.sum_congr rfl
  intro n _
  obtain ⟨e, _⟩ := proposition_2_33_hodgeIso H hG n
  rw [CoefficientPureGrothendieckGroup.objectClass_iso R e]



/-- Encode the decreasing filtration as the existing weighted complex
using the index change \(a=-p\). Localization at graded quasi-isomorphisms
therefore fixes the filtered derived object. -/
def hodgeAsWeighted (C : NativeFilteredCochain ℂ) : BoundedWeightedCochain ℂ where
  weighted := C.toBifiltered.filtrationAsWeight
  boundedBelow := C.boundedBelow

def hodgeSourceQuasiIso (R : Type) [CommRing R] :=
  BoundedCochain.quasiIso (ModuleCat R)

def hodgeFilteredQuasiIso :=
  BoundedWeightedCochain.filteredQuasiIso (K := ℂ)

private def forgetHodgeToDerived (R : Subring ℝ) :=
  BoundedWeightedCochain.forget ⋙ restrictBoundedCochain (algebraMap R ℂ) ⋙ (hodgeSourceQuasiIso R).Q

private theorem forgetHodgeToDerived_inverts (R : Subring ℝ) :
    hodgeFilteredQuasiIso.IsInvertedBy (forgetHodgeToDerived R) := by
  sorry

/-- The filtered derived identification induces the underlying
identification after restriction of coefficients. -/
def forgetHodgeFilteredDerivedIso (R : Subring ℝ) {A B : NativeFilteredCochain ℂ}
    (e : hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted A) ≅
      hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted B)) :
    (hodgeSourceQuasiIso R).Q.obj ((restrictBoundedCochain (algebraMap R ℂ)).obj A.toBounded) ≅
    (hodgeSourceQuasiIso R).Q.obj ((restrictBoundedCochain (algebraMap R ℂ)).obj B.toBounded) := by
  let F := forgetHodgeToDerived R
  let hF := forgetHodgeToDerived_inverts R
  let iso := Localization.fac F hF hodgeFilteredQuasiIso.Q
  exact (iso.app (hodgeAsWeighted A)).symm ≪≫
    (Localization.lift F hF hodgeFilteredQuasiIso.Q).mapIso e ≪≫ iso.app (hodgeAsWeighted B)

def realizeHodgeComplexComparison {A : BoundedCochain (ModuleCat R)} {B : NativeFilteredCochain ℂ}
    (p : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) A B.toBounded) :
    (hodgeSourceQuasiIso R).Q.obj A ⟶
      (hodgeSourceQuasiIso R).Q.obj ((restrictBoundedCochain (algebraMap R ℂ)).obj B.toBounded) :=
  p.realize (hodgeSourceQuasiIso R).Q
    (Localization.inverts (hodgeSourceQuasiIso R).Q (hodgeSourceQuasiIso R))

/-- A triple represents the same derived sections if the native
identification is filtered and the scalar comparison is transported
by the two specified derived isomorphisms. -/
structure DerivedHodgeRepresentative (G : GeneralCoefficientHodgeComplex R m) where
  source : BoundedCochain (ModuleCat R)
  native : NativeFilteredCochain ℂ
  comparison : SourceLinearCoefficientPseudoMorphism (algebraMap R ℂ) source native.toBounded
  sourceIso : (hodgeSourceQuasiIso R).Q.obj source ≅ (hodgeSourceQuasiIso R).Q.obj G.source
  nativeIso : hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted native) ≅
    hodgeFilteredQuasiIso.Q.obj (hodgeAsWeighted G.native)
  comparison_square :
    realizeHodgeComplexComparison (B := native) comparison ≫
        (forgetHodgeFilteredDerivedIso R (A := native) (B := G.native) nativeIso).hom =
      sourceIso.hom ≫ realizeHodgeComplexComparison (B := G.native) G.comparison

/-- The representative clause of Proposition 2.33. Every identified
representative of the derived triple has the Hodge-complex properties. -/
theorem proposition_2_33_representative (H : NativeGeneralSheafHodgeComplex R X m)
    {G : GeneralCoefficientHodgeComplex R m} (_ : IsGodementHodgeRealization H G)
    (T : DerivedHodgeRepresentative G) :
    ∃ J : GeneralCoefficientHodgeComplex R m,
      J.source = T.source ∧ J.native = T.native ∧ HEq J.comparison T.comparison := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
