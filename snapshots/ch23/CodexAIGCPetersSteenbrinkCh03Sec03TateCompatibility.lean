import CodexAIGCPetersSteenbrinkCh03Sec03SheafTate
import CodexAIGCPetersSteenbrinkCh03Sec03EulerStatements
import CodexAIGCGeneralMixedTateCohomologyIsomorphism
import CodexAIGCGeneralMixedHodgeComplexCategories

/-! The Tate-compatibility clauses in Theorem 3.18(I), (II)(i).
The original coefficient maps below are fixed by the actual rank-one
integer Tate lattice bases. Both comparison diagrams are retained in
the mixed-complex isomorphism; the cohomology statement retains torsion.
Only proofs of the stated compatibility are deferred. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
open CategoryTheory Comparison
open CodexAIGC.MixedHodge NativeModuleSheaves NativeSheafCoefficients

variable (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (X : TopCat)

/-- The prescribed original-R chain isomorphism RΓ(H(k)) ≅ (RΓ H)(k),
using ΓTotGodement on the sheaf lattice basis and the inverse complex
lattice basis. No arbitrary isomorphism of vector spaces is substituted. -/
def godementTateSourceIso (H : NativeGeneralSheafMixedHodgeComplex R X) (k : ℤ) :
    (godementMixedHodgeComplex R X (definition_3_14_tateSheafComplex H k)).source ≅
      ((godementMixedHodgeComplex R X H).literalTate k).source :=
  (nativeGodementSectionsBoundedFunctor R X).mapIso
      (NativeSheafIntegerTate.boundedBasisIso R X k H.source) ≪≫
    (IntegerTateTensor.boundedBasisIso R k (godementOriginal R X H)).symm

/-- Theorem 3.18(I): Tate compatibility as an isomorphism of actual
three-layer mixed Hodge complexes, including both pseudomorphism
comparison diagrams and the W/F-preserving inverse. -/
theorem theorem_3_18_I_tate (H : NativeGeneralSheafMixedHodgeComplex R X) (k : ℤ) :
    ∃ e : godementMixedHodgeComplex R X (definition_3_14_tateSheafComplex H k) ≅
        (godementMixedHodgeComplex R X H).literalTate k,
      e.hom.source = (godementTateSourceIso R X H k).hom ∧
      e.inv.source = (godementTateSourceIso R X H k).inv := by
  sorry

/-- The fixed retained-R hypercohomology Tate map. It is induced by
the actual sheaf lattice basis, followed by tensoring with its generator. -/
def hypercohomologyTateIso (H : NativeGeneralSheafMixedHodgeComplex R X) (k n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).obj
        (definition_3_14_tateSheafComplex H k).source ≅
      (IntegerTateTensor.moduleFunctor R k).obj
        ((hypercohomologyComparisonFunctor X R n).obj H.source) :=
  (hypercohomologyComparisonFunctor X R n).mapIso
      (NativeSheafIntegerTate.boundedBasisIso R X k H.source) ≪≫
    ((IntegerTateTensor.basisNatIso R k).app
      ((hypercohomologyComparisonFunctor X R n).obj H.source)).symm

/-- Theorem 3.18(II)(i): the prescribed hypercohomology Tate
isomorphism and its inverse preserve the actual mixed Hodge structures.
The independent target has W_m = W_{m+2k} and F^p = F^{p+k},
transported through the literal integer Tate tensor basis. -/
theorem theorem_3_18_II_i_sheaf_tate (A : SheafCohomologyMHSRealization R X)
    (H : NativeGeneralSheafMixedHodgeComplex R X) (k n : ℤ) :
    letI := H.cohomology_finite n
    letI := (definition_3_14_tateSheafComplex H k).cohomology_finite n
    ∃ u : RationalizedCoefficientMixedHodgeMorphism
        (A.object (definition_3_14_tateSheafComplex H k) n)
        (CanonicalMixedTate.literalTate R k
          ((hypercohomologyComparisonFunctor X R n).obj H.source) (A.object H n)),
      ∃ v : RationalizedCoefficientMixedHodgeMorphism
          (CanonicalMixedTate.literalTate R k
            ((hypercohomologyComparisonFunctor X R n).obj H.source) (A.object H n))
          (A.object (definition_3_14_tateSheafComplex H k) n),
        u.linear = (hypercohomologyTateIso R X H k n).hom.hom ∧
        v.linear = (hypercohomologyTateIso R X H k n).inv.hom := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
