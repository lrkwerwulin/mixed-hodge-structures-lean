import CodexAIGCPetersSteenbrinkCh05Sec04MixedKunnethStatements
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains

/-!
# Peters–Steenbrink §5.4, Corollary 5.45: cup products and MHS

The cup product in cohomology is the EXPLICIT composition of the
Eilenberg–Zilber exterior cochain-class map with pullback along the
diagonal X → X×X. It is not an arbitrary linear map attached to a
claim of Hodge compatibility.

The Hodge theorem is recorded as an existence statement for a
compatible simultaneous MHS assignment. Its comparison with the
canonical hyperresolution-induced Deligne MHS and the algebraicity
of the diagonal realization remain separate proof obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open CategoryTheory
open scoped TensorProduct
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec04
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- The genuine diagonal continuous map on analytic spaces. -/
def topologicalDiagonal (X : TopCat) : X ⟶ TopCat.of (X × X) :=
  TopCat.ofHom ⟨(fun x : X => (x,x)), continuous_id.prodMk continuous_id⟩

/-- The canonical singular cohomology cup-class map, using the
real tensor Künneth class map and the diagonal on singular cochains. -/
def canonicalCupClassMap (X : TopCat)
    (E : EilenbergZilberCochainComparison X X)
    (n : ℤ) (ij : CochainTensor.DegreeIndex n) :
    (AbsoluteBetti X ij.val.1 ⊗[ℚ] AbsoluteBetti X ij.val.2) →ₗ[ℚ]
      AbsoluteBetti X n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) n).map
      (singularCochainPullback (topologicalDiagonal X))).hom.comp
    (tensorClassMap X X E n ij)

/-- Corollary 5.45 (statement-level existence). All degrees share a
single MHS assignment; every (i,j)-cup product is required to equal
the actual cochain product, not a freely selected compatible arrow.
The geometric comparison/uniqueness of the assignment is still open. -/
theorem corollary_5_45
    (X : ComplexVariety) (AX : Analytification X) :
    ∃ (E : EilenbergZilberCochainComparison AX.space AX.space)
      (H : ∀ k : ℤ, AbsoluteMixed AX.space k),
      ∀ (n : ℤ) (ij : CochainTensor.DegreeIndex n),
        (letI := (H ij.val.1).finite
         letI := (H ij.val.2).finite
         letI := (H n).finite
         ∃ f : FieldMixedHodgeMorphism
             ((H ij.val.1).mixed.tensor (H ij.val.2).mixed)
             (H n).mixed,
           f.linear = canonicalCupClassMap AX.space E n ij) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec04
