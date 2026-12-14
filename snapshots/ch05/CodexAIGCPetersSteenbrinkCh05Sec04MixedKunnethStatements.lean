import CodexAIGCPetersSteenbrinkCh05Sec04KunnethCochains
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMHSStatements
import CodexAIGCFieldMixedTensor
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Peters–Steenbrink §5.4, Theorem 5.44 and Corollary 5.45
MHS Künneth compatibility on ACTUAL singular cohomology of a product.

This file distinguishes three mathematically separate ingredients:
  (1) real algebraic Cartesian product over Spec(C), with an actual
      homeomorphism of analytification to X(C)×Y(C);
  (2) a genuine Eilenberg–Zilber cochain quasi-isomorphism, followed by
      the ALREADY PROVED algebraic tensor Künneth equivalence;
  (3) Hodge-filtered compatibility of each tensor summand with the
      actual product singular cohomology MHS.

The Künneth class map for each tensor summand is defined from
(1)+(2), not supplied as an independent arbitrary linear map.
The mixed tensor Hodge structure is the existing, genuine
FieldMixedHodgeStructure.tensor. The final source theorem is left
as an explicit proof obligation. An external comparison from ordinary
singular cochains to constant-sheaf derived cohomology remains part of
the canonicality work package.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec04
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- A faithful algebraic product: the scheme is isomorphic to the
actual fiber product over Spec(C), and its analytification is the
actual topological product, with compatible points and projections. -/
structure AlgebraicProductPresentation
    (X Y : ComplexVariety) (AX : Analytification X) (AY : Analytification Y) where
  product : ComplexVariety
  Aproduct : Analytification product
  productScheme : product.scheme ≅ pullback X.toBase Y.toBase
  productAnalytic : Aproduct.space ≃ₜ (AX.space × AY.space)
  fst_compatible : ∀ x : Aproduct.space,
    (AX.pointEquiv (productAnalytic x).1).val =
      (Aproduct.pointEquiv x).val ≫
        productScheme.hom ≫ pullback.fst X.toBase Y.toBase
  snd_compatible : ∀ x : Aproduct.space,
    (AY.pointEquiv (productAnalytic x).2).val =
      (Aproduct.pointEquiv x).val ≫
        productScheme.hom ≫ pullback.snd X.toBase Y.toBase

/-- The actual class map of the (p,q)-tensor summand to H^(p+q)(X×Y),
formed by the **existing Künneth isomorphism** followed by the
actual map on cohomology of the Eilenberg–Zilber cochain map. -/
def tensorClassMap (X Y : TopCat)
    (E : EilenbergZilberCochainComparison X Y)
    (n : ℤ) (ij : CochainTensor.DegreeIndex n) :
    (AbsoluteBetti X ij.val.1 ⊗[ℚ] AbsoluteBetti Y ij.val.2) →ₗ[ℚ]
      (productSingularCochains X Y).homology n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) n).map E.cross).hom.comp
      ((CochainTensor.unfilteredKunnethEquiv
        (singularCochains X) (singularCochains Y) n).symm.toLinearMap.comp
        (DirectSum.lof ℚ (CochainTensor.DegreeIndex n)
          (fun ij => AbsoluteBetti X ij.val.1 ⊗[ℚ]
            AbsoluteBetti Y ij.val.2) ij))

/-- Actual Hodge compatibility on all tensor summands. Every morphism
has underlying map equal to the above canonical class map,
and its Hodge/weight preservation is the REAL mixed-Hodge morphism
predicate, not a free boolean flag. -/
structure KunnethHodgeCompatibility
    (X Y : TopCat)
    (E : EilenbergZilberCochainComparison X Y)
    (HX : ∀ p : ℤ, AbsoluteMixed X p)
    (HY : ∀ q : ℤ, AbsoluteMixed Y q)
    (HP : ∀ n : ℤ, AbsoluteMixed (TopCat.of (X × Y)) n) where
  compatible : ∀ (n : ℤ) (ij : CochainTensor.DegreeIndex n),
    letI := (HX ij.val.1).finite
    letI := (HY ij.val.2).finite
    letI := (HP n).finite
    ∃ f : FieldMixedHodgeMorphism
      ((HX ij.val.1).mixed.tensor (HY ij.val.2).mixed)
      (HP n).mixed,
      f.linear = tensorClassMap X Y E n ij

/-- Theorem 5.44, source-indexed existence of the natural cochain
quasi-isomorphism and MHS-compatible tensor maps for the genuine
complex algebraic Cartesian product. The proof requires the canonical
MHS on singular cohomology from Theorem 5.33 together with the
comparison to the derived constant sheaf and filtered Eilenberg–Zilber. -/
theorem theorem_5_44
    (X Y : ComplexVariety) (AX : Analytification X)
    (AY : Analytification Y)
    (P : AlgebraicProductPresentation X Y AX AY) :
    ∃ (E : EilenbergZilberCochainComparison AX.space AY.space)
      (HX : ∀ p : ℤ, AbsoluteMixed AX.space p)
      (HY : ∀ q : ℤ, AbsoluteMixed AY.space q)
      (HP : ∀ n : ℤ, AbsoluteMixed
        (TopCat.of (AX.space × AY.space)) n),
      Nonempty (KunnethHodgeCompatibility AX.space AY.space E HX HY HP) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec04
