import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains
import CodexAIGCUnfilteredCochainKunneth
import CodexAIGCSimplicialAlexanderWhitneyCup
import CodexAIGCAlexanderWhitneyCochainLeibniz

/-!
# Peters–Steenbrink §5.4: actual Künneth algebra on singular cochains.

The cochain complexes are the genuine continuous singular cochains
already defined in the project, not a separate arbitrary complex.
The tensor is the actual signed tensor product; field-valued Künneth
for its cohomology is re-used as a *proved* existing theorem.

To compare with cochains on X×Y, one needs the natural external
Alexander–Whitney cochain map (Eilenberg–Zilber).
That cross-product comparison is a separate theorem from algebraic
tensor Künneth, and no fake identification of the two complexes
is made here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec04
open CategoryTheory
open scoped TensorProduct DirectSum
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- Genuine signed cochain tensor complex C*(X;Q)⊗C*(Y;Q). -/
def tensorSingularCochains (X Y : TopCat) :
    CochainComplex (ModuleCat ℚ) ℤ :=
  CochainTensor.complex (singularCochains X) (singularCochains Y)

/-- The **existing proved** Künneth isomorphism for this actual
tensor cochain complex over the field Q. This is not yet the
geometric Eilenberg–Zilber map to C*(X×Y;Q). -/
def tensorCohomologyKunneth (X Y : TopCat) (n : ℤ) :
    (tensorSingularCochains X Y).homology n ≃ₗ[ℚ]
      ⨁ ij : CochainTensor.DegreeIndex n,
        (singularCochains X).homology ij.val.1 ⊗[ℚ]
        (singularCochains Y).homology ij.val.2 :=
  CochainTensor.unfilteredKunnethEquiv
    (singularCochains X) (singularCochains Y) n

/-- Genuine singular cochains of the topological Cartesian product. -/
def productSingularCochains (X Y : TopCat) :
    CochainComplex (ModuleCat ℚ) ℤ :=
  singularCochains (TopCat.of (X × Y))

/-- The canonical Eilenberg–Zilber comparison is required to be an
actual chain map from the tensor product to product-space cochains.
A proof of existence must use the Alexander–Whitney formula on
singular simplices, not any arbitrary cochain equivalence. -/
structure EilenbergZilberCochainComparison (X Y : TopCat) where
  cross : tensorSingularCochains X Y ⟶ productSingularCochains X Y
  quasiIso : QuasiIso cross

/-- Theorem 5.44: existence of the external singular cochain comparison
with a quasi-isomorphism. Algebraic tensor Künneth is already proved
above; the missing part is geometric Eilenberg–Zilber naturality. -/
theorem exists_eilenbergZilberComparison (X Y : TopCat) :
    Nonempty (EilenbergZilberCochainComparison X Y) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec04
