import CodexAIGCIntegerTateComparisonFunctor
import CodexAIGCSourceLinearCoefficientComparisons

/-! Prepared, unverified: canonical actual integer Tate tensor dictionary
under restriction of coefficient rings. Both sides retain their true tensor
carriers, and the map is built from their literal lattice basis maps. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R S : Type} [CommRing R] [CommRing S]

def integerTateRestrictionIso (f : R →+* S)
    (Y : BoundedCochain (ModuleCat S)) (k : ℤ) :
    IntegerTateTensor.bounded R k ((restrictBoundedCochain f).obj Y) ≅
      (restrictBoundedCochain f).obj (IntegerTateTensor.bounded S k Y) :=
  (IntegerTateTensor.boundedBasisIso R k _).trans
    ((restrictBoundedCochain f).mapIso (IntegerTateTensor.boundedBasisIso S k Y)).symm

theorem integerTateRestriction_basis_square (f : R →+* S)
    (Y : BoundedCochain (ModuleCat S)) (k : ℤ) :
    (integerTateRestrictionIso f Y k).hom ≫
      (restrictBoundedCochain f).map (IntegerTateTensor.boundedBasisIso S k Y).hom =
        (IntegerTateTensor.boundedBasisIso R k _).hom := by
  change (IntegerTateTensor.boundedBasisIso R k _).hom ≫
    ((restrictBoundedCochain f).mapIso (IntegerTateTensor.boundedBasisIso S k Y)).inv ≫
      ((restrictBoundedCochain f).mapIso (IntegerTateTensor.boundedBasisIso S k Y)).hom = _
  simp only [Iso.inv_hom_id, Category.comp_id]

end CodexAIGC.MixedHodge.Comparison