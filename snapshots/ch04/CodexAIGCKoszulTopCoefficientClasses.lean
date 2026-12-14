import CodexAIGCKoszulTopComplexCycle
import CodexAIGCDiagonalActiveFaceCoefficients
import CodexAIGCKoszulDiagonalSectionGenerators
import CodexAIGCDiagonalHomologyLinearAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open scoped BigOperators

namespace CodexAIGC.KoszulTopCoefficientClasses

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogarithmicTopWeightSplit AdaptedChartActiveComponents KoszulBranchDlogNormalization
  KoszulTopComplexCycle HomologyCycleClassNormalization

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x) (V : Opens X.space) (hx : x ∈ V)
  (hV : (V : Set X.space) ⊆ c.chart.val.source) (m : ℕ)

abbrev sourceSC :=
  (stalkSource D (m+1) x).sc' (((m+1 : ℕ) : ℤ)-1)
    ((m+1 : ℕ) : ℤ) (((m+1 : ℕ) : ℤ)+1)

def branchTuple (K : ↥(faces c (m+1))) : Fin (m+1) → DivisorialGroupRationalRaw D V :=
  fun i => branchClass D c V hV (KoszulDiagonalLocalGenerators.branchIndex c K i)

def sourceClass (K : ↥(faces c (m+1))) : (sourceSC (D := D) (x := x) m).homology :=
  cycleClass _ (topCycle D (m+1) x V hx (branchTuple c V hV m K))

def sumLinear : (↥(faces c (m+1)) → ℂ) →ₗ[ℂ]
    (sourceSC (D := D) (x := x) m).homology where
  toFun a := ∑ K, a K • sourceClass c V hx hV m K
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- The actual source homology classes of the scalar-unit branch cycles,
with the period coefficient and the same original face enumeration. -/
def sourceMap : (↥(activeFaces c (m+1)) → ℂ) →ₗ[ℂ]
    (sourceSC (D := D) (x := x) m).homology :=
  (sumLinear c V hx hV m).comp
    ((MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ)) •
      DiagonalActiveFaceCoefficients.extension c)

theorem sourceMap_apply (a : ↥(activeFaces c (m+1)) → ℂ) :
    sourceMap c V hx hV m a =
      ∑ K, (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) *
        DiagonalActiveFaceCoefficients.extend c a K) • sourceClass c V hx hV m K := rfl

/-- A concrete cycle representing exactly the finite coefficient combination. -/
def cycleSum (a : ↥(activeFaces c (m+1)) → ℂ) :
    (sourceSC (D := D) (x := x) m).g.hom.ker :=
  ∑ K, (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) *
    DiagonalActiveFaceCoefficients.extend c a K) •
      topCycle D (m+1) x V hx (branchTuple c V hV m K)

private def sumCyclesLinear : (↥(faces c (m+1)) → ℂ) →ₗ[ℂ]
    (sourceSC (D := D) (x := x) m).g.hom.ker where
  toFun a := ∑ K, a K • topCycle D (m+1) x V hx (branchTuple c V hV m K)
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

def cycleMap : (↥(activeFaces c (m+1)) → ℂ) →ₗ[ℂ]
    (sourceSC (D := D) (x := x) m).g.hom.ker :=
  (sumCyclesLinear c V hx hV m).comp
    ((MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ)) •
      DiagonalActiveFaceCoefficients.extension c)

theorem cycleMap_apply (a : ↥(activeFaces c (m+1)) → ℂ) :
    cycleMap c V hx hV m a = cycleSum c V hx hV m a := rfl

def sectionSum (a : ↥(activeFaces c (m+1)) → ℂ) :
    ((sourceComplex D (m+1)).X ((m+1 : ℕ) : ℤ)).obj.obj (op V) :=
  ∑ K, (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) *
    DiagonalActiveFaceCoefficients.extend c a K) •
      extendedSection D (m+1) V (branchTuple c V hV m K)

theorem cycleSum_value (a : ↥(activeFaces c (m+1)) → ℂ) :
    (cycleSum c V hx hV m a).val =
      TopCat.Presheaf.germ (((sourceComplex D (m+1)).X ((m+1 : ℕ) : ℤ)).obj) V x hx
        (sectionSum c V hV m a) := by
  change ((sourceSC (D := D) (x := x) m).g.hom.ker.subtype)
    (cycleSum c V hx hV m a) = _
  rw [cycleSum, map_sum]
  simp only [map_smul]
  change (∑ K, _ • TopCat.Presheaf.germ (((sourceComplex D (m+1)).X ((m+1 : ℕ) : ℤ)).obj) V x hx
    (extendedSection D (m+1) V (branchTuple c V hV m K))) = _
  rw [sectionSum, map_sum]
  apply Finset.sum_congr rfl
  intro K _
  exact (map_smul _ _ _).symm

theorem sourceMap_eq_cycleClass (a : ↥(activeFaces c (m+1)) → ℂ) :
    sourceMap c V hx hV m a = cycleClass _ (cycleSum c V hx hV m a) := by
  rw [sourceMap_apply]
  change (∑ K, _ • DiagonalHomologyLinearAlgebra.cycleLinear _
    (topCycle D (m+1) x V hx (branchTuple c V hV m K))) =
    DiagonalHomologyLinearAlgebra.cycleLinear _ (cycleSum c V hx hV m a)
  rw [cycleSum, map_sum]
  apply Finset.sum_congr rfl
  intro K _
  exact (map_smul (DiagonalHomologyLinearAlgebra.cycleLinear _).hom _ _).symm

def targetMap {L : CochainComplex (ModuleSheaf ℂ X.space) ℤ}
    (f : sourceComplex D (m+1) ⟶ L) : (↥(activeFaces c (m+1)) → ℂ) →ₗ[ℂ]
      ((((SheafFilteredQuasiIsoDetection.stalk ℂ X.space x).mapHomologicalComplex
        (.up ℤ)).obj L).sc' (((m+1 : ℕ) : ℤ)-1) ((m+1 : ℕ) : ℤ)
          (((m+1 : ℕ) : ℤ)+1)).homology :=
  (ShortComplex.homologyMap (adjacentMap D (m+1) f x)).hom.comp (sourceMap c V hx hV m)

theorem targetMap_eq_cycleClass {L : CochainComplex (ModuleSheaf ℂ X.space) ℤ}
    (f : sourceComplex D (m+1) ⟶ L) (a : ↥(activeFaces c (m+1)) → ℂ) :
    targetMap c V hx hV m f a =
      cycleClass _ (mapCycle (adjacentMap D (m+1) f x) (cycleSum c V hx hV m a)) := by
  change ShortComplex.homologyMap (adjacentMap D (m+1) f x)
    (sourceMap c V hx hV m a) = _
  rw [sourceMap_eq_cycleClass]
  exact cycleClass_naturality _ _

/-- This is the actual induced homology map applied to the actual finite
coefficient combination; it is computed by naturality on its source cycles. -/
theorem targetMap_apply {L : CochainComplex (ModuleSheaf ℂ X.space) ℤ}
    (f : sourceComplex D (m+1) ⟶ L) (a : ↥(activeFaces c (m+1)) → ℂ) :
    targetMap c V hx hV m f a =
      ∑ K, (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) *
        DiagonalActiveFaceCoefficients.extend c a K) •
          cycleClass _ (mapCycle (adjacentMap D (m+1) f x)
            (topCycle D (m+1) x V hx (branchTuple c V hV m K))) := by
  change (ShortComplex.homologyMap (adjacentMap D (m+1) f x))
    (sourceMap c V hx hV m a) = _
  rw [sourceMap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro K _
  rw [map_smul]
  exact congrArg (fun z => (MixedHodge.TateComplexLattice.periodBase ^
    ((m+1 : ℕ) : ℤ) * DiagonalActiveFaceCoefficients.extend c a K) • z)
      (cycleClass_naturality (adjacentMap D (m+1) f x)
        (topCycle D (m+1) x V hx (branchTuple c V hV m K)))

end CodexAIGC.KoszulTopCoefficientClasses

#print axioms CodexAIGC.KoszulTopCoefficientClasses.sourceClass
#print axioms CodexAIGC.KoszulTopCoefficientClasses.sourceMap_apply
#print axioms CodexAIGC.KoszulTopCoefficientClasses.sourceMap_eq_cycleClass
#print axioms CodexAIGC.KoszulTopCoefficientClasses.cycleSum_value
#print axioms CodexAIGC.KoszulTopCoefficientClasses.cycleMap_apply
#print axioms CodexAIGC.KoszulTopCoefficientClasses.targetMap_eq_cycleClass
#print axioms CodexAIGC.KoszulTopCoefficientClasses.targetMap_apply
