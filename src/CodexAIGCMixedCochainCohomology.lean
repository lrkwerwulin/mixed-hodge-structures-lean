import CodexAIGCMixedCohomology
import CodexAIGCMixedAbelian
import Mathlib.Algebra.Homology.HomologicalComplex

/-! Actual rational mixed Hodge cohomology degree by degree in a mathlib cochain complex. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedHodgeCochainComplex

/-- Extract the actual incoming/outgoing differential pair in degree n. -/
def pair (C : CochainComplex MixedHodgeCat.{u} ℤ) (n : ℤ) : MixedHodgeComplexPair.{u} where
  prev := C.X (n-1)
  middle := C.X n
  next := C.X (n+1)
  dPrev := C.d (n-1) n
  dNext := C.d n (n+1)
  square_zero := congrArg (fun t : C.X (n-1) ⟶ C.X (n+1) => t.linear)
    (C.d_comp_d (n-1) n (n+1))

/-- Cohomology is the actual rational kernel modulo the actual incoming image, with derived MHS. -/
def cohomology (C : CochainComplex MixedHodgeCat.{u} ℤ) (n : ℤ) : MixedHodgeCat.{u} :=
  (pair C n).cohomology

/-- A cochain map induces the actual map of differential pairs. -/
def pairMap {C D : CochainComplex MixedHodgeCat.{u} ℤ} (f : C ⟶ D) (n : ℤ) :
    MixedHodgeComplexPair.Map (pair C n) (pair D n) where
  prev := f.f (n-1)
  middle := f.f n
  next := f.f (n+1)
  prev_commutes := congrArg (fun t : C.X (n-1) ⟶ D.X n => t.linear) (f.comm (n-1) n).symm
  next_commutes := congrArg (fun t : C.X n ⟶ D.X (n+1) => t.linear) (f.comm n (n+1))

@[simp] theorem pairMap_id (C : CochainComplex MixedHodgeCat.{u} ℤ) (n : ℤ) :
    pairMap (𝟙 C) n = MixedHodgeComplexPair.Map.id (pair C n) := rfl

@[simp] theorem pairMap_comp {C D E : CochainComplex MixedHodgeCat.{u} ℤ}
    (f : C ⟶ D) (g : D ⟶ E) (n : ℤ) :
    pairMap (f ≫ g) n = (pairMap g n).comp (pairMap f n) := rfl

/-- The actual mixed Hodge cohomology functor in any integer degree. -/
def cohomologyFunctor (n : ℤ) : CochainComplex MixedHodgeCat.{u} ℤ ⥤ MixedHodgeCat.{u} where
  obj C := cohomology C n
  map f := (pairMap f n).cohomologyMap
  map_id C := by
    rw [pairMap_id]
    exact MixedHodgeComplexPair.Map.cohomologyMap_id (pair C n)
  map_comp f g := by
    rw [pairMap_comp]
    exact MixedHodgeComplexPair.Map.cohomologyMap_comp (pairMap g n) (pairMap f n)

/-- The weight filtration is the image of the actual cycles inside the original weight step. -/
theorem cohomology_weight_step (C : CochainComplex MixedHodgeCat.{u} ℤ) (i n : ℤ) :
    (cohomology C i).hodge.weight.step n =
      (((C.X i).hodge.weight.step n).comap (LinearMap.ker (C.d i (i+1)).linear).subtype).map
        (LinearMap.range (pair C i).incoming.linear).mkQ := rfl

/-- The Hodge filtration is the corresponding actual scalar-extended subquotient filtration. -/
theorem cohomology_hodge_step (C : CochainComplex MixedHodgeCat.{u} ℤ) (i p : ℤ) :
    (cohomology C i).hodge.hodge.step p =
      (((C.X i).hodge.hodge.step p).comap
        ((LinearMap.ker (C.d i (i+1)).linear).subtype.baseChange ℂ)).map
          ((LinearMap.range (pair C i).incoming.linear).mkQ.baseChange ℂ) := rfl

end MixedHodgeCochainComplex
end CodexAIGC.MixedHodge
