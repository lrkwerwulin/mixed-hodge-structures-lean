import CodexAIGCBoundedComparisonFunctors
import Mathlib.Algebra.Category.ModuleCat.Descent

/-! Flat extension of scalars acts on the actual bounded-below comparison
chains and preserves their quasi-isomorphisms. Exactness is derived from
flatness and the extension/restriction adjunction. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory CategoryTheory.Limits

variable {R S : Type u} [CommRing R] [CommRing S]

instance extendScalarsAdditive (f : R →+* S) :
    (ModuleCat.extendScalars.{u,u,u} f).Additive where
  map_add {X Y} {g h} := by
    apply ModuleCat.hom_ext
    simp [ModuleCat.extendScalars, ModuleCat.ExtendScalars.map', LinearMap.baseChange_add]
    rfl

theorem extendScalars_preservesHomology (f : R →+* S) (hf : f.Flat) :
    (ModuleCat.extendScalars.{u,u,u} f).PreservesHomology := by
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  infer_instance

def extendBoundedCochain (f : R →+* S) :
    BoundedCochain (ModuleCat.{u} R) ⥤ BoundedCochain (ModuleCat.{u} S) :=
  BoundedCochain.mapFunctor (ModuleCat.extendScalars.{u,u,u} f)

theorem extendBoundedCochain_quasiIso (f : R →+* S) (hf : f.Flat)
    {X Y : BoundedCochain (ModuleCat.{u} R)} (g : X ⟶ Y)
    (hg : BoundedCochain.quasiIso (ModuleCat.{u} R) g) :
    BoundedCochain.quasiIso (ModuleCat.{u} S) ((extendBoundedCochain f).map g) := by
  letI := extendScalars_preservesHomology f hf
  exact BoundedCochain.mapFunctor_quasiIso (ModuleCat.extendScalars f) g hg

def extendPseudoMorphism (f : R →+* S) (hf : f.Flat)
    {X Y : BoundedCochain (ModuleCat.{u} R)}
    (p : BoundedCochain.PseudoMorphism (ModuleCat.{u} R) X Y) :
    BoundedCochain.PseudoMorphism (ModuleCat.{u} S)
      ((extendBoundedCochain f).obj X) ((extendBoundedCochain f).obj Y) := by
  letI := extendScalars_preservesHomology f hf
  exact BoundedCochain.mapPseudoMorphism (ModuleCat.extendScalars f) p

theorem extendPseudoMorphism_isPseudoIso (f : R →+* S) (hf : f.Flat)
    {X Y : BoundedCochain (ModuleCat.{u} R)}
    (p : BoundedCochain.PseudoMorphism (ModuleCat.{u} R) X Y) (hp : p.IsPseudoIso) :
    (extendPseudoMorphism f hf p).IsPseudoIso := by
  exact extendBoundedCochain_quasiIso f hf p.first hp

variable [Algebra R S] [Module.Flat R S]

def algebraExtendPseudoMorphism {X Y : BoundedCochain (ModuleCat.{u} R)}
    (p : BoundedCochain.PseudoMorphism (ModuleCat.{u} R) X Y) :
    BoundedCochain.PseudoMorphism (ModuleCat.{u} S)
      ((extendBoundedCochain (algebraMap R S)).obj X)
      ((extendBoundedCochain (algebraMap R S)).obj Y) :=
  extendPseudoMorphism (algebraMap R S) (RingHom.flat_algebraMap_iff.mpr inferInstance) p

theorem algebraExtendPseudoMorphism_isPseudoIso
    {X Y : BoundedCochain (ModuleCat.{u} R)}
    (p : BoundedCochain.PseudoMorphism (ModuleCat.{u} R) X Y) (hp : p.IsPseudoIso) :
    (algebraExtendPseudoMorphism (R := R) (S := S) p).IsPseudoIso :=
  extendPseudoMorphism_isPseudoIso (algebraMap R S)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) p hp

end CodexAIGC.MixedHodge.Comparison
