import CodexAIGCKoszulFiniteQuotientHomology
import CodexAIGCScalarMateUnit
import CodexAIGCHomologyCycleClassNormalization
import CodexAIGCSheafStalkHomologyReflection
import CodexAIGCKoszulComplexStalkRank
import Mathlib.Topology.Sheaves.Abelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.KoszulTopComplexCycle

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
  MixedHodge.PetersSteenbrink.Ch04 HomologyCycleClassNormalization

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev E := ComplexShape.embeddingUpNat

abbrev sourceComplex (p : ℕ) :=
  (extendComplex X.space (algebraMap ℚ ℂ)).obj (koszulComplex D p)

private abbrev point (x : X.space) :=
  SheafFilteredQuasiIsoDetection.stalk ℂ X.space x

private theorem point_additive (x : X.space) : (point (X := X) x).Additive := by
  dsimp only [point]
  infer_instance

attribute [local instance] point_additive

private theorem point_finiteLimits (x : X.space) : PreservesFiniteLimits (point (X := X) x) := by
  dsimp only [point]
  infer_instance

private theorem point_finiteColimits (x : X.space) : PreservesFiniteColimits (point (X := X) x) := by
  dsimp only [point]
  infer_instance

attribute [local instance] point_finiteLimits point_finiteColimits

abbrev stalkSource (p : ℕ) (x : X.space) :=
  ((point (X := X) x).mapHomologicalComplex (.up ℤ)).obj (sourceComplex D p)

def rationalSection (p : ℕ) (V : Opens X.space)
    (y : Fin p → DivisorialGroupRationalRaw D V) :
    ((koszulComplex D p).X (p : ℤ)).obj.obj (op V) :=
  (((koszulModel D p).complex.extendXIso E
      (rfl : E.f p = (p : ℤ))).inv.hom.app (op V))
    ((koszulModel D p).toKoszulTerms.pure p (le_refl p) V (fun _ => 1) y)

/-- Apply the actual scalar adjunction unit to the original top pure section.
Its value is a section of the actual complexified source, before taking germs. -/
def extendedSection (p : ℕ) (V : Opens X.space)
    (y : Fin p → DivisorialGroupRationalRaw D V) :
    ((sourceComplex D p).X (p : ℤ)).obj.obj (op V) :=
  (((complexUnit X.space (algebraMap ℚ ℂ) (koszulComplex D p)).f (p : ℤ)).hom.app (op V))
    (rationalSection D p V y)

theorem above_zero (p : ℕ) (n : ℤ) (hn : (p : ℤ) < n) :
    IsZero ((sourceComplex D p).X n) := by
  letI := KoszulFiniteQuotientHomology.finite_strictLE D p
  change IsZero ((extend X.space (algebraMap ℚ ℂ)).obj ((koszulComplex D p).X n))
  exact (extend X.space (algebraMap ℚ ℂ)).map_isZero
    ((koszulComplex D p).isZero_of_isStrictlyLE (p : ℤ) n hn)

/-- Every specified top section defines an actual cycle: the next finite
source term is genuinely zero, including after scalar extension and stalks. -/
def topCycle (p : ℕ) (x : X.space) (V : Opens X.space) (hx : x ∈ V)
    (y : Fin p → DivisorialGroupRationalRaw D V) :
    ((stalkSource D p x).sc' ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1)).g.hom.ker := by
  let S := (stalkSource D p x).sc' ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1)
  let z := TopCat.Presheaf.germ ((sourceComplex D p).X (p : ℤ)).obj V x hx
    (extendedSection D p V y)
  have hnext : IsZero S.X₃ := (point (X := X) x).map_isZero (above_zero D p ((p : ℤ)+1) (by omega))
  have hg : S.g = 0 := hnext.eq_of_tgt _ _
  refine ⟨z, ?_⟩
  apply LinearMap.mem_ker.mpr
  change S.g z = 0
  rw [hg]
  rfl

def adjacentMap (p : ℕ) {L : CochainComplex (ModuleSheaf ℂ X.space) ℤ}
    (f : sourceComplex D p ⟶ L) (x : X.space) :
    (stalkSource D p x).sc' ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1) ⟶
      (((point (X := X) x).mapHomologicalComplex (.up ℤ)).obj L).sc'
        ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1) where
  τ₁ := (((point (X := X) x).mapHomologicalComplex (.up ℤ)).map f).f ((p : ℤ)-1)
  τ₂ := (((point (X := X) x).mapHomologicalComplex (.up ℤ)).map f).f (p : ℤ)
  τ₃ := (((point (X := X) x).mapHomologicalComplex (.up ℤ)).map f).f ((p : ℤ)+1)
  comm₁₂ := (((point (X := X) x).mapHomologicalComplex (.up ℤ)).map f).comm _ _
  comm₂₃ := (((point (X := X) x).mapHomologicalComplex (.up ℤ)).map f).comm _ _

/-- The actual map on the complexified top cycle is computed on the
actual unit section before taking its germ. No scalar/stalk exchange is assumed. -/
theorem image_value (p : ℕ) {L : CochainComplex (ModuleSheaf ℂ X.space) ℤ}
    (f : sourceComplex D p ⟶ L) (x : X.space) (V : Opens X.space) (hx : x ∈ V)
    (y : Fin p → DivisorialGroupRationalRaw D V) :
    (mapCycle (adjacentMap D p f x) (topCycle D p x V hx y)).val =
      TopCat.Presheaf.germ (L.X (p : ℤ)).obj V x hx
        (((f.f (p : ℤ)).hom.app (op V)) (extendedSection D p V y)) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx
    (f.f (p : ℤ)).hom (extendedSection D p V y)

/-- Relate the actual adjacent stalk homology to the actual stalk of
sheaf homology. Both isomorphisms are the existing canonical comparisons. -/
def scHomologyIso (p : ℕ) (x : X.space) :
    ((stalkSource D p x).sc' ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1)).homology ≅
      KoszulComplexStalkRank.complexStalk D p p x :=
  ((stalkSource D p x).homologyIsoSc' ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1)
    (CochainComplex.prev ℤ (p : ℤ))
    (CochainComplex.next ℤ (p : ℤ))).symm ≪≫
      MixedHodge.mappedCohomologyIso (point (X := X) x) (sourceComplex D p) (p : ℤ)

theorem sc_finite (p : ℕ) (x : X.space) :
    Module.Finite ℂ (((stalkSource D p x).sc'
      ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1)).homology) := by
  letI := KoszulComplexStalkRank.complex_finite D p p (le_refl p) x
  let e := (scHomologyIso D p x).toLinearEquiv.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem sc_finrank_activeFaces (p : ℕ) (x : X.space) (c : AdaptedChart D.component x) :
    Module.finrank ℂ (((stalkSource D p x).sc'
      ((p : ℤ)-1) (p : ℤ) ((p : ℤ)+1)).homology) =
        (AdaptedChartActiveComponents.activeFaces c p).card :=
  (scHomologyIso D p x).toLinearEquiv.finrank_eq.trans
    (KoszulComplexStalkRank.complex_finrank_activeFaces D p p (le_refl p) x c)

end CodexAIGC.KoszulTopComplexCycle

#print axioms CodexAIGC.KoszulTopComplexCycle.above_zero
#print axioms CodexAIGC.KoszulTopComplexCycle.topCycle
#print axioms CodexAIGC.KoszulTopComplexCycle.image_value
#print axioms CodexAIGC.KoszulTopComplexCycle.scHomologyIso
#print axioms CodexAIGC.KoszulTopComplexCycle.sc_finite
#print axioms CodexAIGC.KoszulTopComplexCycle.sc_finrank_activeFaces
