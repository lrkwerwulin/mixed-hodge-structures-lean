import CodexAIGCDelignePageCriterion
import CodexAIGCDeligneStableFiltrations
import CodexAIGCStableHodgeFiltrations
import CodexAIGCHodgeCategories
import CodexAIGCIsomorphisms
import CodexAIGCMixedUniversal

/-! Unconditional algebraic conclusions for normalized rational mixed Hodge
complexes. General comparison pseudo-morphisms, sheaves, hypercohomology,
Tate compatibility and the F spectral sequence remain separate tasks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification
namespace FilteredRationalCochainComplex

/-- Book 3.12(2), concrete rational-complex specialization. -/
theorem stableThreeFiltrations_eq (C : FilteredRationalCochainComplex.{u})
    (hstrict : ∀ r : ℕ, C.PageStrictness r) (a n p : ℤ) :
    (C.stableDirectHodge a n).step p=(C.stableInducedHodge a n).step p ∧
      (C.stableInducedHodge a n).step p=C.stableDualHodgeStep a n p :=
  C.stableThreeFiltrations_eq_of_strict C.hasThreeFiltrationCriterion hstrict a n p

end FilteredRationalCochainComplex

namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

theorem allPageStrictness (r : ℕ) : H.filtered.PageStrictness r :=
  (H.pageStrictness_purity_zero_from_criterion H.filtered.hasDelignePageCriterion r).1

theorem higherDifferential_eq_zero (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.filtered.spectralDifferential r a n=0 :=
  ((H.pageStrictness_purity_zero_from_criterion H.filtered.hasDelignePageCriterion r).2 hr).2 a n |>.1

theorem higherIncoming_eq_zero (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.filtered.spectralIncoming r a n=0 :=
  ((H.pageStrictness_purity_zero_from_criterion H.filtered.hasDelignePageCriterion r).2 hr).2 a n |>.2

theorem higherPagePurity (r : ℕ) (hr : 2 ≤ r) : H.filtered.PagePurity r :=
  ((H.pageStrictness_purity_zero_from_criterion H.filtered.hasDelignePageCriterion r).2 hr).1

def cohomologyMixed (n : ℤ) : MixedHodgeStructure (H.filtered.complex.homology n) :=
  H.cohomologyMixed_from_criterion H.filtered.hasThreeFiltrationCriterion n

@[simp] theorem cohomologyMixed_weight_step (n k : ℤ) :
    (H.cohomologyMixed n).weight.step k=(H.filtered.cohomologyWeight n).step (k-n) := rfl

@[simp] theorem cohomologyMixed_hodge_step (n p : ℤ) :
    (H.cohomologyMixed n).hodge.step p=(H.filtered.cohomologyHodge n).step p := rfl

def cohomologyMixedMorphism {J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    MixedHodgeMorphism (H.cohomologyMixed n) (J.cohomologyMixed n) :=
  H.cohomologyMixedMorphism_from_criterion H.filtered.hasThreeFiltrationCriterion
    J.filtered.hasThreeFiltrationCriterion f n

def cohomologyObject (n : ℤ) : MixedHodgeCat.{u} where
  carrier := H.filtered.complex.homology n
  hodge := H.cohomologyMixed n

end NormalizedRationalMixedHodgeComplex

instance : Category NormalizedRationalMixedHodgeComplex.{u} where
  Hom H J := FilteredRationalCochainComplex.Map H.filtered J.filtered
  id H := FilteredRationalCochainComplex.Map.id H.filtered
  comp f g := FilteredRationalCochainComplex.Map.comp g f
  id_comp f := by apply FilteredRationalCochainComplex.Map.ext; simp [FilteredRationalCochainComplex.Map.id,FilteredRationalCochainComplex.Map.comp]
  comp_id f := by apply FilteredRationalCochainComplex.Map.ext; simp [FilteredRationalCochainComplex.Map.id,FilteredRationalCochainComplex.Map.comp]
  assoc f g h := by apply FilteredRationalCochainComplex.Map.ext; simp [FilteredRationalCochainComplex.Map.comp,Category.assoc]

namespace NormalizedRationalMixedHodgeComplex

def cohomologyFunctor (n : ℤ) : NormalizedRationalMixedHodgeComplex.{u} ⥤ MixedHodgeCat.{u} where
  obj H := H.cohomologyObject n
  map {H J} f := H.cohomologyMixedMorphism f n
  map_id H := by
    apply MixedHodgeMorphism.linear_ext
    exact FilteredRationalCochainComplex.Map.cohomologyLinear_id H.filtered n
  map_comp f g := by
    apply MixedHodgeMorphism.linear_ext
    exact FilteredRationalCochainComplex.Map.cohomologyLinear_comp g f n

def cohomologyIsoOfBijective {H J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : H ⟶ J) (n : ℤ) (hf : Function.Bijective (f.cohomologyLinear n)) :
    H.cohomologyObject n ≅ J.cohomologyObject n :=
  MixedHodgeCat.isoOfBijective (H.cohomologyMixedMorphism f n) hf

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
