import CodexAIGCNormalizedMixedShift
import CodexAIGCNormalizedMixedHodgeTheorem
import CodexAIGCTateTwist

/-! Tate reindexing in the rational identity-comparison subcase of 3.14 and
3.18 II(i). No real/lattice comparison scalar or sheaf assertion is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex

private theorem quotientEq_hodge {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P Q Q' : Submodule ℚ V) (h : Q = Q') (F : Submodule ℂ (Carrier V)) :
    (F.comap (P.subtype.baseChange ℂ)).map (complexGradedProjection P Q) =
      ((F.comap (P.subtype.baseChange ℂ)).map (complexGradedProjection P Q')).comap
        ((Submodule.quotEquivOfEq (relativeSubspace P Q) (relativeSubspace P Q')
          (congrArg (relativeSubspace P) h)).toLinearMap.baseChange ℂ) := by
  subst Q'
  have he : (Submodule.quotEquivOfEq (relativeSubspace P Q) (relativeSubspace P Q)
      (congrArg (relativeSubspace P) rfl)).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relativeSubspace P Q).mkQ_surjective x
    exact Submodule.quotEquivOfEq_mk _ _ _ v
  rw [he, LinearMap.baseChange_id, Submodule.comap_id]
namespace HodgeFilteredRationalCochainComplex

def tateTwist (C : HodgeFilteredRationalCochainComplex.{u}) (r : ℤ) :
    HodgeFilteredRationalCochainComplex.{u} where
  complex := C.complex
  hodge i := (C.hodge i).shift r
  hodge_preserves i j p := C.hodge_preserves i j (p+r)

theorem tateTwist_cohomologyHodge_step (C : HodgeFilteredRationalCochainComplex.{u})
    (r n p : ℤ) : ((C.tateTwist r).cohomologyHodge n).step p =
      (C.cohomologyHodge n).step (p+r) := rfl

theorem tateTwist_isRationalHodgeComplex (C : HodgeFilteredRationalCochainComplex.{u})
    (r k : ℤ) (h : IsRationalHodgeComplex k C) :
    IsRationalHodgeComplex (k-2*r) (C.tateTwist r) where
  bounded_below := h.bounded_below
  finite_cohomology := h.finite_cohomology
  strict_differential i p := h.strict_differential i (p+r)
  pure_cohomology := by
    intro n p
    rw [tateTwist_cohomologyHodge_step, tateTwist_cohomologyHodge_step]
    have hp := h.pure_cohomology n (p+r)
    have he : k-2*r+n-p+1+r = k+n-(p+r)+1 := by omega
    rw [he]
    exact hp

end HodgeFilteredRationalCochainComplex
namespace FilteredRationalCochainComplex

def tateTwist (C : FilteredRationalCochainComplex.{u}) (r : ℤ) :
    FilteredRationalCochainComplex.{u} where
  complex := C.complex
  weight i := (C.weight i).shift (2*r)
  hodge i := (C.hodge i).shift r
  weight_preserves i j n := C.weight_preserves i j (n+2*r)
  hodge_preserves i j p := C.hodge_preserves i j (p+r)

@[simp] theorem tateTwist_weight_step (C : FilteredRationalCochainComplex.{u}) (r i n : ℤ) :
    ((C.tateTwist r).weight i).step n = (C.weight i).step (n+2*r) := rfl

@[simp] theorem tateTwist_hodge_step (C : FilteredRationalCochainComplex.{u}) (r i p : ℤ) :
    ((C.tateTwist r).hodge i).step p = (C.hodge i).step (p+r) := rfl

theorem tateTwist_cohomologyWeight_step (C : FilteredRationalCochainComplex.{u})
    (r n k : ℤ) : ((C.tateTwist r).cohomologyWeight n).step k =
      (C.cohomologyWeight n).step (k+2*r) := rfl

theorem tateTwist_cohomologyHodge_step (C : FilteredRationalCochainComplex.{u})
    (r n p : ℤ) : ((C.tateTwist r).cohomologyHodge n).step p =
      (C.cohomologyHodge n).step (p+r) := rfl

def tateGradedEquiv (C : FilteredRationalCochainComplex.{u}) (r k i : ℤ) :
    ((C.tateTwist r).weight i).Graded k ≃ₗ[ℚ] (C.weight i).Graded (k+2*r) :=
  Submodule.quotEquivOfEq _ _ (by
    change ((C.weight i).step (k-1+2*r)).comap _ =
      ((C.weight i).step (k+2*r-1)).comap _
    congr 2; omega)

@[simp] theorem tateGradedEquiv_class (C : FilteredRationalCochainComplex.{u})
    (r k i : ℤ) (x : (C.weight i).step (k+2*r)) :
    C.tateGradedEquiv r k i (gradedClass _ _ x) = gradedClass _ _ x :=
  Submodule.quotEquivOfEq_mk _ _ _ x

def tateGradedIso (C : FilteredRationalCochainComplex.{u}) (r k : ℤ) :
    (C.tateTwist r).weightGraded k ≅ C.weightGraded (k+2*r) :=
  Hom.isoOfComponents (fun i => (C.tateGradedEquiv r k i).toModuleIso) (by
    intro i j _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (((C.tateTwist r).weight i).gradedDenominator k).mkQ_surjective x
    change C.gradedDifferential (k+2*r) i j (C.tateGradedEquiv r k i (gradedClass _ _ v)) =
      C.tateGradedEquiv r k j ((C.tateTwist r).gradedDifferential k i j (gradedClass _ _ v))
    rw [tateGradedEquiv_class, gradedDifferential_class, gradedDifferential_class,
      tateGradedEquiv_class]
    rfl)

def tateGradedHodgeIso (C : FilteredRationalCochainComplex.{u}) (r k : ℤ) :
    HodgeFilteredRationalCochainComplex.Iso ((C.tateTwist r).weightGradedHodgeFiltered k)
      ((C.weightGradedHodgeFiltered (k+2*r)).tateTwist r) where
  complexIso := C.tateGradedIso r k
  hodge_step := by
    intro i p
    change (((C.hodge i).step (p+r)).comap
      (((C.weight i).step (k+2*r)).subtype.baseChange ℂ)).map
        (complexGradedProjection _ ((C.weight i).step (k-1+2*r))) =
      ((((C.hodge i).step (p+r)).comap
        (((C.weight i).step (k+2*r)).subtype.baseChange ℂ)).map
          (complexGradedProjection _ ((C.weight i).step (k+2*r-1)))).comap
            ((C.tateGradedEquiv r k i).toLinearMap.baseChange ℂ)
    exact quotientEq_hodge _ _ _ (congrArg (fun a => (C.weight i).step a) (by omega)) _

end FilteredRationalCochainComplex

namespace FilteredRationalCochainComplex.Map
variable {C D E : FilteredRationalCochainComplex.{u}}

def tateTwist (f : Map C D) (r : ℤ) : Map (C.tateTwist r) (D.tateTwist r) where
  chainMap := f.chainMap
  weight_preserves i k := f.weight_preserves i (k+2*r)
  hodge_preserves i p := f.hodge_preserves i (p+r)

@[simp] theorem tateTwist_id (C : FilteredRationalCochainComplex.{u}) (r : ℤ) :
    (id C).tateTwist r = id (C.tateTwist r) := by apply ext; rfl

@[simp] theorem tateTwist_comp (g : Map D E) (f : Map C D) (r : ℤ) :
    (comp g f).tateTwist r = comp (g.tateTwist r) (f.tateTwist r) := by apply ext; rfl

@[simp] theorem tateTwist_cohomologyLinear (f : Map C D) (r n : ℤ) :
    (f.tateTwist r).cohomologyLinear n = f.cohomologyLinear n := rfl

end FilteredRationalCochainComplex.Map

namespace MixedHodgeMorphism
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  {H : MixedHodgeStructure V} {J : MixedHodgeStructure U}

def tateTwist (f : MixedHodgeMorphism H J) (r : ℤ) :
    MixedHodgeMorphism (H.tateTwist r) (J.tateTwist r) where
  linear := f.linear
  weight_preserves k := f.weight_preserves (k+2*r)
  hodge_preserves p := f.hodge_preserves (p+r)

@[simp] theorem tateTwist_linear (f : MixedHodgeMorphism H J) (r : ℤ) :
    (f.tateTwist r).linear = f.linear := rfl

end MixedHodgeMorphism

namespace NormalizedRationalMixedHodgeComplex

theorem tateGraded_isRationalHodgeComplex (H : NormalizedRationalMixedHodgeComplex.{u})
    (r k : ℤ) : IsRationalHodgeComplex k ((H.filtered.tateTwist r).weightGradedHodgeFiltered k) := by
  have h := HodgeFilteredRationalCochainComplex.tateTwist_isRationalHodgeComplex
    (H.filtered.weightGradedHodgeFiltered (k+2*r)) r (k+2*r)
      (H.weightGradedHodgeComplex (k+2*r)).isHodgeComplex
  have h' : IsRationalHodgeComplex k
      ((H.filtered.weightGradedHodgeFiltered (k+2*r)).tateTwist r) := by
    convert h using 1; omega
  exact (H.filtered.tateGradedHodgeIso r k).symm.isRationalHodgeComplex k h'

def tateTwist (H : NormalizedRationalMixedHodgeComplex.{u}) (r : ℤ) :
    NormalizedRationalMixedHodgeComplex.{u} where
  filtered := H.filtered.tateTwist r
  bounded_below := H.bounded_below
  finite_cohomology := H.finite_cohomology
  graded_finite_cohomology k n := (H.tateGraded_isRationalHodgeComplex r k).finite_cohomology n
  graded_strict_differential k i p := (H.tateGraded_isRationalHodgeComplex r k).strict_differential i p
  graded_pure_cohomology k n := (H.tateGraded_isRationalHodgeComplex r k).pure_cohomology n

theorem tateTwist_cohomologyMixed_weight_step (H : NormalizedRationalMixedHodgeComplex.{u})
    (r n k : ℤ) : ((H.tateTwist r).cohomologyMixed n).weight.step k =
      ((H.cohomologyMixed n).tateTwist r).weight.step k := by
  rw [cohomologyMixed_weight_step, MixedHodgeStructure.tateTwist_weight_step,
    cohomologyMixed_weight_step]
  change (H.filtered.cohomologyWeight n).step (k-n+2*r) =
    (H.filtered.cohomologyWeight n).step (k+2*r-n)
  congr 1; omega

theorem tateTwist_cohomologyMixed_hodge_step (H : NormalizedRationalMixedHodgeComplex.{u})
    (r n p : ℤ) : ((H.tateTwist r).cohomologyMixed n).hodge.step p =
      ((H.cohomologyMixed n).tateTwist r).hodge.step p := rfl

/-- The actual identity on homology identifies the two induced Tate filtrations. -/
def tateTwistCohomologyMap (H : NormalizedRationalMixedHodgeComplex.{u}) (r n : ℤ) :
    MixedHodgeMorphism ((H.tateTwist r).cohomologyMixed n)
      ((H.cohomologyMixed n).tateTwist r) where
  linear := LinearMap.id
  weight_preserves k := by rw [Submodule.map_id, H.tateTwist_cohomologyMixed_weight_step]
  hodge_preserves p := by
    rw [LinearMap.baseChange_id, Submodule.map_id, H.tateTwist_cohomologyMixed_hodge_step]

def tateTwistCohomologyInv (H : NormalizedRationalMixedHodgeComplex.{u}) (r n : ℤ) :
    MixedHodgeMorphism ((H.cohomologyMixed n).tateTwist r)
      ((H.tateTwist r).cohomologyMixed n) where
  linear := LinearMap.id
  weight_preserves k := by rw [Submodule.map_id, H.tateTwist_cohomologyMixed_weight_step]
  hodge_preserves p := by
    rw [LinearMap.baseChange_id, Submodule.map_id, H.tateTwist_cohomologyMixed_hodge_step]

@[simp] theorem tateTwistCohomology_inv_hom (H : NormalizedRationalMixedHodgeComplex.{u}) (r n : ℤ) :
    (H.tateTwistCohomologyInv r n).comp (H.tateTwistCohomologyMap r n) =
      MixedHodgeMorphism.id _ := by apply MixedHodgeMorphism.linear_ext; rfl

@[simp] theorem tateTwistCohomology_hom_inv (H : NormalizedRationalMixedHodgeComplex.{u}) (r n : ℤ) :
    (H.tateTwistCohomologyMap r n).comp (H.tateTwistCohomologyInv r n) =
      MixedHodgeMorphism.id _ := by apply MixedHodgeMorphism.linear_ext; rfl

/-- Compatibility is a commuting square of the actual induced homology maps. -/
theorem tateTwistCohomology_naturality {H J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (r n : ℤ) :
    ((H.cohomologyMixedMorphism f n).tateTwist r).comp (H.tateTwistCohomologyMap r n) =
      (J.tateTwistCohomologyMap r n).comp
        ((H.tateTwist r).cohomologyMixedMorphism (J := J.tateTwist r) (f.tateTwist r) n) := by
  apply MixedHodgeMorphism.linear_ext
  rfl

def tateTwistFunctor (r : ℤ) : NormalizedRationalMixedHodgeComplex.{u} ⥤
    NormalizedRationalMixedHodgeComplex.{u} where
  obj H := H.tateTwist r
  map f := f.tateTwist r
  map_id H := FilteredRationalCochainComplex.Map.tateTwist_id H.filtered r
  map_comp f g := FilteredRationalCochainComplex.Map.tateTwist_comp g f r

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge


