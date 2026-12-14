import CodexAIGCGenericSpectralSequence

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory

/-- Both filtrations live over the same coefficient field. -/
structure BifilteredCochainComplex (K : Type v) [Field K] extends WeightedCochainComplex.{u} K where
  filtration : ∀ i, DecreasingFiltration K (complex.X i)
  filtration_preserves : ∀ i j p,
    ((filtration i).step p).map (complex.d i j).hom ≤ (filtration j).step p

namespace BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def subcomplexDifferential (p i j : ℤ) :
    (C.filtration i).step p →ₗ[K] (C.filtration j).step p :=
  numeratorMap _ _ (C.complex.d i j).hom
    (fun x hx => C.filtration_preserves i j p ⟨x,hx,rfl⟩)

@[simp] theorem subcomplexDifferential_val (p i j : ℤ) (x : (C.filtration i).step p) :
    (C.subcomplexDifferential p i j x).val=(C.complex.d i j).hom x.val := rfl

def filtrationSubcomplex (p : ℤ) : CochainComplex (ModuleCat.{u} K) ℤ where
  X i := ModuleCat.of K ((C.filtration i).step p)
  d i j := ModuleCat.ofHom (C.subcomplexDifferential p i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (C.complex.d i j).hom x.val=0
    rw [C.complex.shape i j hij]
    rfl
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (C.complex.d j k).hom ((C.complex.d i j).hom x.val)=0
    have h := congrArg (fun f => f.hom x.val) (C.complex.d_comp_d i j k)
    exact h

def filtrationWeightedSubcomplex (p : ℤ) : WeightedCochainComplex.{u} K where
  complex := C.filtrationSubcomplex p
  weight i := (C.weight i).restrict ((C.filtration i).step p)
  weight_preserves := by
    intro i j a
    rintro y ⟨x,hx,rfl⟩
    change (C.complex.d i j).hom x.val ∈ (C.weight j).step a
    exact C.weight_preserves i j a ⟨x.val,hx,rfl⟩

def quotientDifferential (p i j : ℤ) :
    C.complex.X i ⧸ (C.filtration i).step p →ₗ[K]
      C.complex.X j ⧸ (C.filtration j).step p :=
  ((C.filtration i).step p).mapQ ((C.filtration j).step p) (C.complex.d i j).hom
    (fun x hx => C.filtration_preserves i j p ⟨x,hx,rfl⟩)

@[simp] theorem quotientDifferential_mk (p i j : ℤ) (x : C.complex.X i) :
    C.quotientDifferential p i j (((C.filtration i).step p).mkQ x)=
      ((C.filtration j).step p).mkQ ((C.complex.d i j).hom x) := rfl

def filtrationQuotientComplex (p : ℤ) : CochainComplex (ModuleCat.{u} K) ℤ where
  X i := ModuleCat.of K (C.complex.X i ⧸ (C.filtration i).step p)
  d i j := ModuleCat.ofHom (C.quotientDifferential p i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := ((C.filtration i).step p).mkQ_surjective x
    change ((C.filtration j).step p).mkQ ((C.complex.d i j).hom x)=0
    rw [C.complex.shape i j hij]
    exact map_zero _
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := ((C.filtration i).step p).mkQ_surjective x
    change ((C.filtration k).step p).mkQ
      ((C.complex.d j k).hom ((C.complex.d i j).hom x))=0
    have h := congrArg (fun f => f.hom x) (C.complex.d_comp_d i j k)
    change (C.complex.d j k).hom ((C.complex.d i j).hom x)=0 at h
    rw [h,map_zero]

def filtrationWeightedQuotient (p : ℤ) : WeightedCochainComplex.{u} K where
  complex := C.filtrationQuotientComplex p
  weight i := (C.weight i).quotient ((C.filtration i).step p)
  weight_preserves := by
    intro i j a
    rintro y ⟨x,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨(C.complex.d i j).hom z,C.weight_preserves i j a ⟨z,hz,rfl⟩,rfl⟩

def filtrationInclusion (p : ℤ) : C.filtrationSubcomplex p ⟶ C.complex where
  f i := ModuleCat.ofHom ((C.filtration i).step p).subtype
  comm' i j hij := by apply ModuleCat.hom_ext; rfl

def filtrationProjection (p : ℤ) : C.complex ⟶ C.filtrationQuotientComplex p where
  f i := ModuleCat.ofHom ((C.filtration i).step p).mkQ
  comm' i j hij := by apply ModuleCat.hom_ext; rfl

def filtrationWeightedInclusion (p : ℤ) :
    WeightedCochainComplex.Map (C.filtrationWeightedSubcomplex p) C.toWeightedCochainComplex where
  chainMap := C.filtrationInclusion p
  weight_preserves := by
    intro i a
    rintro y ⟨x,hx,rfl⟩
    exact hx

def filtrationWeightedProjection (p : ℤ) :
    WeightedCochainComplex.Map C.toWeightedCochainComplex (C.filtrationWeightedQuotient p) where
  chainMap := C.filtrationProjection p
  weight_preserves := by intro i a; exact le_rfl

theorem filtrationInclusion_projection (p : ℤ) :
    C.filtrationInclusion p ≫ C.filtrationProjection p=0 := by
  ext i x
  exact (Submodule.Quotient.mk_eq_zero _).mpr x.property

theorem filtrationInclusion_injective (p i : ℤ) :
    Function.Injective ((C.filtrationInclusion p).f i).hom := Subtype.val_injective

theorem filtrationProjection_surjective (p i : ℤ) :
    Function.Surjective ((C.filtrationProjection p).f i).hom :=
  ((C.filtration i).step p).mkQ_surjective

/-- Degreewise exactness follows from the actual subspace quotient. -/
theorem filtration_range_eq_kernel (p i : ℤ) :
    LinearMap.range ((C.filtrationInclusion p).f i).hom=
      LinearMap.ker ((C.filtrationProjection p).f i).hom := by
  change LinearMap.range ((C.filtration i).step p).subtype=
    LinearMap.ker ((C.filtration i).step p).mkQ
  rw [Submodule.range_subtype,Submodule.ker_mkQ]

end BifilteredCochainComplex
namespace FilteredRationalCochainComplex
open Complexification

def complexifiedComplex (C : FilteredRationalCochainComplex.{u}) :
    CochainComplex (ModuleCat.{u} ℂ) ℤ where
  X i := ModuleCat.of ℂ (Carrier (C.complex.X i))
  d i j := ModuleCat.ofHom ((C.complex.d i j).hom.baseChange ℂ)
  shape i j hij := by
    apply ModuleCat.hom_ext
    rw [C.complex.shape i j hij]
    exact LinearMap.baseChange_zero
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    change ((C.complex.d j k).hom.baseChange ℂ).comp
      ((C.complex.d i j).hom.baseChange ℂ)=0
    rw [← LinearMap.baseChange_comp]
    have h : (C.complex.d j k).hom.comp (C.complex.d i j).hom=0 :=
      congrArg (fun f => f.hom) (C.complex.d_comp_d i j k)
    rw [h,LinearMap.baseChange_zero]

def toComplexBifiltered (C : FilteredRationalCochainComplex.{u}) :
    BifilteredCochainComplex.{u} ℂ where
  complex := C.complexifiedComplex
  weight i := (C.weight i).complexify
  weight_preserves := by
    intro i j a
    rintro y ⟨x,⟨z,rfl⟩,rfl⟩
    let hP := fun x hx => C.weight_preserves i j a ⟨x,hx,rfl⟩
    refine ⟨(numeratorMap ((C.weight i).step a) ((C.weight j).step a)
      (C.complex.d i j).hom hP).baseChange ℂ z,?_⟩
    exact congrArg (fun f => f z) (complexNumeratorMap_naturality
      ((C.weight i).step a) ((C.weight j).step a) (C.complex.d i j).hom hP)
  filtration := C.hodge
  filtration_preserves := by intro i j p; exact C.hodge_preserves i j p

@[simp] theorem toComplexBifiltered_filtration (C : FilteredRationalCochainComplex.{u}) (i p : ℤ) :
    (C.toComplexBifiltered.filtration i).step p=(C.hodge i).step p := rfl

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
