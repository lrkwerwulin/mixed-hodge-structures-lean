import CodexAIGCFilteredComplex

/-! Generic same-coefficient weight-filtered cochain complexes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory

structure WeightedCochainComplex (K : Type v) [Field K] where
  complex : CochainComplex (ModuleCat.{u} K) ℤ
  weight : ∀ i : ℤ, IncreasingFiltration K (complex.X i)
  weight_preserves : ∀ i j a : ℤ,
    ((weight i).step a).map (complex.d i j).hom ≤ (weight j).step a

namespace WeightedCochainComplex
variable {K : Type v} [Field K] (C : WeightedCochainComplex.{u} K)

def gradedDifferential (n i j : ℤ) :
    (C.weight i).Graded n →ₗ[K] (C.weight j).Graded n :=
  gradedMap ((C.weight i).step n) ((C.weight i).step (n-1))
    ((C.weight j).step n) ((C.weight j).step (n-1)) (C.complex.d i j).hom
    (fun x hx => C.weight_preserves i j n ⟨x,hx,rfl⟩)
    (fun x hx => C.weight_preserves i j (n-1) ⟨x,hx,rfl⟩)

@[simp] theorem gradedDifferential_class (n i j : ℤ) (x : (C.weight i).step n) :
    C.gradedDifferential n i j
      (gradedClass ((C.weight i).step n) ((C.weight i).step (n-1)) x) =
    gradedClass ((C.weight j).step n) ((C.weight j).step (n-1))
      ⟨(C.complex.d i j).hom x, C.weight_preserves i j n ⟨x,x.property,rfl⟩⟩ := rfl

theorem gradedDifferential_square_zero (n i j k : ℤ) :
    (C.gradedDifferential n j k).comp (C.gradedDifferential n i j) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator n).mkQ_surjective x
  have hz := congrArg (fun t : C.complex.X i ⟶ C.complex.X k => t.hom v.val)
    (C.complex.d_comp_d i j k)
  change gradedClass ((C.weight k).step n) ((C.weight k).step (n-1))
    ⟨(C.complex.d j k).hom ((C.complex.d i j).hom v.val),_⟩ = 0
  have he : (⟨(C.complex.d j k).hom ((C.complex.d i j).hom v.val),
    C.weight_preserves j k n ⟨_,C.weight_preserves i j n ⟨_,v.property,rfl⟩,rfl⟩⟩ :
      (C.weight k).step n) = 0 := Subtype.ext hz
  rw [he,map_zero]

/-- The genuine associated weight-graded mathlib cochain complex. -/
def weightGraded (n : ℤ) : CochainComplex (ModuleCat.{u} K) ℤ where
  X i := ModuleCat.of K ((C.weight i).Graded n)
  d i j := ModuleCat.ofHom (C.gradedDifferential n i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator n).mkQ_surjective x
    have hz := C.complex.shape i j hij
    change gradedClass ((C.weight j).step n) ((C.weight j).step (n-1))
      ⟨(C.complex.d i j).hom v.val,_⟩ = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (C.complex.d i j).hom v.val ∈ (C.weight j).step (n-1)
    rw [hz]
    exact (C.weight j).step (n-1) |>.zero_mem
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    exact C.gradedDifferential_square_zero n i j k


structure Map (C D : WeightedCochainComplex.{u} K) where
  chainMap : C.complex ⟶ D.complex
  weight_preserves : ∀ i a : ℤ,
    ((C.weight i).step a).map (chainMap.f i).hom ≤ (D.weight i).step a

namespace Map
variable {C D E : WeightedCochainComplex.{u} K}

theorem ext {f g : Map C D} (h : f.chainMap=g.chainMap) : f=g := by
  cases f
  cases g
  cases h
  rfl

def id (C : WeightedCochainComplex.{u} K) : Map C C where
  chainMap := 𝟙 C.complex
  weight_preserves := by intro i a; simp

def comp (g : Map D E) (f : Map C D) : Map C E where
  chainMap := f.chainMap ≫ g.chainMap
  weight_preserves := by
    intro i a
    change ((C.weight i).step a).map ((g.chainMap.f i).hom.comp (f.chainMap.f i).hom) ≤ _
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.weight_preserves i a)).trans (g.weight_preserves i a)

end Map

instance : Category (WeightedCochainComplex.{u} K) where
  Hom := Map
  id := Map.id
  comp f g := Map.comp g f
  id_comp f := by apply Map.ext; simp [Map.id,Map.comp]
  comp_id f := by apply Map.ext; simp [Map.id,Map.comp]
  assoc f g h := by apply Map.ext; simp [Map.comp,Category.assoc]

end WeightedCochainComplex

namespace FilteredRationalCochainComplex

def toWeighted (C : FilteredRationalCochainComplex.{u}) : WeightedCochainComplex.{u} ℚ where
  complex := C.complex
  weight := C.weight
  weight_preserves := C.weight_preserves

@[simp] theorem toWeighted_gradedDifferential (C : FilteredRationalCochainComplex.{u}) (a i j : ℤ) :
    C.toWeighted.gradedDifferential a i j=C.gradedDifferential a i j := rfl

@[simp] theorem toWeighted_weightGraded (C : FilteredRationalCochainComplex.{u}) (a : ℤ) :
    C.toWeighted.weightGraded a=C.weightGraded a := rfl

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
