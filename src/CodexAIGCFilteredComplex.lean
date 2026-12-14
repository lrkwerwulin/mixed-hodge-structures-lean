import CodexAIGCMixedGradedMorphisms
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-! Degreewise biregular double-filtered rational cochain complexes, built on
mathlib's actual CochainComplex. No graded purity or degeneration is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification

/-- Biregularity is degreewise; the filtration bounds may depend on the degree. -/
structure FilteredRationalCochainComplex where
  complex : CochainComplex (ModuleCat.{u} ℚ) ℤ
  weight : ∀ i : ℤ, IncreasingFiltration ℚ (complex.X i)
  hodge : ∀ i : ℤ, DecreasingFiltration ℂ (Carrier (complex.X i))
  weight_preserves : ∀ i j n : ℤ,
    ((weight i).step n).map (complex.d i j).hom ≤ (weight j).step n
  hodge_preserves : ∀ i j : ℤ,
    (hodge i).Preserves (hodge j) ((complex.d i j).hom.baseChange ℂ)

/-- Filtration preservation descends to the genuine scalar-extended subspace quotient. -/
theorem inducedGradedHodge_preserves {V U : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup U] [Module ℚ U] (W : IncreasingFiltration ℚ V)
    (W' : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier V))
    (F' : DecreasingFiltration ℂ (Carrier U)) (f : V →ₗ[ℚ] U)
    (hW : ∀ n, (W.step n).map f ≤ W'.step n)
    (hF : F.Preserves F' (f.baseChange ℂ)) (n : ℤ) :
    (inducedGradedHodge W F n).Preserves (inducedGradedHodge W' F' n)
      ((gradedMap (W.step n) (W.step (n-1)) (W'.step n) (W'.step (n-1)) f
        (fun x hx => hW n ⟨x,hx,rfl⟩) (fun x hx => hW (n-1) ⟨x,hx,rfl⟩)).baseChange ℂ) := by
  intro p
  change (((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
      (complexGradedProjection (W.step n) (W.step (n-1)))).map _ ≤
    ((F'.step p).comap ((W'.step n).subtype.baseChange ℂ)).map
      (complexGradedProjection (W'.step n) (W'.step (n-1)))
  rintro z ⟨x,⟨y,hy,rfl⟩,rfl⟩
  let hP := fun x hx => hW n ⟨x,hx,rfl⟩
  let hQ := fun x hx => hW (n-1) ⟨x,hx,rfl⟩
  refine ⟨(numeratorMap (W.step n) (W'.step n) f hP).baseChange ℂ y,?_,?_⟩
  · change ((W'.step n).subtype.baseChange ℂ)
      ((numeratorMap (W.step n) (W'.step n) f hP).baseChange ℂ y) ∈ F'.step p
    rw [← LinearMap.comp_apply, complexNumeratorMap_naturality, LinearMap.comp_apply]
    exact hF p ⟨_,hy,rfl⟩
  · exact (congrArg (fun l => l y)
      (complexGradedMap_naturality (W.step n) (W.step (n-1))
        (W'.step n) (W'.step (n-1)) f hP hQ)).symm

namespace FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

theorem weight_biregular (i : ℤ) :
    ∃ a b : ℤ, (C.weight i).step a = ⊥ ∧ (C.weight i).step b = ⊤ :=
  (C.weight i).bounded

theorem hodge_biregular (i : ℤ) :
    ∃ a b : ℤ, (C.hodge i).step a = ⊤ ∧ (C.hodge i).step b = ⊥ :=
  (C.hodge i).bounded

/-- Actual rational quotient differential on W_n / W_{n-1}. -/
def gradedDifferential (n i j : ℤ) :
    (C.weight i).Graded n →ₗ[ℚ] (C.weight j).Graded n :=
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
def weightGraded (n : ℤ) : CochainComplex (ModuleCat.{u} ℚ) ℤ where
  X i := ModuleCat.of ℚ ((C.weight i).Graded n)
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

/-- Induced F on the actual complexification of the rational weight quotient. -/
def gradedHodge (n i : ℤ) : DecreasingFiltration ℂ (Carrier ((C.weight i).Graded n)) :=
  inducedGradedHodge (C.weight i) (C.hodge i) n


theorem gradedDifferential_preserves_hodge (n i j : ℤ) :
    (C.gradedHodge n i).Preserves (C.gradedHodge n j)
      ((C.gradedDifferential n i j).baseChange ℂ) :=
  inducedGradedHodge_preserves (C.weight i) (C.weight j) (C.hodge i) (C.hodge j)
    (C.complex.d i j).hom (C.weight_preserves i j) (C.hodge_preserves i j) n

/-- A filtered map is an actual mathlib chain map preserving both filtrations. -/
structure Map (C D : FilteredRationalCochainComplex.{u}) where
  chainMap : C.complex ⟶ D.complex
  weight_preserves : ∀ i n : ℤ,
    ((C.weight i).step n).map (chainMap.f i).hom ≤ (D.weight i).step n
  hodge_preserves : ∀ i : ℤ,
    (C.hodge i).Preserves (D.hodge i) ((chainMap.f i).hom.baseChange ℂ)

namespace Map
variable {C D E : FilteredRationalCochainComplex.{u}}

theorem ext {f g : Map C D} (h : f.chainMap = g.chainMap) : f = g := by
  cases f
  cases g
  cases h
  rfl

def id (C : FilteredRationalCochainComplex.{u}) : Map C C where
  chainMap := 𝟙 C.complex
  weight_preserves := by intro i n; simp
  hodge_preserves := by
    intro i
    change (C.hodge i).Preserves (C.hodge i) (LinearMap.id.baseChange ℂ)
    rw [LinearMap.baseChange_id]
    exact (C.hodge i).preserves_id

def comp (g : Map D E) (f : Map C D) : Map C E where
  chainMap := f.chainMap ≫ g.chainMap
  weight_preserves := by
    intro i n
    change ((C.weight i).step n).map ((g.chainMap.f i).hom.comp (f.chainMap.f i).hom) ≤ _
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.weight_preserves i n)).trans (g.weight_preserves i n)
  hodge_preserves := by
    intro i
    change (C.hodge i).Preserves (E.hodge i)
      (((g.chainMap.f i).hom.comp (f.chainMap.f i).hom).baseChange ℂ)
    rw [LinearMap.baseChange_comp]
    exact (C.hodge i).preserves_comp (D.hodge i) (E.hodge i) _ _
      (f.hodge_preserves i) (g.hodge_preserves i)

def gradedLinear (f : Map C D) (n i : ℤ) :
    (C.weight i).Graded n →ₗ[ℚ] (D.weight i).Graded n :=
  gradedMap ((C.weight i).step n) ((C.weight i).step (n-1))
    ((D.weight i).step n) ((D.weight i).step (n-1)) (f.chainMap.f i).hom
    (fun x hx => f.weight_preserves i n ⟨x,hx,rfl⟩)
    (fun x hx => f.weight_preserves i (n-1) ⟨x,hx,rfl⟩)

def weightGradedMap (f : Map C D) (n : ℤ) : C.weightGraded n ⟶ D.weightGraded n where
  f i := ModuleCat.ofHom (f.gradedLinear n i)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator n).mkQ_surjective x
    change gradedClass ((D.weight j).step n) ((D.weight j).step (n-1))
      ⟨(D.complex.d i j).hom ((f.chainMap.f i).hom v.val),_⟩ =
      gradedClass ((D.weight j).step n) ((D.weight j).step (n-1))
        ⟨(f.chainMap.f j).hom ((C.complex.d i j).hom v.val),_⟩
    congr 1
    apply Subtype.ext
    exact congrArg (fun t : C.complex.X i ⟶ D.complex.X j => t.hom v.val)
      (f.chainMap.comm i j)

theorem gradedLinear_preserves_hodge (f : Map C D) (n i : ℤ) :
    (C.gradedHodge n i).Preserves (D.gradedHodge n i) ((f.gradedLinear n i).baseChange ℂ) :=
  inducedGradedHodge_preserves (C.weight i) (D.weight i) (C.hodge i) (D.hodge i)
    (f.chainMap.f i).hom (f.weight_preserves i) (f.hodge_preserves i) n

@[simp] theorem weightGradedMap_id (C : FilteredRationalCochainComplex.{u}) (n : ℤ) :
    (id C).weightGradedMap n = 𝟙 (C.weightGraded n) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator n).mkQ_surjective x
  rfl

@[simp] theorem weightGradedMap_comp (g : Map D E) (f : Map C D) (n : ℤ) :
    (comp g f).weightGradedMap n = f.weightGradedMap n ≫ g.weightGradedMap n := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator n).mkQ_surjective x
  rfl

end Map

instance : Category FilteredRationalCochainComplex.{u} where
  Hom := Map
  id := Map.id
  comp f g := Map.comp g f
  id_comp f := by apply Map.ext; simp [Map.id,Map.comp]
  comp_id f := by apply Map.ext; simp [Map.id,Map.comp]
  assoc f g h := by apply Map.ext; simp [Map.comp,Category.assoc]

/-- Functorial associated graded complex, ready for mathlib homology machinery. -/
def weightGradedFunctor (n : ℤ) :
    FilteredRationalCochainComplex.{u} ⥤ CochainComplex (ModuleCat.{u} ℚ) ℤ where
  obj C := C.weightGraded n
  map f := f.weightGradedMap n
  map_id C := Map.weightGradedMap_id C n
  map_comp f g := Map.weightGradedMap_comp g f n

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
