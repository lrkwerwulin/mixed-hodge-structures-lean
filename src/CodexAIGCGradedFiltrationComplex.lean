import CodexAIGCGenericSpectralDual
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

/-- The same-field F subcomplex retains both actual induced filtrations. -/
def filtrationBifilteredSubcomplex (p : ℤ) : BifilteredCochainComplex.{u} K where
  toWeightedCochainComplex := C.filtrationWeightedSubcomplex p
  filtration i := (C.filtration i).restrict ((C.filtration i).step p)
  filtration_preserves := by
    intro i j q
    rintro y ⟨x,hx,rfl⟩
    change (C.complex.d i j).hom x.val ∈ (C.filtration j).step q
    exact C.filtration_preserves i j q ⟨x.val,hx,rfl⟩

/-- Actual Gr_F^p K=F^p K/F^(p+1) K, with the restricted quotient weight filtration. -/
def gradedFiltrationComplex (p : ℤ) : WeightedCochainComplex.{u} K :=
  (C.filtrationBifilteredSubcomplex p).filtrationWeightedQuotient (p+1)

@[simp] theorem gradedFiltrationComplex_weight (p i a : ℤ) :
    ((C.gradedFiltrationComplex p).weight i).step a=
      (((C.weight i).step a).comap ((C.filtration i).step p).subtype).map
        (((C.filtration i).step (p+1)).comap ((C.filtration i).step p).subtype).mkQ := rfl

/-- Each graded differential is induced from the original actual differential. -/
@[simp] theorem gradedFiltrationComplex_differential_mk (p i j : ℤ)
    (x : (C.filtration i).step p) :
    ((C.gradedFiltrationComplex p).complex.d i j).hom
      ((((C.filtration i).step (p+1)).comap ((C.filtration i).step p).subtype).mkQ x)=
    (((C.filtration j).step (p+1)).comap ((C.filtration j).step p).subtype).mkQ
      (C.subcomplexDifferential p i j x) := rfl

/-- Canonical actual F^p complex to its F-graded quotient. -/
def gradedFiltrationProjection (p : ℤ) :
    WeightedCochainComplex.Map (C.filtrationWeightedSubcomplex p) (C.gradedFiltrationComplex p) :=
  (C.filtrationBifilteredSubcomplex p).filtrationWeightedProjection (p+1)

def gradedFiltrationPageProjection (p : ℤ) (r : ℕ) (a n : ℤ) :=
  (C.gradedFiltrationProjection p).spectralMap r a n

end CodexAIGC.MixedHodge.BifilteredCochainComplex
