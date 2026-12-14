import CodexAIGCWeightedTensorMaps
import CodexAIGCTensorScalarMapNaturality
import CodexAIGCNormalizedMixedTensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex.Map
open CategoryTheory HomologicalComplex Complexification
variable {C C' C'' D D' D'' : FilteredRationalCochainComplex.{0}}

def tensor (f : Map C C') (g : Map D D') (N M N' M' : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M'] :
    Map (C.tensor D N M) (C'.tensor D' N' M') where
  chainMap := HomologicalComplex.tensorHom f.chainMap g.chainMap
  weight_preserves := by
    letI : C.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
    letI : D.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (D.complex.IsStrictlyGE M)
    letI : C'.toWeighted.complex.IsStrictlyGE N' := inferInstanceAs (C'.complex.IsStrictlyGE N')
    letI : D'.toWeighted.complex.IsStrictlyGE M' := inferInstanceAs (D'.complex.IsStrictlyGE M')
    intro n p
    exact WeightedCochainComplex.tensorHom_weight_preserves
      (C := C.toWeighted) (C' := C'.toWeighted) (D := D.toWeighted) (D' := D'.toWeighted)
      ⟨f.chainMap,f.weight_preserves⟩ ⟨g.chainMap,g.weight_preserves⟩ N M N' M' n p
  hodge_preserves := by
    letI : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
    letI : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
    letI : C'.toComplexBifiltered.complex.IsStrictlyGE N' := C'.complexified_boundedBelow N'
    letI : D'.toComplexBifiltered.complex.IsStrictlyGE M' := D'.complexified_boundedBelow M'
    intro i p y hy
    obtain ⟨x,hx,rfl⟩ := hy
    change C'.tensorScalarCoordinates D' i
      (((HomologicalComplex.tensorHom f.chainMap g.chainMap).f i).hom.baseChange ℂ x) ∈
      ((C'.toComplexBifiltered.tensor D'.toComplexBifiltered N' M').filtration i).step p
    have hn := congrArg (fun t => t x)
      (tensorScalarCoordinates_naturality f.chainMap g.chainMap i)
    simp only [LinearMap.comp_apply] at hn
    erw [hn]
    have hp := BifilteredCochainComplex.tensorHom_preserves
      (C := C.toComplexBifiltered) (C' := C'.toComplexBifiltered)
      (D := D.toComplexBifiltered) (D' := D'.toComplexBifiltered)
      (actualScalarChainMap f.chainMap) (actualScalarChainMap g.chainMap)
      f.hodge_preserves g.hodge_preserves N M N' M' i p
    exact hp ⟨_,hx,rfl⟩

@[simp] theorem tensor_id (N M : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    tensor (id C) (id D) N M N M = id (C.tensor D N M) := by
  apply ext
  exact CochainTensor.tensorHom_id

theorem tensor_comp (f : Map C C') (f' : Map C' C'')
    (g : Map D D') (g' : Map D' D'') (N M N' M' N'' M'' : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M']
    [C''.complex.IsStrictlyGE N''] [D''.complex.IsStrictlyGE M''] :
    tensor (comp f' f) (comp g' g) N M N'' M'' =
      comp (tensor f' g' N' M' N'' M'') (tensor f g N M N' M') := by
  apply ext
  exact (CochainTensor.tensorHom_comp f.chainMap g.chainMap f'.chainMap g'.chainMap).symm
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex.Map

namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
variable {H H' J J' : NormalizedRationalMixedHodgeComplex.{0}}
/-- Actual filtered morphism on the derived normalized tensor complexes. -/
def tensorMap
    (f : FilteredRationalCochainComplex.Map H.filtered H'.filtered)
    (g : FilteredRationalCochainComplex.Map J.filtered J'.filtered)
    (N M N' M' : ℤ)
    [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
    [H'.filtered.complex.IsStrictlyGE N'] [J'.filtered.complex.IsStrictlyGE M'] :
    FilteredRationalCochainComplex.Map (H.tensor J N M).filtered (H'.tensor J' N' M').filtered :=
  FilteredRationalCochainComplex.Map.tensor f g N M N' M'
end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
