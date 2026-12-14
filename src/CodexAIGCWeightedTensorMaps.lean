import CodexAIGCFilteredMixedTensor
import CodexAIGCBifilteredTensorMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K]
  {C C' C'' D D' D'' : WeightedCochainComplex.{u} K}

theorem tensorHom_weight_preserves (f : Map C C') (g : Map D D')
    (N M N' M' n p : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M'] :
    ((C.tensorWeight D N M n).step p).map
      ((HomologicalComplex.tensorHom f.chainMap g.chainMap).f n).hom ≤
      (C'.tensorWeight D' N' M' n).step p := by
  change (⨆ i : ℤ, (((C.weight i).tensorConvolution (D.weight (n-i))).step p).map
    (CochainTensor.inclusion C.complex D.complex n i).hom).map _ ≤ _
  rw [Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
  rw [CochainTensor.tensorHom_inclusion f.chainMap g.chainMap i (n-i) n (by omega) x]
  apply le_iSup (fun i : ℤ => (((C'.weight i).tensorConvolution
    (D'.weight (n-i))).step p).map (CochainTensor.inclusion C'.complex D'.complex n i).hom) i
  refine ⟨_,?_,rfl⟩
  exact increasing_tensorConvolution_preserves _ _ _ _ (f.chainMap.f i).hom
    (g.chainMap.f (n-i)).hom (f.weight_preserves i) (g.weight_preserves (n-i)) p ⟨x,hx,rfl⟩

namespace Map
/-- The genuine total Koszul tensor chain map, with its derived weight preservation. -/
def tensor (f : Map C C') (g : Map D D') (N M N' M' : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    [C'.complex.IsStrictlyGE N'] [D'.complex.IsStrictlyGE M'] :
    Map (C.tensor D N M) (C'.tensor D' N' M') where
  chainMap := HomologicalComplex.tensorHom f.chainMap g.chainMap
  weight_preserves := fun n p => tensorHom_weight_preserves f g N M N' M' n p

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
end Map
end CodexAIGC.MixedHodge.WeightedCochainComplex
