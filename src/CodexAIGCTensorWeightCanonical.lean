import CodexAIGCTensorWeightGraded
import CodexAIGCTensorWeightGradedMap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge
open scoped TensorProduct DirectSum
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem gradedCast_class (P Q P' Q' : Submodule K V) (hP : P=P') (hQ : Q=Q')
    (x : P) :
    LinearEquiv.cast (R := K)
      (M := fun t : Submodule K V × Submodule K V => GradedQuotient t.1 t.2)
      (i := (P,Q)) (j := (P',Q')) (Prod.ext hP hQ) (gradedClass P Q x) =
    gradedClass P' Q' ⟨x.val, hP ▸ x.property⟩ := by
  subst P'
  subst Q'
  rfl

theorem tensorLayerLevelEquiv_of (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) (i : TensorWeightIndex m)
    (x : W.layer i.val.1) (y : Z.layer i.val.2) :
    (tensorLayerLevelEquiv W Z m
      (DirectSum.of (fun j : TensorWeightIndex m => W.layer j.val.1 ⊗[K] Z.layer j.val.2)
        i (x ⊗ₜ[K] y))).val = x.val ⊗ₜ[K] y.val := by
  simp only [tensorLayerLevelEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of, DirectSum.coeLinearMap_of]
  rfl
end CodexAIGC.MixedHodge
