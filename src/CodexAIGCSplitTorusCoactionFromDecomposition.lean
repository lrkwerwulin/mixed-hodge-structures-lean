import CodexAIGCSplitTorusWeightDecomposition
import CodexAIGCRealHodgeSubquotientHelpers

/-! Conversely, an actual internal character grading gives a genuine
coaction of the coordinate Hopf algebra. Coassociativity and counitality
are verified on its actual summands. -/
noncomputable section
open scoped TensorProduct DirectSum
universe u v w
namespace CodexAIGC.MixedHodge.SplitTorus
variable {K : Type u} [Field K] {I : Type v} [AddCommGroup I] [DecidableEq I]
  {V : Type w} [AddCommGroup V] [Module K V]

def coactionFromInternal (A : I → Submodule K V) (hA : DirectSum.IsInternal A) :
    V →ₗ[K] CoordinateAlgebra K I ⊗[K] V := by
  classical
  exact (DirectSum.toModule K I (CoordinateAlgebra K I ⊗[K] V)
    (fun i => (TensorProduct.mk K (CoordinateAlgebra K I) V (character K I i)).comp
      (A i).subtype)).comp (InternalFamily.equivalence A hA).symm.toLinearMap

omit [AddCommGroup I] in
theorem coactionFromInternal_component (A : I → Submodule K V)
    (hA : DirectSum.IsInternal A) (i : I) (x : A i) :
    coactionFromInternal A hA x = character K I i ⊗ₜ[K] (x : V) := by
  classical
  have hx : (InternalFamily.equivalence A hA).symm (x : V) =
      DirectSum.lof K I (fun i => A i) i x := by
    apply (InternalFamily.equivalence A hA).injective
    simp [InternalFamily.equivalence, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  simp [coactionFromInternal, hx]

def ofInternal (A : I → Submodule K V) (hA : DirectSum.IsInternal A) :
    Comodule K I V := by
  classical
  exact {
    coaction := coactionFromInternal A hA
    coassoc := by
      apply InternalFamily.linear_ext A hA
      intro i x
      simp [coactionFromInternal_component, character_comul]
    counit := by
      apply InternalFamily.linear_ext A hA
      intro i x
      simp [coactionFromInternal_component, character_counit] }

omit [AddCommGroup I] in
theorem ofInternal_projection (A : I → Submodule K V)
    (hA : DirectSum.IsInternal A) (i : I) :
    (ofInternal A hA).projection i = InternalFamily.projection A hA i := by
  classical
  apply InternalFamily.linear_ext A hA
  intro j x
  change coefficient K I V i (coactionFromInternal A hA x) = _
  rw [coactionFromInternal_component, coefficient_character_tmul,
    InternalFamily.projection_component]
  split_ifs <;> rfl

omit [AddCommGroup I] in
theorem ofInternal_weightSpace (A : I → Submodule K V)
    (hA : DirectSum.IsInternal A) (i : I) :
    (ofInternal A hA).weightSpace i = A i := by
  classical
  ext x
  constructor
  · intro hx
    have he : (ofInternal A hA).projection i x = x := by
      simpa using (ofInternal A hA).projection_on_weight i i x hx
    rw [ofInternal_projection] at he
    have hm : InternalFamily.projection A hA i x ∈ A i := by
      change (((InternalFamily.equivalence A hA).symm x) i : V) ∈ A i
      exact Subtype.property _
    exact he ▸ hm
  · intro hx
    apply ((ofInternal A hA).mem_weightSpace i x).mpr
    exact coactionFromInternal_component A hA i ⟨x,hx⟩

omit [AddCommGroup I] in
theorem ofInternal_weightSpaces_coaction (D : Comodule K I V) :
    (ofInternal D.weightSpace D.weightSpaces_internal).coaction = D.coaction := by
  classical
  apply InternalFamily.linear_ext D.weightSpace D.weightSpaces_internal
  intro i x
  change coactionFromInternal D.weightSpace D.weightSpaces_internal x = D.coaction x
  rw [coactionFromInternal_component]
  exact ((D.mem_weightSpace i x).mp x.property).symm

end CodexAIGC.MixedHodge.SplitTorus
