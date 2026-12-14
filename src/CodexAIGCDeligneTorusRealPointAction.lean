import CodexAIGCDeligneTorusRealPointEvaluation
import CodexAIGCDeligneTorusRealHodgeEquiv
import CodexAIGCRealDescentMaps

/-! Recovery of a genuine representation of the real Deligne-torus
points on the original real carrier from the actual descended complex
coaction. No separately supplied weight descent or action comparison. -/
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus.DescendedRepresentation
open RealComplexification
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem realPointAction_conjugation (D : DescendedRepresentation (V := V)) (z : ℂˣ)
    (x : Carrier V) :
    D.val.pointAction (realPointEmbedding z) (conj x) =
      conj (D.val.pointAction (realPointEmbedding z) x) := by
  let left : Carrier V →ₛₗ[starRingEnd ℂ] Carrier V :=
    (D.val.pointActionLinear (realPointEmbedding z)).comp conj.toLinearMap
  let right : Carrier V →ₛₗ[starRingEnd ℂ] Carrier V :=
    conj.toLinearMap.comp (D.val.pointActionLinear (realPointEmbedding z))
  have hker : (⨆ i, D.val.weightSpace i) ≤ LinearMap.ker (left-right) := by
    apply iSup_le
    intro i y hy
    change left y-right y=0
    apply sub_eq_zero.mpr
    have hcy : conj y ∈ D.val.weightSpace i.swap :=
      (coactionDescends_iff_weight D.val).mp D.property i y hy
    change D.val.pointActionLinear (realPointEmbedding z) (conj y) =
      conj (D.val.pointActionLinear (realPointEmbedding z) y)
    rw [D.val.pointActionLinear_on_weight _ _ _ hcy,
      D.val.pointActionLinear_on_weight _ _ _ hy,
      conj.map_smulₛₗ, evaluation_realPoint_character_swap]
    rfl
  rw [D.val.weightSpaces_span] at hker
  have hx := hker (show x ∈ (⊤ : Submodule ℂ (Carrier V)) from trivial)
  exact sub_eq_zero.mp hx

/-- Actual original-real linear equivalences, obtained by canonical
real descent and satisfying the group laws. -/
def realPointAction (D : DescendedRepresentation (V := V)) : ℂˣ →* (V ≃ₗ[ℝ] V) where
  toFun z := descentEquiv (D.val.pointAction (realPointEmbedding z))
    (fun x => D.realPointAction_conjugation z x)
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    change descentLinear (D.val.pointAction (realPointEmbedding 1)).toLinearMap = LinearMap.id
    rw [map_one,map_one]
    exact descentLinear_id
  map_mul' z t := by
    apply LinearEquiv.toLinearMap_injective
    change descentLinear (D.val.pointAction (realPointEmbedding (z*t))).toLinearMap =
      (descentLinear (D.val.pointAction (realPointEmbedding z)).toLinearMap).comp
        (descentLinear (D.val.pointAction (realPointEmbedding t)).toLinearMap)
    rw [map_mul,map_mul]
    exact descentLinear_comp _ _ (fun x => D.realPointAction_conjugation t x)

/-- Its genuine scalar extension recovers the actual original coaction's
point representation. -/
theorem realPointAction_baseChange (D : DescendedRepresentation (V := V)) (z : ℂˣ) :
    (D.realPointAction z).toLinearMap.baseChange ℂ =
      (D.val.pointAction (realPointEmbedding z)).toLinearMap :=
  descentEquiv_baseChange _ (fun x => D.realPointAction_conjugation z x)

end CodexAIGC.MixedHodge.ComplexDeligneTorus.DescendedRepresentation