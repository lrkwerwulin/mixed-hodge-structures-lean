import CodexAIGCWeightFiltrationSplitting
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.IncreasingFiltration
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def layerInStep (W : IncreasingFiltration K V) (a : ℤ) : W.layer a →ₗ[K] W.step a where
  toFun x := ⟨x.val,W.layer_le_step a x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def layerToGraded (W : IncreasingFiltration K V) (a : ℤ) : W.layer a →ₗ[K] W.Graded a :=
  (W.gradedDenominator a).mkQ.comp (W.layerInStep a)

theorem layerToGraded_injective (W : IncreasingFiltration K V) (a : ℤ) :
    Function.Injective (W.layerToGraded a) := by
  intro x y hxy
  have hz : W.layerToGraded a (x-y)=0 := by rw [map_sub,hxy,sub_self]
  have hm := (Submodule.Quotient.mk_eq_zero (W.gradedDenominator a)).mp hz
  change (x-y).val ∈ W.step (a-1) at hm
  have hv := Submodule.disjoint_def.mp (W.layer_disjoint_predecessor a)
    (x-y).val hm (x-y).property
  exact sub_eq_zero.mp (Subtype.ext hv)

theorem layerToGraded_surjective (W : IncreasingFiltration K V) (a : ℤ) :
    Function.Surjective (W.layerToGraded a) := by
  intro y
  obtain ⟨x,rfl⟩ := (W.gradedDenominator a).mkQ_surjective y
  have hx := (le_of_eq (W.step_split_layer a)) x.property
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hx
  refine ⟨⟨w,hw⟩,?_⟩
  have hsplit : (⟨v,W.predecessor_le a hv⟩ : W.step a)+W.layerInStep a ⟨w,hw⟩=x :=
    Subtype.ext he
  have hv0 : (W.gradedDenominator a).mkQ ⟨v,W.predecessor_le a hv⟩=0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hv
  change (W.gradedDenominator a).mkQ (W.layerInStep a ⟨w,hw⟩)=_
  rw [← hsplit,map_add,hv0,zero_add]

def layerGradedEquiv (W : IncreasingFiltration K V) (a : ℤ) : W.layer a ≃ₗ[K] W.Graded a :=
  LinearEquiv.ofBijective (W.layerToGraded a)
    ⟨W.layerToGraded_injective a,W.layerToGraded_surjective a⟩

@[simp] theorem layerGradedEquiv_class (W : IncreasingFiltration K V) (a : ℤ) (x : W.layer a) :
    W.layerGradedEquiv a x=(W.gradedDenominator a).mkQ (W.layerInStep a x) := rfl
end CodexAIGC.MixedHodge.IncreasingFiltration

