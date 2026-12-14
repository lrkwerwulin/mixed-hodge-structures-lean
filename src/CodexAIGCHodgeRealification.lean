import CodexAIGCRealPureMorphisms
import CodexAIGCPureHodge

/-! Rational-to-real scalar extension on actual R ⊗[Q] V, with the
canonical comparison C ⊗[R] (R ⊗[Q] V) ≃ C ⊗[Q] V. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

abbrev Realification (V : Type*) [AddCommGroup V] [Module ℚ V] := ℝ ⊗[ℚ] V

def realificationComplexEquiv :
    RealComplexification.Carrier (Realification V) ≃ₗ[ℂ] Complexification.Carrier V :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ V

@[simp] theorem realificationComplexEquiv_tmul (z : ℂ) (r : ℝ) (v : V) :
    realificationComplexEquiv (z ⊗ₜ[ℝ] (r ⊗ₜ[ℚ] v))=(r • z) ⊗ₜ[ℚ] v := rfl

theorem realificationComplexEquiv_conj (x : RealComplexification.Carrier (Realification V)) :
    realificationComplexEquiv (RealComplexification.conj x)=
      Complexification.conj (realificationComplexEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [TensorProduct.tmul_add,map_add,hv,hw]
    | tmul r v => simp

theorem realificationComplexEquiv_conjSubmodule (P : Submodule ℂ (Complexification.Carrier V)) :
    RealComplexification.conjSubmodule (P.comap realificationComplexEquiv.toLinearMap)=
      (Complexification.conjSubmodule P).comap realificationComplexEquiv.toLinearMap := by
  ext x
  simp only [RealComplexification.mem_conjSubmodule,Complexification.mem_conjSubmodule,
    Submodule.mem_comap,LinearEquiv.coe_coe,realificationComplexEquiv_conj]

theorem realificationComplexEquiv_naturality (f : V →ₗ[ℚ] U)
    (x : RealComplexification.Carrier (Realification V)) :
    realificationComplexEquiv ((f.baseChange ℝ).baseChange ℂ x)=
      f.baseChange ℂ (realificationComplexEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [TensorProduct.tmul_add,map_add,hv,hw]
    | tmul r v => simp

variable [FiniteDimensional ℚ V] {k : ℤ}

def PureHodgeStructure.realify (H : PureHodgeStructure V k) :
    RealPureHodgeStructure (Realification V) k where
  hodge := H.hodge.comap realificationComplexEquiv.toLinearMap realificationComplexEquiv.injective
  opposed := by
    intro p
    change IsCompl ((H.hodge.step p).comap realificationComplexEquiv.toLinearMap)
      (RealComplexification.conjSubmodule
        ((H.hodge.step (k-p+1)).comap realificationComplexEquiv.toLinearMap))
    rw [realificationComplexEquiv_conjSubmodule]
    exact (Submodule.orderIsoMapComap realificationComplexEquiv).symm.isCompl_iff.mp (H.opposed p)

@[simp] theorem PureHodgeStructure.realify_hodge_step (H : PureHodgeStructure V k) (p : ℤ) :
    H.realify.hodge.step p=(H.hodge.step p).comap realificationComplexEquiv.toLinearMap := rfl

theorem PureHodgeStructure.realify_component (H : PureHodgeStructure V k) (p q : ℤ) :
    H.realify.component p q=(H.component p q).comap realificationComplexEquiv.toLinearMap := by
  by_cases h : p+q=k
  · rw [RealPureHodgeStructure.component_on_weight _ _ _ h,H.component_on_weight p q h]
    change (H.hodge.step p).comap realificationComplexEquiv.toLinearMap ⊓
      RealComplexification.conjSubmodule ((H.hodge.step q).comap realificationComplexEquiv.toLinearMap)=_
    rw [realificationComplexEquiv_conjSubmodule,Submodule.comap_inf]
  · rw [RealPureHodgeStructure.component_off_weight _ _ _ h,H.component_off_weight p q h]
    exact (LinearMap.ker_eq_bot.mpr realificationComplexEquiv.injective).symm

variable [FiniteDimensional ℚ U]

def PureHodgeMorphism.realify {H : PureHodgeStructure V k} {G : PureHodgeStructure U k}
    (f : PureHodgeMorphism H G) : RealPureHodgeMorphism H.realify G.realify where
  linear := f.linear.baseChange ℝ
  preserves := by
    intro p
    rintro y ⟨x,hx,rfl⟩
    change realificationComplexEquiv ((f.linear.baseChange ℝ).baseChange ℂ x) ∈ G.hodge.step p
    rw [realificationComplexEquiv_naturality]
    exact f.preserves p ⟨realificationComplexEquiv x,hx,rfl⟩

@[simp] theorem PureHodgeMorphism.realify_linear {H : PureHodgeStructure V k}
    {G : PureHodgeStructure U k} (f : PureHodgeMorphism H G) :
    f.realify.linear=f.linear.baseChange ℝ := rfl

end CodexAIGC.MixedHodge
