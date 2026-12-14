import CodexAIGCPolarization
import CodexAIGCHodgeAdditivity

/-! A polarized rational pure structure splits every Hodge substructure. -/
noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification RationalPolarization

variable {V U : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  {k : ℤ} {H : PureHodgeStructure V k} {J : PureHodgeStructure U k}

namespace PureHodgeMorphism

def tateDual (f : PureHodgeMorphism J H) :
    PureHodgeMorphism (dualityTarget H) (dualityTarget J) where
  linear := f.linear.dualMap
  preserves := by
    intro p
    rw [dualityTarget, PureHodgeStructure.reweight_hodge_step,
      PureHodgeStructure.tateTwist_hodge_step]
    rw [dualityTarget, PureHodgeStructure.reweight_hodge_step,
      PureHodgeStructure.tateTwist_hodge_step]
    exact f.dual.preserves (p + -k)

end PureHodgeMorphism

namespace RationalPolarization

def restrictedForm (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    LinearMap.BilinForm ℚ U := P.form.compl₁₂ f.linear f.linear

theorem restrictedForm_complex (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (x y : Carrier U) :
    (P.restrictedForm f).baseChange ℂ x y =
      P.form.baseChange ℂ (f.linear.baseChange ℂ x) (f.linear.baseChange ℂ y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

theorem restrictedForm_weil (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (x y : Carrier U) :
    weilHermitian J (P.restrictedForm f) x y =
      weilHermitian H P.form (f.linear.baseChange ℂ x) (f.linear.baseChange ℂ y) := by
  unfold weilHermitian
  rw [P.restrictedForm_complex, baseChange_conj]
  have he := congrArg (fun t => t x) (J.weilOperator_natural H f)
  change f.linear.baseChange ℂ (J.weilOperator x) = H.weilOperator (f.linear.baseChange ℂ x) at he
  rw [he]

theorem restrictedForm_positive (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) (x : Carrier U) (hx : x ≠ 0) :
    0 < (weilHermitian J (P.restrictedForm f) x x).re := by
  rw [P.restrictedForm_weil]
  apply P.positive
  intro hz
  exact hx ((complexification_injective f.linear hi) (by simpa using hz))

private theorem separatingLeft_of_positive (J : PureHodgeStructure U k)
    (Q : LinearMap.BilinForm ℚ U)
    (hp : ∀ x : Carrier U, x ≠ 0 → 0 < (weilHermitian J Q x x).re) :
    Q.SeparatingLeft := by
  have hcomplex : (Q.baseChange ℂ).SeparatingLeft := by
    intro x hx
    by_contra hn
    let z := J.weilEquiv.symm x
    have hz : z ≠ 0 := by
      intro hzero
      have he : J.weilEquiv z = x := J.weilEquiv.apply_symm_apply x
      rw [hzero, map_zero] at he
      exact hn he.symm
    have he : J.weilOperator z = x := J.weilEquiv.apply_symm_apply x
    have hvalue : weilHermitian J Q z z = 0 := by unfold weilHermitian; rw [he]; exact hx _
    have hh := hp z hz
    rw [hvalue] at hh
    simp at hh
  intro x hx
  have ht : (1 : ℂ) ⊗ₜ[ℚ] x = 0 := by
    apply hcomplex
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [hx v]
    | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  apply Module.Flat.tensorProduct_mk_injective (R := ℚ) (M := U) (S := ℂ)
  simpa using ht

theorem restrictedForm_injective (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : Function.Injective (P.restrictedForm f) :=
  LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp
    (separatingLeft_of_positive J _ (P.restrictedForm_positive f hi)))

theorem restrictedForm_bijective (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : Function.Bijective (P.restrictedForm f) := by
  refine ⟨P.restrictedForm_injective f hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm : Module.finrank ℚ U = Module.finrank ℚ (Module.Dual ℚ U))).mp
      (P.restrictedForm_injective f hi)

def orthogonalMorphism (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    PureHodgeMorphism H (dualityTarget J) := f.tateDual.comp P.dualityMorphism

def restrictedMorphism (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    PureHodgeMorphism J (dualityTarget J) := (P.orthogonalMorphism f).comp f

theorem restrictedMorphism_linear (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    (P.restrictedMorphism f).linear = P.restrictedForm f := rfl

/-- The retraction is a Hodge morphism, constructed using the nondegenerate restricted form. -/
def retraction (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : PureHodgeMorphism H J :=
  ((P.restrictedMorphism f).inverse (P.restrictedForm_bijective f hi)).comp (P.orthogonalMorphism f)

/-- Every rational pure Hodge substructure of a polarized structure is a direct summand. -/
theorem retraction_comp (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : (P.retraction f hi).comp f = PureHodgeMorphism.id J := by
  apply pureHodgeMorphism_ext
  ext x
  exact (LinearEquiv.ofBijective (P.restrictedMorphism f).linear
    (P.restrictedForm_bijective f hi)).symm_apply_apply x

/-- The complementary kernel is the actual rational orthogonal complement of the substructure. -/
theorem orthogonal_kernel_eq (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    LinearMap.ker (P.orthogonalMorphism f).linear =
      (LinearMap.range f.linear).orthogonalBilin P.form := by
  ext x
  constructor
  · intro hx y hy
    obtain ⟨z, rfl⟩ := hy
    have hz : P.form x (f.linear z) = 0 := congrArg (fun t => t z) hx
    change P.form (f.linear z) x = 0
    rw [P.parity_symmetry, hz, mul_zero]
  · intro hx
    apply LinearMap.ext
    intro z
    change P.form x (f.linear z) = 0
    rw [P.parity_symmetry, hx (f.linear z) ⟨z, rfl⟩, mul_zero]

/-- The actual orthogonal complement carries the induced pure Hodge structure. -/
def orthogonalStructure (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    PureHodgeStructure (LinearMap.ker (P.orthogonalMorphism f).linear) k :=
  (P.orthogonalMorphism f).kernel

theorem orthogonal_isCompl (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) :
    IsCompl (LinearMap.range f.linear) (LinearMap.ker (P.orthogonalMorphism f).linear) := by
  rw [isCompl_iff, codisjoint_iff]
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hk
    obtain ⟨z, rfl⟩ := hx
    have hz : (P.restrictedForm f) z = 0 := hk
    have hzero : z = 0 := (P.restrictedForm_injective f hi) (by simpa using hz)
    simp [hzero]
  · apply top_unique
    intro x _
    let r := (P.retraction f hi).linear x
    have hc : (P.orthogonalMorphism f).linear (f.linear r) =
        (P.orthogonalMorphism f).linear x :=
      (LinearEquiv.ofBijective (P.restrictedMorphism f).linear
        (P.restrictedForm_bijective f hi)).apply_symm_apply _
    refine Submodule.mem_sup.mpr ⟨f.linear r, ⟨r, rfl⟩, x-f.linear r, ?_, ?_⟩
    · change (P.orthogonalMorphism f).linear (x-f.linear r) = 0
      rw [map_sub, hc, sub_self]
    · abel

end RationalPolarization

end CodexAIGC.MixedHodge
