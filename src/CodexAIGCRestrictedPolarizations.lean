import CodexAIGCPolarizedSplitting
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Full induced rational polarizations on pure subobjects and their actual orthogonal complements. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CodexAIGC.MixedHodge
open Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {k : ℤ}
  {H : PureHodgeStructure V k} {J : PureHodgeStructure U k}
namespace RationalPolarization

/-- Strictness of the genuine restricted form gives the exact annihilator filtration. -/
theorem restrictedForm_hodge_map (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) (p : ℤ) :
    (J.hodge.step p).map (LinearMap.baseChange ℂ (P.restrictedForm f)) =
      rationalDualAnnihilator (J.hodge.step (k-p+1)) := by
  have hm := (P.restrictedMorphism f).hodge_step_map_eq p
  have hq : Function.Surjective (LinearMap.baseChange ℂ (P.restrictedForm f)) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using
      (LinearMap.lTensor_surjective ℂ (P.restrictedForm_bijective f hi).2)
  rw [restrictedMorphism_linear,LinearMap.range_eq_top.mpr hq,top_inf_eq] at hm
  rw [dualityTarget,PureHodgeStructure.reweight_hodge_step,
    PureHodgeStructure.tateTwist_hodge_step,PureHodgeStructure.dual_hodge_step] at hm
  simpa only [show 1-(p + -k)=k-p+1 by omega] using hm

/-- Full orthogonal-filtration equality for the actual restricted form. -/
theorem restrictedForm_hodge_orthogonal (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) (p : ℤ) :
    (J.hodge.step p).orthogonalBilin ((P.restrictedForm f).baseChange ℂ) =
      J.hodge.step (k-p+1) := by
  apply le_antisymm
  · intro x hx
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := J.hodge.step (k-p+1))]
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    let a := dualComplexificationEquiv.symm φ
    have ha : a∈rationalDualAnnihilator (J.hodge.step (k-p+1)) := by
      change dualComplexificationEquiv a ∈ (J.hodge.step (k-p+1)).dualAnnihilator
      simpa only [a,LinearEquiv.apply_symm_apply] using hφ
    rw [← P.restrictedForm_hodge_map f hi p] at ha
    obtain ⟨u,hu,heu⟩ := ha
    have hea : dualComplexificationEquiv a=φ := LinearEquiv.apply_symm_apply _ _
    rw [← hea,← heu,complexified_form_toDual]
    exact hx u hu
  · intro x hx u hu
    change (P.restrictedForm f).baseChange ℂ u x=0
    rw [P.restrictedForm_complex]
    have hf : f.linear.baseChange ℂ x ∈
        (H.hodge.step p).orthogonalBilin (P.form.baseChange ℂ) := by
      rw [P.hodge_orthogonal]
      exact f.preserves_step (k-p+1) hx
    exact hf (f.linear.baseChange ℂ u) (f.preserves_step p hu)

/-- All polarization fields are derived on an actual rational pure Hodge subobject. -/
def restrict (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : RationalPolarization J where
  form := P.restrictedForm f
  parity_symmetry := by
    intro x y
    exact P.parity_symmetry (f.linear x) (f.linear y)
  hodge_orthogonal := P.restrictedForm_hodge_orthogonal f hi
  positive_hermitian := by
    constructor
    · intro x y
      rw [P.restrictedForm_weil,P.restrictedForm_weil]
      exact P.hermitian_symmetry _ _
    · exact P.restrictedForm_positive f hi

@[simp] theorem restrict_form (P : RationalPolarization H) (f : PureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : (P.restrict f hi).form=P.restrictedForm f := rfl

/-- The actual image substructure inherits the full rational polarization. -/
def imagePolarization (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    RationalPolarization f.image :=
  P.restrict f.imageInclusion (LinearMap.range f.linear).injective_subtype

/-- The actual orthogonal complementary kernel inherits all polarization conditions. -/
def orthogonalPolarization (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    RationalPolarization (P.orthogonalStructure f) :=
  P.restrict (P.orthogonalMorphism f).kernelInclusion
    (LinearMap.ker (P.orthogonalMorphism f).linear).injective_subtype

@[simp] theorem orthogonalPolarization_form_apply (P : RationalPolarization H)
    (f : PureHodgeMorphism J H) (x y : LinearMap.ker (P.orthogonalMorphism f).linear) :
    (P.orthogonalPolarization f).form x y=P.form (x : V) (y : V) := rfl

/-- Full polarization transported across an actual rational linear equivalence. -/
def transported (P : RationalPolarization H) (e : V ≃ₗ[ℚ] U) :
    RationalPolarization (H.dualTransport e) := by
  let f : PureHodgeMorphism H (H.dualTransport e) := {
    linear := e.toLinearMap
    preserves := by intro p;exact le_rfl }
  exact P.restrict (f.inverse e.bijective)
    (LinearEquiv.ofBijective e.toLinearMap e.bijective).symm.injective

@[simp] theorem transported_form_apply (P : RationalPolarization H) (e : V ≃ₗ[ℚ] U) (x y : U) :
    (P.transported e).form x y=P.form (e.symm x) (e.symm y) := by
  change P.form ((LinearEquiv.ofBijective e.toLinearMap e.bijective).symm x)
    ((LinearEquiv.ofBijective e.toLinearMap e.bijective).symm y)=_
  have he (z : U) : (LinearEquiv.ofBijective e.toLinearMap e.bijective).symm z=e.symm z := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (LinearEquiv.ofBijective e.toLinearMap e.bijective).apply_symm_apply z
  rw [he,he]

/-- The induced pure structure on the literal rational orthogonal-complement carrier. -/
def orthogonalComplementStructure (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    PureHodgeStructure ((LinearMap.range f.linear).orthogonalBilin P.form) k :=
  (P.orthogonalStructure f).dualTransport
    (LinearEquiv.ofEq _ _ (P.orthogonal_kernel_eq f))

/-- Full induced polarization on the literal actual orthogonal complement. -/
def orthogonalComplementPolarization (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    RationalPolarization (P.orthogonalComplementStructure f) :=
  (P.orthogonalPolarization f).transported
    (LinearEquiv.ofEq _ _ (P.orthogonal_kernel_eq f))

@[simp] theorem orthogonalComplementPolarization_form_apply (P : RationalPolarization H)
    (f : PureHodgeMorphism J H) (x y : (LinearMap.range f.linear).orthogonalBilin P.form) :
    (P.orthogonalComplementPolarization f).form x y=P.form (x : V) (y : V) := by
  rw [orthogonalComplementPolarization,transported_form_apply]
  rfl
end RationalPolarization
end CodexAIGC.MixedHodge