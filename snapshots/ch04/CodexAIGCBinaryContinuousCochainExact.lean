import CodexAIGCBinaryContinuousSingularRestriction
import Mathlib.Algebra.Exact.Basic

/-! Degreewise exactness of the actual restriction maps for continuous
cochains subordinate to a binary open cover. The gluing is on the native
simplices and uses agreement on the actual intersection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular

open ContinuousSingular NativeSingularCochains

variable (R : Type) [CommRing R]

abbrev DegreeCochain (S : SSet.{0}) (n : ℕ) :=
  Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n)

def degreePullback {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) :
    DegreeCochain R T n →ₗ[R] DegreeCochain R S n :=
  ((dualChainMap (SSet.chainComplexMap f (ModuleCat.of R R))).f n).hom

theorem degreePullback_generator {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (φ : DegreeCochain R T n) (σ : S.obj (op (SimplexCategory.mk n))) :
    degreePullback R f n φ (simplexGenerator S n σ) =
      φ (simplexGenerator T n (f.app _ σ)) := by
  have h := congrArg
    (fun u : ModuleCat.of R R ⟶ (T.chainComplex (ModuleCat.of R R)).X n => u.hom 1)
    (SSet.ι_chainComplexMap_f S T f (ModuleCat.of R R) σ)
  have hgen :
      ((SSet.chainComplexMap f (ModuleCat.of R R)).f n).hom (simplexGenerator S n σ) =
        simplexGenerator T n (f.app _ σ) := by
    simpa only [simplexGenerator, ModuleCat.hom_comp, LinearMap.comp_apply] using! h
  exact congrArg (fun x => φ x) hgen

variable {M : Type} [TopologicalSpace M] (U V : Opens M) (n : ℕ)

abbrev BinarySmall := smallContinuousSingularSet (binaryOpens U V)
private abbrev intoLeft := openIntoSmall (binaryOpens U V) false
private abbrev intoRight := openIntoSmall (binaryOpens U V) true
private abbrev fromInterLeft := inclusionBetweenOpens (show U ⊓ V ≤ U from inf_le_left)
private abbrev fromInterRight := inclusionBetweenOpens (show U ⊓ V ≤ V from inf_le_right)
private abbrev pairCochain :=
  DegreeCochain R (continuousNativeSet U) n × DegreeCochain R (continuousNativeSet V) n

def binaryRestriction : DegreeCochain R (BinarySmall U V) n →ₗ[R] pairCochain R U V n :=
  (degreePullback R (intoLeft U V) n).prod (degreePullback R (intoRight U V) n)

def interDifference : pairCochain R U V n →ₗ[R]
    DegreeCochain R (continuousNativeSet (U ⊓ V : Opens M)) n :=
  (degreePullback R (fromInterLeft U V) n).comp (LinearMap.fst _ _ _) -
    (degreePullback R (fromInterRight U V) n).comp (LinearMap.snd _ _ _)

private theorem into_injective {J : Type} (W : J → Opens M) (j : J) :
    Function.Injective ((openIntoSmall W j).app (op (SimplexCategory.mk n))) := by
  intro x y h
  exact continuousOpenInclusion_injective (W j) n (congrArg Subtype.val h)

private theorem fromInterLeft_injective :
    Function.Injective ((fromInterLeft U V).app (op (SimplexCategory.mk n))) := by
  intro x y h
  apply continuousOpenInclusion_injective (U ⊓ V : Opens M) n
  exact congrArg
    (fun z => (openContinuousSingularMap (Subtype.val : U → M) continuous_subtype_val).app _ z) h

theorem binaryRestriction_injective : Function.Injective (binaryRestriction R U V n) := by
  intro φ ψ h
  apply simplicialCochain_ext _ n
  intro σ
  obtain ⟨j, τ, rfl⟩ := openIntoSmall_jointly_surjective (binaryOpens U V) n σ
  cases j
  · have hleft := congrArg Prod.fst h
    change degreePullback R (intoLeft U V) n φ = degreePullback R (intoLeft U V) n ψ at hleft
    simpa only [degreePullback_generator] using
      congrArg (fun f : DegreeCochain R (continuousNativeSet (binaryOpens U V false)) n =>
        f (simplexGenerator (continuousNativeSet (binaryOpens U V false)) n τ)) hleft
  · have hright := congrArg Prod.snd h
    change degreePullback R (intoRight U V) n φ = degreePullback R (intoRight U V) n ψ at hright
    simpa only [degreePullback_generator] using
      congrArg (fun f : DegreeCochain R (continuousNativeSet (binaryOpens U V true)) n =>
        f (simplexGenerator (continuousNativeSet (binaryOpens U V true)) n τ)) hright

theorem binaryRestriction_exact :
    Function.Exact (binaryRestriction R U V n) (interDifference R U V n) := by
  classical
  let a := op (SimplexCategory.mk n)
  intro p
  constructor
  · intro hp
    have agree (u : (continuousNativeSet U).obj a) (v : (continuousNativeSet V).obj a)
        (h : (intoLeft U V).app a u = (intoRight U V).app a v) :
        p.1 (simplexGenerator (continuousNativeSet U) n u) =
          p.2 (simplexGenerator (continuousNativeSet V) n v) := by
      obtain ⟨z, hu, hv⟩ := binary_common_lift U V n u v h
      have he := congrArg
        (fun f : DegreeCochain R (continuousNativeSet (U ⊓ V : Opens M)) n =>
          f (simplexGenerator (continuousNativeSet (U ⊓ V : Opens M)) n z)) hp
      simp only [interDifference, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply,
        degreePullback_generator, hu, hv] at he
      exact sub_eq_zero.mp he
    have rightLift (σ : (BinarySmall U V).obj a)
        (hl : ¬ ∃ u, (intoLeft U V).app a u = σ) :
        ∃ v, (intoRight U V).app a v = σ := by
      obtain ⟨j, τ, hτ⟩ := openIntoSmall_jointly_surjective (binaryOpens U V) n σ
      cases j
      · exact (hl ⟨τ, hτ⟩).elim
      · exact ⟨τ, hτ⟩
    let values (σ : (BinarySmall U V).obj a) : R :=
      if hl : ∃ u, (intoLeft U V).app a u = σ then
        p.1 (simplexGenerator (continuousNativeSet U) n (Classical.choose hl))
      else
        p.2 (simplexGenerator (continuousNativeSet V) n (Classical.choose (rightLift σ hl)))
    let φ := assignmentCochain (BinarySmall U V) n values
    refine ⟨φ, Prod.ext ?_ ?_⟩
    · change degreePullback R (intoLeft U V) n φ = p.1
      apply simplicialCochain_ext _ n
      intro u
      rw [degreePullback_generator, assignmentCochain_generator]
      have h : ∃ u', (intoLeft U V).app a u' = (intoLeft U V).app a u := ⟨u, rfl⟩
      unfold values
      rw [dif_pos h, into_injective n (binaryOpens U V) false (Classical.choose_spec h)] <;> rfl
    · change degreePullback R (intoRight U V) n φ = p.2
      apply simplicialCochain_ext _ n
      intro v
      rw [degreePullback_generator, assignmentCochain_generator]
      let σ := (intoRight U V).app a v
      change values σ = _
      by_cases h : ∃ u, (intoLeft U V).app a u = σ
      · unfold values
        rw [dif_pos h]
        exact agree _ v (Classical.choose_spec h)
      · unfold values
        rw [dif_neg h]
        rw [into_injective n (binaryOpens U V) true (Classical.choose_spec (rightLift σ h))] <;> rfl
  · rintro ⟨φ, rfl⟩
    apply simplicialCochain_ext _ n
    intro z
    have h : (intoLeft U V).app a ((fromInterLeft U V).app a z) =
        (intoRight U V).app a ((fromInterRight U V).app a z) := Subtype.ext rfl
    simp only [interDifference, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply, degreePullback_generator]
    change (degreePullback R (intoLeft U V) n φ)
        (simplexGenerator (continuousNativeSet (binaryOpens U V false)) n
          ((fromInterLeft U V).app a z)) -
      (degreePullback R (intoRight U V) n φ)
        (simplexGenerator (continuousNativeSet (binaryOpens U V true)) n
          ((fromInterRight U V).app a z)) = 0
    rw [degreePullback_generator, degreePullback_generator, h, sub_self]

theorem interDifference_surjective : Function.Surjective (interDifference R U V n) := by
  classical
  let a := op (SimplexCategory.mk n)
  intro ψ
  let values (u : (continuousNativeSet U).obj a) : R :=
    if h : ∃ z, (fromInterLeft U V).app a z = u then
      ψ (simplexGenerator (continuousNativeSet (U ⊓ V : Opens M)) n (Classical.choose h))
    else 0
  let φ := assignmentCochain (continuousNativeSet U) n values
  refine ⟨(φ, 0), ?_⟩
  apply simplicialCochain_ext _ n
  intro z
  simp only [interDifference, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, degreePullback_generator,
    LinearMap.zero_apply, sub_zero, φ, assignmentCochain_generator]
  have h : ∃ x, (fromInterLeft U V).app a x = (fromInterLeft U V).app a z := ⟨z, rfl⟩
  unfold values
  rw [dif_pos h, fromInterLeft_injective U V n (Classical.choose_spec h)]

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.degreePullback_generator
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryRestriction_injective
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryRestriction_exact
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.interDifference_surjective
