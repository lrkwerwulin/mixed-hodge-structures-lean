import CodexAIGCStacksRelativeDimensionDefs431
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.LocalAtTarget

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from exact AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b,
MoreMorphisms/FiniteOverSmooth/FibreDimensionAffine.lean.

The actual scheme-theoretic fibre and its original asFiber point are retained.
The chart ring map is precisely f.appLE U V hVU.  No finite-type, dimension,
flatness or comparison-isomorphism hypothesis is added.

Source-only; new native compilation and axiom inspection remain pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CodexAIGC.Stacks.AffineModules

universe u

namespace CodexAIGC.Stacks.Flatness

/-- Equality of the actual scheme-theoretic fibre and topological fibre local
dimensions at the original point, through the canonical fibre homeomorphism. -/
theorem topologicalKrullDimAt_fiber_asFiber_eq_preimage
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      topologicalKrullDimAt (↥((f : X → S) ⁻¹' {f x})) ⟨x, rfl⟩ := by
  have hpoint : f.fiberHomeo (f x) (f.asFiber x) = ⟨x, rfl⟩ := by
    change f.fiberHomeo (f x) ((f.fiberHomeo (f x)).symm ⟨x, rfl⟩) = _
    exact (f.fiberHomeo (f x)).apply_symm_apply _
  have h := topologicalKrullDimAt_eq_of_isOpenEmbedding
    (f.fiberHomeo (f x)).isOpenEmbedding (f.asFiber x)
  rw [hpoint] at h
  exact h.symm

private theorem localDimension_congr_set {T : Type*} [TopologicalSpace T]
    {s t : Set T} (h : s = t) (x : T) (hs : x ∈ s) (ht : x ∈ t) :
    topologicalKrullDimAt (↥s) ⟨x, hs⟩ = topologicalKrullDimAt (↥t) ⟨x, ht⟩ := by
  subst t
  rfl

/-- On the original compatible affine charts, the local dimension of the
literal fibre at asFiber x equals that of the actual section-ring map at the
prime corresponding to the very same x. -/
theorem topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt
    {X S : Scheme.{u}} (f : X ⟶ S) {x : X} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      RelativeDimension431.relativeDimensionAt Γ(S, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
  letI := (f.appLE U V hVU).hom.toAlgebra
  set φ := (f.appLE U V hVU).hom with hφ
  set e := Scheme.homeoOfIso hV.isoSpec with he
  set p : PrimeSpectrum Γ(S, U) := hU.primeIdealOf ⟨f x, hVU hxV⟩ with hp
  have heq : ∀ v : ↥V, e v = hV.primeIdealOf v := fun v => rfl
  have hcrit : ∀ v : ↥V, (f (v : X) = f x) ↔ PrimeSpectrum.comap φ (hV.primeIdealOf v) = p := by
    intro v
    rw [IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU v.2 (f := f)]
    refine ⟨fun h => by congr 1; exact Subtype.ext h, fun h => ?_⟩
    have h2 := congrArg hU.fromSpec h
    rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h2
  have hopen : Topology.IsOpenEmbedding (Subtype.val ∘ (e.symm : _ → ↥V)) :=
    (V.2.isOpenEmbedding_subtypeVal).comp e.symm.isOpenEmbedding
  have hpre : (Subtype.val ∘ (e.symm : _ → ↥V)) ⁻¹' ((f : X → S) ⁻¹' {f x}) =
      PrimeSpectrum.comap φ ⁻¹' {p} := by
    ext t
    have hid : hV.primeIdealOf (e.symm t) = t :=
      (heq (e.symm t)).symm.trans (e.apply_symm_apply t)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := (hcrit (e.symm t)).1 h
      rwa [hid] at h2
    · exact (hcrit (e.symm t)).2 (by rwa [hid])
  have hesym : e.symm (hV.primeIdealOf ⟨x, hxV⟩) = ⟨x, hxV⟩ :=
    e.symm_apply_eq.mpr (heq ⟨x, hxV⟩).symm
  have hmemq : hV.primeIdealOf ⟨x, hxV⟩ ∈
      (Subtype.val ∘ (e.symm : _ → ↥V)) ⁻¹' ((f : X → S) ⁻¹' {f x}) := by
    change f (Subtype.val (e.symm (hV.primeIdealOf ⟨x, hxV⟩))) = f x
    rw [hesym]
  rw [topologicalKrullDimAt_fiber_asFiber_eq_preimage f x]
  have key := topologicalKrullDimAt_eq_of_isOpenEmbedding
    (hopen.restrictPreimage ((f : X → S) ⁻¹' {f x}))
    ⟨hV.primeIdealOf ⟨x, hxV⟩, hmemq⟩
  have hval : (((f : X → S) ⁻¹' {f x}).restrictPreimage
        (Subtype.val ∘ (e.symm : _ → ↥V))) ⟨hV.primeIdealOf ⟨x, hxV⟩, hmemq⟩ =
      (⟨x, rfl⟩ : ↥((f : X → S) ⁻¹' {f x})) := by
    refine Subtype.ext ?_
    change Subtype.val (e.symm (hV.primeIdealOf ⟨x, hxV⟩)) = x
    rw [hesym]
  rw [hval] at key
  rw [key, RelativeDimension431.relativeDimensionAt]
  refine localDimension_congr_set ?_ _ _ _
  rw [hpre]
  congr 1
  exact Set.singleton_eq_singleton_iff.mpr
    (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV (f := f)).symm

/-- A numerical value of that exact fibre local dimension is transported to
the actual algebra on the two original affine section rings. -/
theorem relativeDimensionAt_appLE_eq_of_fiber_dim
    {X S : Scheme.{u}} (f : X ⟶ S) {x : X} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V)
    {d : WithBot ℕ∞} (hd : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = d) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    RelativeDimension431.relativeDimensionAt Γ(S, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal = d :=
  (topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt f hU hV hVU hxV).symm.trans hd

end CodexAIGC.Stacks.Flatness

#print axioms CodexAIGC.Stacks.Flatness.topologicalKrullDimAt_fiber_asFiber_eq_preimage
#print axioms CodexAIGC.Stacks.Flatness.topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt
#print axioms CodexAIGC.Stacks.Flatness.relativeDimensionAt_appLE_eq_of_fiber_dim
