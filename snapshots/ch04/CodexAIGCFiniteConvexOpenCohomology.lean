import CodexAIGCRingFiniteOpenCoverCohomology
import CodexAIGCRingContractibleContinuousCohomology
import CodexAIGCRingContinuousCohomologyFunctor

/-! Actual raw continuous cohomology of finite unions of convex opens.
The pieces inside the union are compared with their actual open subspaces
by an explicit homeomorphism; empty convex intersections are handled by the
native empty-space chain calculation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical

namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

theorem convex_continuousCochain_homology_finite_or_empty
    {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (s : Set E) (hs : Convex ℝ s) (n : ℕ) :
    Module.Finite R (((continuousCochainFunctor R).obj (op (TopCat.of s))).homology n) := by
  by_cases hne : s.Nonempty
  · exact convex_continuousCochain_homology_finite R s hs hne n
  · letI : IsEmpty s := ⟨fun x => hne ⟨x.val, x.property⟩⟩
    exact empty_continuousCochain_homology_finite R s n

def openWithin {E : Type} [TopologicalSpace E] (V U : Opens E) : Opens V :=
  ⟨Subtype.val ⁻¹' U, U.isOpen.preimage continuous_subtype_val⟩

def openWithinHomeo {E : Type} [TopologicalSpace E]
    (V U : Opens E) (hUV : U ≤ V) : openWithin V U ≃ₜ U where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hUV x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun x => x.property)
  continuous_invFun := (continuous_subtype_val.subtype_mk (fun x => hUV x.property)).subtype_mk
    (fun x => x.property)

theorem finiteOpenInf_openWithin {E J : Type} [TopologicalSpace E]
    (V : Opens E) (U : J → Opens E) (t : Finset J) :
    finiteOpenInf (fun j => openWithin V (U j)) t = openWithin V (finiteOpenInf U t) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      rw [finiteOpenInf_empty, finiteOpenInf_empty]
      ext x
      rfl
  | @insert j t hj ih =>
      rw [finiteOpenInf_insert, finiteOpenInf_insert, ih]
      rfl

theorem convex_finiteOpenInf {E J : Type} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] (U : J → Opens E)
    (hU : ∀ j, Convex ℝ (U j : Set E)) (t : Finset J) :
    Convex ℝ (finiteOpenInf U t : Set E) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      rw [finiteOpenInf_empty]
      exact convex_univ
  | @insert j t hj ih =>
      rw [finiteOpenInf_insert]
      exact (hU j).inter ih

section Noetherian
variable [IsNoetherianRing R]
variable {E J : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Finite J]

theorem finiteConvexOpenUnion_continuousCochain_homology_finite_nonempty
    [Nonempty J] (U : J → Opens E) (hU : ∀ j, Convex ℝ (U j : Set E)) (n : ℕ) :
    Module.Finite R
      (((continuousCochainFunctor R).obj (op (TopCat.of (⨆ j, U j : Opens E)))).homology n) := by
  let V : Opens E := ⨆ j, U j
  let W : J → Opens V := fun j => openWithin V (U j)
  have hcover : ∀ x : V, ∃ j, x ∈ W j := by
    intro x
    have hx : x.val ∈ (⨆ j, U j) := x.property
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    exact ⟨j, hj⟩
  have hlocal (t : Finset J) (ht : t.Nonempty) (k : ℕ) :
      Module.Finite R
        (((continuousCochainFunctor R).obj (op (TopCat.of (finiteOpenInf W t)))).homology k) := by
    change Module.Finite R
      (((continuousCochainFunctor R).obj
        (op (TopCat.of (finiteOpenInf (fun j => openWithin V (U j)) t)))).homology k)
    rw [finiteOpenInf_openWithin]
    obtain ⟨j, hj⟩ := ht
    have hUV : finiteOpenInf U t ≤ V :=
      (iInf₂_le j hj).trans (le_iSup U j)
    let e := openWithinHomeo V (finiteOpenInf U t) hUV
    letI : Module.Finite R
        (((continuousCochainFunctor R).obj (op (TopCat.of (finiteOpenInf U t)))).homology k) :=
      convex_continuousCochain_homology_finite_or_empty R _ (convex_finiteOpenInf U hU t) k
    exact continuousCochainHomology_retract_finite R
      (TopCat.ofHom ⟨e, e.continuous_toFun⟩)
      (TopCat.ofHom ⟨e.symm, e.continuous_invFun⟩) (by
        apply ConcreteCategory.hom_ext
        intro x
        change e.symm (e x) = x
        exact e.symm_apply_apply x) k
  exact finiteOpenCover_continuousCochain_homology_finite R (M := V) (J := J) W hcover hlocal n

theorem finiteConvexOpenUnion_continuousCochain_homology_finite
    (U : J → Opens E) (hU : ∀ j, Convex ℝ (U j : Set E)) (n : ℕ) :
    Module.Finite R
      (((continuousCochainFunctor R).obj (op (TopCat.of (⨆ j, U j : Opens E)))).homology n) := by
  classical
  by_cases hJ : Nonempty J
  · letI := hJ
    exact finiteConvexOpenUnion_continuousCochain_homology_finite_nonempty R U hU n
  · letI : IsEmpty J := ⟨fun j => hJ ⟨j⟩⟩
    letI : IsEmpty (⨆ j, U j : Opens E) := ⟨fun x => by
      have hbot : (⨆ j, U j) ≤ (⊥ : Opens E) := iSup_le (fun j => isEmptyElim j)
      exact hbot x.property⟩
    exact empty_continuousCochain_homology_finite R (⨆ j, U j : Opens E) n

end Noetherian
end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.convex_continuousCochain_homology_finite_or_empty
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.openWithinHomeo
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.convex_finiteOpenInf
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.finiteConvexOpenUnion_continuousCochain_homology_finite
