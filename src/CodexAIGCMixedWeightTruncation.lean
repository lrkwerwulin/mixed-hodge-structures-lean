import CodexAIGCMixedSubquotients
import CodexAIGCPureToMixed
import CodexAIGCHodgeComplexCohomology
import CodexAIGCIsomorphisms

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def restrictedWeightNumerator (W : IncreasingFiltration ℚ V) (P : Submodule ℚ V) (n : ℤ) :
    (W.restrict P).step n →ₗ[ℚ] W.step n :=
  numeratorMap _ _ P.subtype (fun _ hx => hx)

theorem restrictedWeightNumerator_surjective (W : IncreasingFiltration ℚ V)
    (P : Submodule ℚ V) (n : ℤ) (h : W.step n ≤ P) :
    Function.Surjective (restrictedWeightNumerator W P n) := by
  intro x
  exact ⟨⟨⟨x,h x.property⟩,x.property⟩,rfl⟩

theorem subspaceGradedInclusion_surjective (W : IncreasingFiltration ℚ V)
    (P : Submodule ℚ V) (n : ℤ) (h : W.step n ≤ P) :
    Function.Surjective (subspaceGradedInclusion W P n) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ x => exact ⟨gradedClass _ _ ⟨⟨x,h x.property⟩,x.property⟩,rfl⟩

def restrictedWeightGradedEquiv (W : IncreasingFiltration ℚ V) (P : Submodule ℚ V)
    (n : ℤ) (h : W.step n ≤ P) : (W.restrict P).Graded n ≃ₗ[ℚ] W.Graded n :=
  LinearEquiv.ofBijective (subspaceGradedInclusion W P n)
    ⟨subspaceGradedInclusion_injective W P n,subspaceGradedInclusion_surjective W P n h⟩

theorem restricted_inducedGradedHodge_step (W : IncreasingFiltration ℚ V)
    (F : DecreasingFiltration ℂ (Carrier V)) (P : Submodule ℚ V) (n p : ℤ)
    (h : W.step n ≤ P) :
    (inducedGradedHodge (W.restrict P)
      (F.comap (P.subtype.baseChange ℂ) (tensorSubspaceEmbedding_injective P)) n).step p =
      ((inducedGradedHodge W F n).step p).comap
        ((subspaceGradedInclusion W P n).baseChange ℂ) := by
  let a := restrictedWeightNumerator W P n
  let b := (subspaceGradedInclusion W P n).baseChange ℂ
  have he : (P.subtype.baseChange ℂ).comp (((W.restrict P).step n).subtype.baseChange ℂ) =
      ((W.step n).subtype.baseChange ℂ).comp (a.baseChange ℂ) := by
    ext; rfl
  have hp : b.comp (complexGradedProjection ((W.restrict P).step n) ((W.restrict P).step (n-1))) =
      (complexGradedProjection (W.step n) (W.step (n-1))).comp (a.baseChange ℂ) :=
    complexGradedMap_naturality _ _ _ _ P.subtype (fun _ hx => hx) (fun _ hx => hx)
  have hi : Function.Injective b :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (subspaceGradedInclusion_injective W P n)
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨a.baseChange ℂ x,?_,?_⟩
    · change ((W.step n).subtype.baseChange ℂ) (a.baseChange ℂ x) ∈ F.step p
      rw [← LinearMap.comp_apply, ← he, LinearMap.comp_apply]
      exact hx
    · exact (congrArg (fun f => f x) hp).symm
  · rintro ⟨x,hx,hxz⟩
    obtain ⟨y,rfl⟩ := LinearMap.baseChange_surjective ℂ
      (restrictedWeightNumerator_surjective W P n h) x
    refine ⟨y,?_,?_⟩
    · change (P.subtype.baseChange ℂ) (((W.restrict P).step n).subtype.baseChange ℂ y) ∈ F.step p
      rw [← LinearMap.comp_apply, he, LinearMap.comp_apply]
      exact hx
    · apply hi
      exact (congrArg (fun f => f y) hp).trans hxz

theorem restrictedGraded_subsingleton (W : IncreasingFiltration ℚ V) (P : Submodule ℚ V)
    (n : ℤ) (h : P ≤ W.step (n-1)) : Subsingleton ((W.restrict P).Graded n) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply eq_top_iff.mpr
  intro x _
  exact h (x : P).property

namespace MixedHodgeStructure
variable [FiniteDimensional ℚ V]

/-- The actual rational weight subspace with both induced filtrations. -/
def weightTruncation (H : MixedHodgeStructure V) (k : ℤ) :
    MixedHodgeStructure (H.weight.step k) where
  weight := H.weight.restrict (H.weight.step k)
  hodge := H.hodge.comap ((H.weight.step k).subtype.baseChange ℂ) (tensorSubspaceEmbedding_injective _)
  graded_pure := by
    intro n
    by_cases hn : n ≤ k
    · let e := restrictedWeightGradedEquiv H.weight (H.weight.step k) n (H.weight.monotone hn)
      intro p
      rw [restricted_inducedGradedHodge_step _ _ _ _ _ (H.weight.monotone hn),
        restricted_inducedGradedHodge_step _ _ _ _ _ (H.weight.monotone hn)]
      exact ((H.graded n).transport e).opposed p
    · letI := restrictedGraded_subsingleton H.weight (H.weight.step k) n
        (H.weight.monotone (by omega))
      exact isPure_of_subsingleton _ n

@[simp] theorem weightTruncation_weight_step (H : MixedHodgeStructure V) (k n : ℤ) :
    (H.weightTruncation k).weight.step n = (H.weight.step n).comap (H.weight.step k).subtype := rfl

@[simp] theorem weightTruncation_hodge_step (H : MixedHodgeStructure V) (k p : ℤ) :
    (H.weightTruncation k).hodge.step p =
      (H.hodge.step p).comap ((H.weight.step k).subtype.baseChange ℂ) := rfl

def weightInclusion (H : MixedHodgeStructure V) (k : ℤ) :
    MixedHodgeMorphism (H.weightTruncation k) H where
  linear := (H.weight.step k).subtype
  weight_preserves n := by rintro z ⟨x,hx,rfl⟩; exact hx
  hodge_preserves p := by rintro z ⟨x,hx,rfl⟩; exact hx

def weightPredecessorInclusion (H : MixedHodgeStructure V) (k : ℤ) :
    MixedHodgeMorphism (H.weightTruncation (k-1)) (H.weightTruncation k) where
  linear := Submodule.inclusion (H.weight.predecessor_le k)
  weight_preserves n := by rintro z ⟨x,hx,rfl⟩; exact hx
  hodge_preserves p := by
    rintro z ⟨x,hx,rfl⟩
    change ((H.weight.step k).subtype.baseChange ℂ)
      ((Submodule.inclusion (H.weight.predecessor_le k)).baseChange ℂ x) ∈ H.hodge.step p
    have he : ((H.weight.step k).subtype.baseChange ℂ).comp
        ((Submodule.inclusion (H.weight.predecessor_le k)).baseChange ℂ) =
          ((H.weight.step (k-1)).subtype.baseChange ℂ) := by ext; rfl
    rw [← LinearMap.comp_apply, he]
    exact hx

def weightGradedProjection (H : MixedHodgeStructure V) (k : ℤ) :
    MixedHodgeMorphism (H.weightTruncation k) (H.graded k).toMixed where
  linear := gradedClass (H.weight.step k) (H.weight.step (k-1))
  weight_preserves n := by
    by_cases hn : n < k
    · change ((H.weight.step n).comap (H.weight.step k).subtype).map _ ≤
        (IncreasingFiltration.concentrated k).step n
      rw [IncreasingFiltration.concentrated]
      simp only [hn, if_pos]
      rintro z ⟨x,hx,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact H.weight.monotone (by omega) hx
    · change _ ≤ (IncreasingFiltration.concentrated k).step n
      simp [IncreasingFiltration.concentrated,hn]
  hodge_preserves p := by
    rintro z ⟨x,hx,rfl⟩
    change (gradedClass (H.weight.step k) (H.weight.step (k-1))).baseChange ℂ x ∈
      ((H.hodge.step p).comap ((H.weight.step k).subtype.baseChange ℂ)).map
        (complexGradedProjection (H.weight.step k) (H.weight.step (k-1)))
    exact ⟨x,hx,congrArg (fun f => f x) (complexGradedProjection_eq_baseChange (H.weight.step k) (H.weight.step (k-1)))⟩

theorem weight_sequence_exact (H : MixedHodgeStructure V) (k : ℤ) :
    Function.Exact (H.weightPredecessorInclusion k).linear (H.weightGradedProjection k).linear := by
  intro x
  constructor
  · intro hx
    have hxQ := (Submodule.Quotient.mk_eq_zero _).mp hx
    exact ⟨⟨x,hxQ⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr y.property

theorem weight_predecessor_injective (H : MixedHodgeStructure V) (k : ℤ) :
    Function.Injective (H.weightPredecessorInclusion k).linear := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : H.weight.step k => (z : V)) h)

theorem weight_graded_surjective (H : MixedHodgeStructure V) (k : ℤ) :
    Function.Surjective (H.weightGradedProjection k).linear :=
  (relativeSubspace (H.weight.step k) (H.weight.step (k-1))).mkQ_surjective

end MixedHodgeStructure

namespace MixedHodgeCat
open CategoryTheory

def weightTruncationObject (X : MixedHodgeCat) (k : ℤ) : MixedHodgeCat where
  carrier := ModuleCat.of ℚ (X.hodge.weight.step k)
  hodge := X.hodge.weightTruncation k

def weightGradedObject (X : MixedHodgeCat) (k : ℤ) : MixedHodgeCat where
  carrier := ModuleCat.of ℚ (X.hodge.weight.Graded k)
  hodge := (X.hodge.graded k).toMixed

def weightTopIso (X : MixedHodgeCat) (k : ℤ) (hk : X.hodge.weight.step k = ⊤) :
    weightTruncationObject X k ≅ X :=
  isoOfBijective (X.hodge.weightInclusion k)
    ⟨(X.hodge.weight.step k).subtype_injective, by
      intro x
      exact ⟨⟨x,by rw [hk]; trivial⟩,rfl⟩⟩

end MixedHodgeCat
end CodexAIGC.MixedHodge



