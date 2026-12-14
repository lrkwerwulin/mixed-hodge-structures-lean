import CodexAIGCBifilteredStrictness
import Mathlib.LinearAlgebra.Projection

/-! Actual associated-graded quotients of an internal family with integer weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace InternalWeightedFamily
variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι]

def cutoff (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ) : Submodule K M :=
  ⨆ i,⨆ (_ : wt i ≤ n),A i

def level (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ) : Submodule K M :=
  ⨆ i,⨆ (_ : wt i=n),A i

omit [DecidableEq ι] in
theorem cutoff_mono (A : ι → Submodule K M) (wt : ι → ℤ) {m n : ℤ} (h : m ≤ n) :
    cutoff A wt m ≤ cutoff A wt n :=
  iSup_le fun i => iSup_le fun hi => le_iSup_of_le i (le_iSup_of_le (hi.trans h) le_rfl)

omit [DecidableEq ι] in
theorem level_le_cutoff (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ) :
    level A wt n ≤ cutoff A wt n :=
  iSup_le fun i => iSup_le fun hi => le_iSup_of_le i (le_iSup_of_le (by omega) le_rfl)

omit [DecidableEq ι] in
theorem cutoff_split (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ) :
    cutoff A wt n = cutoff A wt (n-1) ⊔ level A wt n := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases hh : wt i ≤ n-1
    · have hinc : A i ≤ cutoff A wt (n-1) := le_iSup_of_le i (le_iSup_of_le hh le_rfl)
      exact hinc.trans le_sup_left
    · have hinc : A i ≤ level A wt n := le_iSup_of_le i (le_iSup_of_le (by omega) le_rfl)
      exact hinc.trans le_sup_right
  · exact sup_le (cutoff_mono A wt (by omega)) (level_le_cutoff A wt n)

theorem cutoff_disjoint_level (A : ι → Submodule K M) (wt : ι → ℤ)
    (hA : DirectSum.IsInternal A) (n : ℤ) : Disjoint (cutoff A wt (n-1)) (level A wt n) :=
  hA.submodule_iSupIndep.disjoint_biSup_biSup
    (s := {i | wt i ≤ n-1}) (t := {i | wt i=n})
    (Set.disjoint_left.mpr (by intro i hi hj; dsimp at hi hj; omega))

/-- The genuine quotient projection restricted to the weight-n level. -/
def levelProjection (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ) :
    level A wt n →ₗ[K] GradedQuotient (cutoff A wt n) (cutoff A wt (n-1)) :=
  (gradedClass (cutoff A wt n) (cutoff A wt (n-1))).comp
    (Submodule.inclusion (level_le_cutoff A wt n))

private theorem quotient_inclusion_injective (P Q E : Submodule K M) (hEP : E ≤ P)
    (hd : Disjoint Q E) : Function.Injective ((gradedClass P Q).comp (Submodule.inclusion hEP)) := by
  intro x y hxy
  have heq : (gradedClass P Q) (Submodule.inclusion hEP (x-y))=0 := by
    change (gradedClass P Q) (Submodule.inclusion hEP x) = (gradedClass P Q) (Submodule.inclusion hEP y) at hxy
    rw [map_sub,map_sub,hxy,sub_self]
  have hp : (x-y).val ∈ Q := (Submodule.Quotient.mk_eq_zero (relativeSubspace P Q)).mp heq
  have hz : (x-y).val=0 := Submodule.disjoint_def.mp hd _ hp (x-y).property
  apply Subtype.ext
  exact sub_eq_zero.mp hz

theorem levelProjection_injective (A : ι → Submodule K M) (wt : ι → ℤ)
    (hA : DirectSum.IsInternal A) (n : ℤ) : Function.Injective (levelProjection A wt n) :=
  quotient_inclusion_injective _ _ _ (level_le_cutoff A wt n) (cutoff_disjoint_level A wt hA n)
omit [DecidableEq ι] in
theorem levelProjection_surjective (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ) :
    Function.Surjective (levelProjection A wt n) := by
  intro z
  obtain ⟨x,rfl⟩ := (relativeSubspace (cutoff A wt n) (cutoff A wt (n-1))).mkQ_surjective z
  have hx : x.val ∈ cutoff A wt (n-1) ⊔ level A wt n := (le_of_eq (cutoff_split A wt n)) x.property
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
  refine ⟨⟨b,hb⟩,?_⟩
  apply (Submodule.Quotient.eq _).mpr
  change b-x.val ∈ cutoff A wt (n-1)
  rw [← hab]
  have heq : b-(a+b) = -a := by abel
  rw [heq]
  exact Submodule.neg_mem _ ha

/-- The actual graded quotient is canonically equivalent to its weight-n level. -/
def levelProjectionEquiv (A : ι → Submodule K M) (wt : ι → ℤ)
    (hA : DirectSum.IsInternal A) (n : ℤ) :
    level A wt n ≃ₗ[K] GradedQuotient (cutoff A wt n) (cutoff A wt (n-1)) :=
  LinearEquiv.ofBijective (levelProjection A wt n)
    ⟨levelProjection_injective A wt hA n,levelProjection_surjective A wt n⟩

/-- The actual image in the associated graded of one weight-n component. -/
def gradedComponent (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ)
    (i : {i : ι // wt i=n}) :
    Submodule K (GradedQuotient (cutoff A wt n) (cutoff A wt (n-1))) :=
  ((A i.val).comap (cutoff A wt n).subtype).map
    (gradedClass (cutoff A wt n) (cutoff A wt (n-1)))

private theorem map_relative_component (P Q E B : Submodule K M) (hEP : E ≤ P) (hBE : B ≤ E) :
    (B.comap E.subtype).map ((gradedClass P Q).comp (Submodule.inclusion hEP)) =
      (B.comap P.subtype).map (gradedClass P Q) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Submodule.inclusion hEP x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x.val,hBE hx⟩,hx,?_⟩
    apply congrArg (gradedClass P Q)
    exact Subtype.ext rfl

omit [DecidableEq ι] in
private theorem level_component_map (A : ι → Submodule K M) (wt : ι → ℤ) (n : ℤ)
    (i : {i : ι // wt i=n}) :
    ((A i.val).comap (level A wt n).subtype).map (levelProjection A wt n) = gradedComponent A wt n i :=
  map_relative_component _ _ _ _ (level_le_cutoff A wt n)
    (le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl))
/-- The level-n quotient images form a genuine internal direct sum in the actual quotient. -/
theorem gradedComponents_isInternal (A : ι → Submodule K M) (wt : ι → ℤ)
    (hA : DirectSum.IsInternal A) (n : ℤ) : DirectSum.IsInternal (gradedComponent A wt n) := by
  have h : DirectSum.IsInternal (fun i : {i : ι // wt i=n} =>
      (A i.val).comap (level A wt n).subtype) :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep {i | wt i=n}
      (hA.submodule_iSupIndep.comp Subtype.val_injective)
  have hi := LinearMap.iSupIndep_map (levelProjection A wt n) (levelProjection_injective A wt hA n)
    h.submodule_iSupIndep
  have hs : (⨆ i : {i : ι // wt i=n}, ((A i.val).comap (level A wt n).subtype).map
      (levelProjection A wt n)) = ⊤ := by
    rw [← Submodule.map_iSup,h.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ (levelProjection_surjective A wt n)
  simp only [level_component_map] at hi hs
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs

/-- Any partition of the level-n indices is complementary in the actual graded quotient. -/
theorem gradedComponents_isCompl (A : ι → Submodule K M) (wt : ι → ℤ)
    (hA : DirectSum.IsInternal A) (n : ℤ) (s : Set {i : ι // wt i=n}) :
    IsCompl (⨆ i ∈ s,gradedComponent A wt n i)
      (⨆ i ∈ sᶜ,gradedComponent A wt n i) :=
  splitFamily_isCompl (gradedComponent A wt n) (gradedComponents_isInternal A wt hA n) s

/-- Restriction to a weight cutoff selects the intersection of the two sets of indices. -/
theorem restrictedSubfamily_eq (A : ι → Submodule K M) (wt : ι → ℤ)
    (hA : DirectSum.IsInternal A) (n : ℤ) (s : Set ι) :
    (⨆ i ∈ s,A i).comap (cutoff A wt n).subtype =
      ⨆ i : {i : ι // i∈s ∧ wt i ≤ n},(A i.val).comap (cutoff A wt n).subtype := by
  apply Submodule.map_injective_of_injective (cutoff A wt n).injective_subtype
  rw [Submodule.map_comap_subtype,Submodule.map_iSup]
  have hm : ∀ i : {i : ι // i∈s ∧ wt i ≤ n},
      ((A i.val).comap (cutoff A wt n).subtype).map (cutoff A wt n).subtype = A i.val := by
    intro i
    rw [Submodule.map_comap_subtype]
    have hinc : A i.val ≤ cutoff A wt n := le_iSup_of_le i.val (le_iSup_of_le i.property.2 le_rfl)
    exact inf_of_le_right hinc
  simp only [hm]
  rw [inf_comm]
  change (⨆ i ∈ s,A i) ⊓ (⨆ i ∈ {i | wt i ≤ n},A i) = _
  rw [splitFamily_biSup_inf A hA.submodule_iSupIndep s {i | wt i ≤ n}]
  simp only [iSup_subtype,Set.mem_inter_iff,Set.mem_setOf_eq]

omit [DecidableEq ι] in
/-- A component below n vanishes in the actual weight-n quotient. -/
theorem lowerComponent_quotient_eq_bot (A : ι → Submodule K M) (wt : ι → ℤ)
    (n : ℤ) (i : ι) (hi : wt i ≤ n-1) :
    ((A i).comap (cutoff A wt n).subtype).map
      (gradedClass (cutoff A wt n) (cutoff A wt (n-1))) = ⊥ := by
  apply bot_unique
  rintro z ⟨x,hx,rfl⟩
  change (gradedClass (cutoff A wt n) (cutoff A wt (n-1))) x = 0
  apply (Submodule.Quotient.mk_eq_zero (relativeSubspace (cutoff A wt n) (cutoff A wt (n-1)))).mpr
  have hinc : A i ≤ cutoff A wt (n-1) := le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  exact hinc hx

/-- The filtration induced on the actual quotient keeps exactly its eligible weight-n components. -/
theorem gradedSubfamilyImage_eq (A : ι → Submodule K M) (wt : ι → ℤ)
    (hA : DirectSum.IsInternal A) (n : ℤ) (s : Set ι) :
    ((⨆ i ∈ s,A i).comap (cutoff A wt n).subtype).map
      (gradedClass (cutoff A wt n) (cutoff A wt (n-1))) =
      ⨆ i : {i : ι // wt i=n},⨆ (_ : i.val∈s),gradedComponent A wt n i := by
  apply le_antisymm
  · rw [restrictedSubfamily_eq A wt hA n s,Submodule.map_iSup]
    refine iSup_le fun i => ?_
    by_cases hi : wt i.val=n
    · exact le_iSup_of_le ⟨i.val,hi⟩ (le_iSup_of_le i.property.1 le_rfl)
    · rw [lowerComponent_quotient_eq_bot A wt n i.val (by have := i.property; omega)]
      exact bot_le
  · refine iSup_le fun i => iSup_le fun hs => ?_
    apply Submodule.map_mono
    apply Submodule.comap_mono
    exact le_iSup_of_le i.val (le_iSup_of_le hs le_rfl)

end InternalWeightedFamily
end CodexAIGC.MixedHodge






