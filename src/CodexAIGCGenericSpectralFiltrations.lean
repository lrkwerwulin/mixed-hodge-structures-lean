import CodexAIGCBifilteredComplex
import CodexAIGCGenericSpectralMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

abbrev page (r : ℕ) (a n : ℤ) := C.toWeightedCochainComplex.SpectralPage r a n

def subcomplexPageMap (p : ℤ) (r : ℕ) (a n : ℤ) :=
  (C.filtrationWeightedInclusion p).spectralMap r a n

def quotientPageMap (p : ℤ) (r : ℕ) (a n : ℤ) :=
  (C.filtrationWeightedProjection p).spectralMap r a n

/-- The direct filtration uses the original same-field F subspace. -/
def pageDirectFiltration (r : ℕ) (a n : ℤ) : DecreasingFiltration K (C.page r a n) :=
  ((C.filtration n).restrict (C.toWeightedCochainComplex.spectralCycles r a n)).map
    (relativeSubspace (C.toWeightedCochainComplex.spectralCycles r a n)
      (C.toWeightedCochainComplex.spectralBoundaries r a n)).mkQ
    (relativeSubspace (C.toWeightedCochainComplex.spectralCycles r a n)
      (C.toWeightedCochainComplex.spectralBoundaries r a n)).mkQ_surjective

def pageHomologyFiltration (r : ℕ) (a n : ℤ)
    (F : DecreasingFiltration K (C.page r a n)) :
    DecreasingFiltration K (C.toWeightedCochainComplex.PageCohomology r a n) :=
  (F.restrict (C.toWeightedCochainComplex.pageCycles r a n)).map
    (LinearMap.range (C.toWeightedCochainComplex.pageIncomingToCycles r a n)).mkQ
    (LinearMap.range (C.toWeightedCochainComplex.pageIncomingToCycles r a n)).mkQ_surjective

/-- Recursive Find uses the proved page homology equivalence, never an axiom. -/
def pageInductiveFiltration (C : BifilteredCochainComplex.{u} K) : (r : ℕ) → (a n : ℤ) →
    DecreasingFiltration K (C.page r a n)
  | 0,a,n => C.pageDirectFiltration 0 a n
  | r+1,a,n =>
    (C.pageHomologyFiltration r a n (pageInductiveFiltration C r a n)).comap
      (C.toWeightedCochainComplex.nextPageEquiv r a n).toLinearMap
      (C.toWeightedCochainComplex.nextPageEquiv r a n).injective

/-- This is the strictness hypothesis of book 3.12, over the actual coefficient field. -/
def PageDifferentialStrict (r : ℕ) : Prop := ∀ a n p : ℤ,
  ((C.pageInductiveFiltration r a n).step p).map
      (C.toWeightedCochainComplex.spectralDifferential r a n)=
    LinearMap.range (C.toWeightedCochainComplex.spectralDifferential r a n) ⊓
      (C.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step p

 theorem subcomplexPageMap_quotientPageMap (p : ℤ) (r : ℕ) (a n : ℤ) :
    (C.quotientPageMap p r a n).comp (C.subcomplexPageMap p r a n)=0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace
    ((C.filtrationWeightedSubcomplex p).spectralCycles r a n)
    ((C.filtrationWeightedSubcomplex p).spectralBoundaries r a n)).mkQ_surjective x
  change gradedClass _ _ ⟨((C.filtration n).step p).mkQ v.val.val,_⟩=0
  have h : ((C.filtration n).step p).mkQ v.val.val=0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr v.val.property
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change ((C.filtration n).step p).mkQ v.val.val ∈
    (C.filtrationWeightedQuotient p).spectralBoundaries r a n
  rw [h]
  exact Submodule.zero_mem _

/-- On every page, the image of the actual F subcomplex is the direct filtration. -/
 theorem range_subcomplexPageMap (p : ℤ) (r : ℕ) (a n : ℤ) :
    LinearMap.range (C.subcomplexPageMap p r a n)=
      (C.pageDirectFiltration r a n).step p := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := (relativeSubspace
      ((C.filtrationWeightedSubcomplex p).spectralCycles r a n)
      ((C.filtrationWeightedSubcomplex p).spectralBoundaries r a n)).mkQ_surjective x
    refine ⟨⟨v.val.val,?_⟩,v.val.property,rfl⟩
    exact v.property
  · rintro y ⟨x,hx,rfl⟩
    let v : (C.filtrationWeightedSubcomplex p).spectralCycles r a n :=
      ⟨⟨x.val,hx⟩,x.property⟩
    exact ⟨gradedClass _ _ v,rfl⟩

 theorem subcomplexPageMap_zero_injective (p a n : ℤ) :
    Function.Injective (C.subcomplexPageMap p 0 a n) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨v,rfl⟩ := (relativeSubspace
    ((C.filtrationWeightedSubcomplex p).spectralCycles 0 a n)
    ((C.filtrationWeightedSubcomplex p).spectralBoundaries 0 a n)).mkQ_surjective x
  change gradedClass (C.toWeightedCochainComplex.spectralCycles 0 a n)
    (C.toWeightedCochainComplex.spectralBoundaries 0 a n) ⟨v.val.val,_⟩=0 at hx
  have h := (Submodule.Quotient.mk_eq_zero _).mp hx
  change v.val.val ∈ C.toWeightedCochainComplex.spectralBoundaries 0 a n at h
  rw [WeightedCochainComplex.spectralBoundaries_zero] at h
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change v.val ∈ (C.filtrationWeightedSubcomplex p).spectralBoundaries 0 a n
  rw [WeightedCochainComplex.spectralBoundaries_zero]
  exact h

 theorem quotientPageMap_zero_surjective (p a n : ℤ) :
    Function.Surjective (C.quotientPageMap p 0 a n) := by
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace
    ((C.filtrationWeightedQuotient p).spectralCycles 0 a n)
    ((C.filtrationWeightedQuotient p).spectralBoundaries 0 a n)).mkQ_surjective x
  have hv := v.property.1
  obtain ⟨z,hz,hzv⟩ := hv
  have hzcycle : z ∈ C.toWeightedCochainComplex.spectralCycles 0 a n := by
    rw [WeightedCochainComplex.spectralCycles_zero]
    exact hz
  refine ⟨gradedClass _ _ ⟨z,hzcycle⟩,?_⟩
  change gradedClass _ _ ⟨((C.filtration n).step p).mkQ z,_⟩=gradedClass _ _ v
  apply congrArg (gradedClass _ _)
  exact Subtype.ext hzv

 theorem page_zero_range_eq_kernel (p a n : ℤ) :
    LinearMap.range (C.subcomplexPageMap p 0 a n)=
      LinearMap.ker (C.quotientPageMap p 0 a n) := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    exact congrArg (fun f => f x) (C.subcomplexPageMap_quotientPageMap p 0 a n)
  · intro x hx
    obtain ⟨v,rfl⟩ := (relativeSubspace
      (C.toWeightedCochainComplex.spectralCycles 0 a n)
      (C.toWeightedCochainComplex.spectralBoundaries 0 a n)).mkQ_surjective x
    change gradedClass _ _ ⟨((C.filtration n).step p).mkQ v.val,_⟩=0 at hx
    have h := (Submodule.Quotient.mk_eq_zero _).mp hx
    change ((C.filtration n).step p).mkQ v.val ∈
      (C.filtrationWeightedQuotient p).spectralBoundaries 0 a n at h
    rw [WeightedCochainComplex.spectralBoundaries_zero] at h
    obtain ⟨z,hz,hzv⟩ := h
    have hF : v.val-z ∈ (C.filtration n).step p := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change ((C.filtration n).step p).mkQ (v.val-z)=0
      rw [map_sub,hzv,sub_self]
    have hzcycle : z ∈ C.toWeightedCochainComplex.spectralCycles 0 a n := by
      rw [WeightedCochainComplex.spectralCycles_zero]
      exact (C.weight n).predecessor_le a hz
    let zc : C.toWeightedCochainComplex.spectralCycles 0 a n := ⟨z,hzcycle⟩
    let w : (C.filtrationWeightedSubcomplex p).spectralCycles 0 a n :=
      ⟨⟨v.val-z,hF⟩,by
        rw [WeightedCochainComplex.spectralCycles_zero]
        exact (C.weight n).step a |>.sub_mem v.property.1
          ((C.weight n).predecessor_le a hz)⟩
    refine ⟨gradedClass _ _ w,?_⟩
    change gradedClass _ _ (v-zc)=gradedClass _ _ v
    rw [map_sub]
    have hz0 : gradedClass (C.toWeightedCochainComplex.spectralCycles 0 a n)
        (C.toWeightedCochainComplex.spectralBoundaries 0 a n) zc=0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change z ∈ C.toWeightedCochainComplex.spectralBoundaries 0 a n
      rw [WeightedCochainComplex.spectralBoundaries_zero]
      exact hz
    rw [hz0,sub_zero]

/-- Strictness expressed at the incoming differential, with its actual target indices. -/
def PageIncomingStrict (r : ℕ) : Prop := ∀ a n p : ℤ,
  ((C.pageInductiveFiltration r (a+(r:ℤ)) (n-1)).step p).map
      (C.toWeightedCochainComplex.spectralIncoming r a n)=
    LinearMap.range (C.toWeightedCochainComplex.spectralIncoming r a n) ⊓
      (C.pageInductiveFiltration r a n).step p

 theorem subcomplexPage_injective_and_range_inductive (p : ℤ) (r : ℕ)
    (hstrict : ∀ s < r, C.PageIncomingStrict s) : ∀ a n : ℤ,
    Function.Injective (C.subcomplexPageMap p r a n) ∧
      LinearMap.range (C.subcomplexPageMap p r a n)=
        (C.pageInductiveFiltration r a n).step p := by
  induction r with
  | zero =>
    intro a n
    exact ⟨C.subcomplexPageMap_zero_injective p a n,C.range_subcomplexPageMap p 0 a n⟩
  | succ r ih =>
    have hr : ∀ a n : ℤ, Function.Injective (C.subcomplexPageMap p r a n) ∧
        LinearMap.range (C.subcomplexPageMap p r a n)=
          (C.pageInductiveFiltration r a n).step p :=
      ih (fun s hs => hstrict s (Nat.lt_trans hs (Nat.lt_succ_self r)))
    intro a n
    let f := C.filtrationWeightedInclusion p
    have hinj := f.pageCohomologyMap_injective_of_strict r a n (hr a n).1
      (by
        change (LinearMap.range (C.subcomplexPageMap p r (a+(r:ℤ)) (n-1))).map
          (C.toWeightedCochainComplex.spectralIncoming r a n)=
            LinearMap.range (C.toWeightedCochainComplex.spectralIncoming r a n) ⊓
              LinearMap.range (C.subcomplexPageMap p r a n)
        rw [(hr (a+(r:ℤ)) (n-1)).2,(hr a n).2]
        exact hstrict r (Nat.lt_succ_self r) a n p)
    refine ⟨f.spectralMap_succ_injective r a n hinj,?_⟩
    have hrange := f.range_pageCohomologyMap r a n (hr (a-(r:ℤ)) (n+1)).1
    change LinearMap.range (f.pageCohomologyMap r a n)=
      ((LinearMap.range (C.subcomplexPageMap p r a n)).comap
        (C.toWeightedCochainComplex.pageCycles r a n).subtype).map
          (LinearMap.range (C.toWeightedCochainComplex.pageIncomingToCycles r a n)).mkQ at hrange
    rw [(hr a n).2] at hrange
    have hnext := f.range_spectralMap_succ r a n
    rw [hrange] at hnext
    exact hnext

 theorem PageDifferentialStrict.toIncoming {r : ℕ} (h : C.PageDifferentialStrict r) :
    C.PageIncomingStrict r := by
  have ht : ∀ a n b m : ℤ, ∀ (hab : a-(r:ℤ)=b) (hnm : n+1=m), ∀ p : ℤ,
      ((C.pageInductiveFiltration r a n).step p).map
        (C.toWeightedCochainComplex.spectralDifferentialTo r a n b m hab hnm)=
      LinearMap.range (C.toWeightedCochainComplex.spectralDifferentialTo r a n b m hab hnm) ⊓
        (C.pageInductiveFiltration r b m).step p := by
    intro a n b m hab hnm p
    subst b
    subst m
    exact h a n p
  intro a n p
  rw [C.toWeightedCochainComplex.spectralIncoming_eq_differentialTo]
  exact ht _ _ _ _ _ _ p

 theorem subcomplexPage_injective_and_range_inductive_of_differential_strict
    (p : ℤ) (r : ℕ) (hstrict : ∀ s < r, C.PageDifferentialStrict s) : ∀ a n : ℤ,
    Function.Injective (C.subcomplexPageMap p r a n) ∧
      LinearMap.range (C.subcomplexPageMap p r a n)=
        (C.pageInductiveFiltration r a n).step p :=
  C.subcomplexPage_injective_and_range_inductive p r
    (fun s hs => (hstrict s hs).toIncoming C)

/-- The actual III-7 sequence is short exact through every strictly controlled page. -/
 theorem subcomplexPage_shortExact (p : ℤ) (r : ℕ)
    (hstrict : ∀ s < r, C.PageDifferentialStrict s) : ∀ a n : ℤ,
    Function.Injective (C.subcomplexPageMap p r a n) ∧
      LinearMap.range (C.subcomplexPageMap p r a n)=LinearMap.ker (C.quotientPageMap p r a n) ∧
        Function.Surjective (C.quotientPageMap p r a n) := by
  have hinc := C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hstrict
  suffices hh : ∀ a n : ℤ,
      LinearMap.range (C.subcomplexPageMap p r a n)=LinearMap.ker (C.quotientPageMap p r a n) ∧
        Function.Surjective (C.quotientPageMap p r a n) by
    intro a n
    exact ⟨(hinc a n).1,hh a n⟩
  induction r with
  | zero =>
    intro a n
    exact ⟨C.page_zero_range_eq_kernel p a n,C.quotientPageMap_zero_surjective p a n⟩
  | succ r ih =>
    have hs : ∀ s < r, C.PageDifferentialStrict s :=
      fun s hs => hstrict s (Nat.lt_trans hs (Nat.lt_succ_self r))
    have hi := C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hs
    have hh := ih hs hi
    intro a n
    let f := C.filtrationWeightedInclusion p
    let g := C.filtrationWeightedProjection p
    have heq : ∀ b m, LinearMap.range (f.spectralMap r b m)=LinearMap.ker (g.spectralMap r b m) :=
      fun b m => (hh b m).1
    have hcohom := f.pageCohomology_range_eq_kernel g r a n heq
      (hi (a-(r:ℤ)) (n+1)).1 (hh (a+(r:ℤ)) (n-1)).2
    have hker : ∀ b m, LinearMap.ker (g.spectralMap r b m)=
        (C.pageInductiveFiltration r b m).step p :=
      fun b m => (heq b m).symm.trans (hi b m).2
    have hsurj := g.pageCohomologyMap_surjective_of_strict r a n (hh a n).2
      (by rw [hker a n,hker (a-(r:ℤ)) (n+1)]
          exact hstrict r (Nat.lt_succ_self r) a n p)
    exact ⟨f.spectralMap_succ_range_eq_kernel g r a n hcohom,
      g.spectralMap_succ_surjective r a n hsurj⟩

 theorem pageDirect_eq_inductive_of_strict (r : ℕ)
    (hstrict : ∀ s < r, C.PageDifferentialStrict s) (a n p : ℤ) :
    (C.pageDirectFiltration r a n).step p=(C.pageInductiveFiltration r a n).step p := by
  rw [← C.range_subcomplexPageMap]
  exact (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hstrict a n).2

end CodexAIGC.MixedHodge.BifilteredCochainComplex
