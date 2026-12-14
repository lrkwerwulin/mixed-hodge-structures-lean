import CodexAIGCGenericSpectralFiltrations
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def pageAmbientProjection (r : ℕ) (a n : ℤ) :
    C.page r a n →ₗ[K] C.complex.X n ⧸ C.toWeightedCochainComplex.spectralBoundaries r a n :=
  (relativeSubspace (C.toWeightedCochainComplex.spectralCycles r a n)
    (C.toWeightedCochainComplex.spectralBoundaries r a n)).liftQ
    ((C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ.comp
      (C.toWeightedCochainComplex.spectralCycles r a n).subtype)
    (by intro x hx; exact (Submodule.Quotient.mk_eq_zero _).mpr hx)

 theorem pageAmbientProjection_injective (r : ℕ) (a n : ℤ) :
    Function.Injective (C.pageAmbientProjection r a n) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨v,rfl⟩ := (relativeSubspace
    (C.toWeightedCochainComplex.spectralCycles r a n)
    (C.toWeightedCochainComplex.spectralBoundaries r a n)).mkQ_surjective x
  change (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ v.val=0 at hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (Submodule.Quotient.mk_eq_zero (C.toWeightedCochainComplex.spectralBoundaries r a n)).mp hx

def pageDualFiltration (r : ℕ) (a n : ℤ) : DecreasingFiltration K (C.page r a n) :=
  ((C.filtration n).map (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ
    (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ_surjective).comap
      (C.pageAmbientProjection r a n) (C.pageAmbientProjection_injective r a n)

 theorem quotient_spectralBoundaries (p : ℤ) (r : ℕ) (a n : ℤ) :
    (C.filtrationWeightedQuotient p).spectralBoundaries r a n=
      (C.toWeightedCochainComplex.spectralBoundaries r a n).map ((C.filtration n).step p).mkQ := by
  change ((C.weight n).step (a-1)).map ((C.filtration n).step p).mkQ ⊔
    (((C.weight (n-1)).step (a+(r:ℤ)-1)).map ((C.filtration (n-1)).step p).mkQ).map
      (C.quotientDifferential p (n-1) n)=
    ((C.weight n).step (a-1) ⊔ ((C.weight (n-1)).step (a+(r:ℤ)-1)).map
      (C.complex.d (n-1) n).hom).map ((C.filtration n).step p).mkQ
  rw [Submodule.map_sup,← Submodule.map_comp,← Submodule.map_comp]
  rfl

 theorem kernel_quotientPageMap (p : ℤ) (r : ℕ) (a n : ℤ) :
    LinearMap.ker (C.quotientPageMap p r a n)=(C.pageDualFiltration r a n).step p := by
  ext x
  obtain ⟨v,rfl⟩ := (relativeSubspace
    (C.toWeightedCochainComplex.spectralCycles r a n)
    (C.toWeightedCochainComplex.spectralBoundaries r a n)).mkQ_surjective x
  constructor
  · intro hx
    change gradedClass _ _ ⟨((C.filtration n).step p).mkQ v.val,_⟩=0 at hx
    have h := (Submodule.Quotient.mk_eq_zero _).mp hx
    change ((C.filtration n).step p).mkQ v.val ∈
      (C.filtrationWeightedQuotient p).spectralBoundaries r a n at h
    rw [C.quotient_spectralBoundaries] at h
    obtain ⟨z,hz,hzv⟩ := h
    have hf : v.val-z ∈ (C.filtration n).step p := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change ((C.filtration n).step p).mkQ (v.val-z)=0
      rw [map_sub,hzv,sub_self]
    refine ⟨v.val-z,hf,?_⟩
    change (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ (v.val-z)=
      (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ v.val
    have hz0 : (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ z=0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hz
    rw [map_sub,hz0,sub_zero]
  · rintro ⟨z,hz,hzv⟩
    change (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ z=
      (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ v.val at hzv
    have hb : v.val-z ∈ C.toWeightedCochainComplex.spectralBoundaries r a n := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (C.toWeightedCochainComplex.spectralBoundaries r a n).mkQ (v.val-z)=0
      rw [map_sub,hzv,sub_self]
    change gradedClass _ _ ⟨((C.filtration n).step p).mkQ v.val,_⟩=0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change ((C.filtration n).step p).mkQ v.val ∈
      (C.filtrationWeightedQuotient p).spectralBoundaries r a n
    rw [C.quotient_spectralBoundaries]
    refine ⟨v.val-z,hb,?_⟩
    have hz0 : ((C.filtration n).step p).mkQ z=0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hz
    rw [map_sub,hz0,sub_zero]

/-- The three filtrations coincide under the actual differential strictness hypothesis. -/
 theorem pageThreeFiltrations_eq_of_strict (r : ℕ)
    (hstrict : ∀ s < r, C.PageDifferentialStrict s) (a n p : ℤ) :
    (C.pageDirectFiltration r a n).step p=(C.pageInductiveFiltration r a n).step p ∧
      (C.pageInductiveFiltration r a n).step p=(C.pageDualFiltration r a n).step p := by
  refine ⟨C.pageDirect_eq_inductive_of_strict r hstrict a n p,?_⟩
  rw [← (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hstrict a n).2,
    (C.subcomplexPage_shortExact p r hstrict a n).2.1,C.kernel_quotientPageMap]

end CodexAIGC.MixedHodge.BifilteredCochainComplex
