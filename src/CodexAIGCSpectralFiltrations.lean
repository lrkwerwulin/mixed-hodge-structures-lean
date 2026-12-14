import CodexAIGCSpectralPageRecursion
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The direct, dual direct, and recursively induced Hodge filtrations on the
actual complexified spectral pages. Convergence is not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})

theorem pageAmbientProjection_injective (r : ℕ) (a n : ℤ) :
    Function.Injective (C.pageAmbientProjection r a n) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x
  change (C.spectralBoundaries r a n).mkQ v.val=0 at hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (Submodule.Quotient.mk_eq_zero (C.spectralBoundaries r a n)).mp hx

def pageDualHodge (r : ℕ) (a n : ℤ) :
    DecreasingFiltration ℂ (Carrier (C.SpectralPage r a n)) :=
  ((C.hodge n).map ((C.spectralBoundaries r a n).mkQ.baseChange ℂ)
    (LinearMap.baseChange_surjective ℂ (C.spectralBoundaries r a n).mkQ_surjective)).comap
    ((C.pageAmbientProjection r a n).baseChange ℂ)
    (Module.Flat.lTensor_preserves_injective_linearMap _ (C.pageAmbientProjection_injective r a n))

@[simp] theorem pageDualHodge_step (r : ℕ) (a n p : ℤ) :
    (C.pageDualHodge r a n).step p=C.pageDualHodgeStep r a n p := rfl

/-- Induced filtration on the actual homology of the r-th page. -/
def pageHomologyHodge (r : ℕ) (a n : ℤ)
    (F : DecreasingFiltration ℂ (Carrier (C.SpectralPage r a n))) :
    DecreasingFiltration ℂ (Carrier (C.PageCohomology r a n)) :=
  (F.comap ((C.pageCycles r a n).subtype.baseChange ℂ)
    (tensorSubspaceEmbedding_injective _)).map
    ((LinearMap.range (C.pageIncomingToCycles r a n)).mkQ.baseChange ℂ)
    (LinearMap.baseChange_surjective ℂ (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ_surjective)

/-- Find is recursively induced via the proved actual page recursion equivalence. -/
def pageInductiveHodge (C : FilteredRationalCochainComplex.{u}) : (r : ℕ) → (a n : ℤ) →
    DecreasingFiltration ℂ (Carrier (C.SpectralPage r a n))
  | 0,a,n => C.pageDirectHodge 0 a n
  | r+1,a,n =>
    (C.pageHomologyHodge r a n (pageInductiveHodge C r a n)).comap
      ((C.nextPageEquiv r a n).baseChange ℚ ℂ _ _).toLinearMap
      ((C.nextPageEquiv r a n).baseChange ℚ ℂ _ _).injective

@[simp] theorem pageInductiveHodge_zero (a n : ℤ) :
    C.pageInductiveHodge 0 a n=C.pageDirectHodge 0 a n := rfl

/-- The containment used in the E_0 direct-filtration comparison. -/
theorem spectralBoundaries_zero_le_cycles (a n : ℤ) :
    C.spectralBoundaries 0 a n ≤ C.spectralCycles 0 a n := by
  rw [C.spectralBoundaries_zero,C.spectralCycles_zero]
  exact (C.weight n).monotone (by omega)

/-- At E_1 boundaries lie in cycles; this assertion is not made for r>1. -/
theorem spectralBoundaries_one_le_cycles (a n : ℤ) :
    C.spectralBoundaries 1 a n ≤ C.spectralCycles 1 a n := by
  intro x hx
  obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,hv,rfl⟩ := hb
  have hvW : v ∈ (C.weight (n-1)).step a := by
    change v ∈ (C.weight (n-1)).step (a+1-1) at hv
    rw [add_sub_cancel_right] at hv
    exact hv
  have hzC : z ∈ C.spectralCycles 1 a n :=
    ⟨(C.weight n).monotone (by omega) hz,C.weight_preserves n (n+1) (a-1) ⟨z,hz,rfl⟩⟩
  have hdC : (C.complex.d (n-1) n).hom v ∈ C.spectralCycles 1 a n := by
    refine ⟨C.weight_preserves (n-1) n a ⟨v,hvW,rfl⟩,?_⟩
    change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v) ∈ (C.weight (n+1)).step (a-1)
    have hz := congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom v)
      (C.complex.d_comp_d (n-1) n (n+1))
    change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v)=0 at hz
    rw [hz]
    exact Submodule.zero_mem _
  rw [← hzb]
  exact Submodule.add_mem _ hzC hdC


theorem complexDenominator_inclusion_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Z B : Submodule ℚ V) (hBZ : B ≤ Z) :
    (complexGradedProjection Z B).comp ((B.inclusion hBZ).baseChange ℂ)=0 := by
  have h : (gradedClass Z B).comp (B.inclusion hBZ)=0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.property
  rw [complexGradedProjection_eq_baseChange,← LinearMap.baseChange_comp,h,LinearMap.baseChange_zero]

theorem pageDirectHodge_eq_dual_of_boundaries_le (r : ℕ) (a n p : ℤ)
    (hBZ : C.spectralBoundaries r a n ≤ C.spectralCycles r a n) :
    (C.pageDirectHodge r a n).step p=C.pageDualHodgeStep r a n p := by
  apply le_antisymm (C.pageDirectHodge_le_dual r a n p)
  intro x hx
  let Z := C.spectralCycles r a n
  let B := C.spectralBoundaries r a n
  obtain ⟨v,hv⟩ := complexGradedProjection_surjective Z B x
  obtain ⟨z,hz,hzx⟩ := hx
  have hnat := congrArg (fun l => l v) (C.pageAmbientProjection_naturality r a n)
  have he : (B.mkQ.baseChange ℂ) z=(B.mkQ.baseChange ℂ) ((Z.subtype.baseChange ℂ) v) := by
    change (B.mkQ.baseChange ℂ) z=((C.pageAmbientProjection r a n).baseChange ℂ) x at hzx
    rw [← hv] at hzx
    exact hzx.trans hnat
  have hk : z-(Z.subtype.baseChange ℂ) v ∈ LinearMap.ker (B.mkQ.baseChange ℂ) := by
    change (B.mkQ.baseChange ℂ) (z-(Z.subtype.baseChange ℂ) v)=0
    rw [map_sub,he,sub_self]
  have hr : LinearMap.ker (B.mkQ.baseChange ℂ)=LinearMap.range (B.subtype.baseChange ℂ) :=
    LinearMap.exact_iff.mp (Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_mkQ B))
  rw [hr] at hk
  obtain ⟨b,hb⟩ := hk
  have hinc : (Z.subtype.baseChange ℂ).comp ((B.inclusion hBZ).baseChange ℂ)=
      B.subtype.baseChange ℂ := by
    rw [← LinearMap.baseChange_comp]
    rfl
  refine ⟨v+(B.inclusion hBZ).baseChange ℂ b,?_,?_⟩
  · change (Z.subtype.baseChange ℂ) (v+(B.inclusion hBZ).baseChange ℂ b) ∈ (C.hodge n).step p
    rw [map_add,← LinearMap.comp_apply,hinc,hb]
    have hh : (Z.subtype.baseChange ℂ) v+(z-(Z.subtype.baseChange ℂ) v)=z := by abel
    rwa [hh]
  · rw [map_add]
    have hz0 := congrArg (fun l => l b) (complexDenominator_inclusion_zero Z B hBZ)
    change complexGradedProjection Z B ((B.inclusion hBZ).baseChange ℂ b)=0 at hz0
    rw [hz0,add_zero]
    exact hv

@[simp] theorem pageDirectHodge_zero_eq_dual (a n p : ℤ) :
    (C.pageDirectHodge 0 a n).step p=C.pageDualHodgeStep 0 a n p :=
  C.pageDirectHodge_eq_dual_of_boundaries_le 0 a n p (C.spectralBoundaries_zero_le_cycles a n)

@[simp] theorem pageDirectHodge_one_eq_dual (a n p : ℤ) :
    (C.pageDirectHodge 1 a n).step p=C.pageDualHodgeStep 1 a n p :=
  C.pageDirectHodge_eq_dual_of_boundaries_le 1 a n p (C.spectralBoundaries_one_le_cycles a n)


theorem spectralBoundaries_le_succ (r : ℕ) (a n : ℤ) :
    C.spectralBoundaries r a n ≤ C.spectralBoundaries (r+1) a n :=
  sup_le_sup le_rfl (Submodule.map_mono ((C.weight (n-1)).monotone (by omega)))

def ambientQuotientTransition (r : ℕ) (a n : ℤ) :
    (C.complex.X n ⧸ C.spectralBoundaries r a n) →ₗ[ℚ]
      (C.complex.X n ⧸ C.spectralBoundaries (r+1) a n) :=
  (C.spectralBoundaries r a n).mapQ (C.spectralBoundaries (r+1) a n) LinearMap.id
    (fun _ hx => C.spectralBoundaries_le_succ r a n hx)

/-- The ambient quotient map on actual cycles of the page kills incoming boundaries. -/
def pageCohomologyAmbientMap (r : ℕ) (a n : ℤ) :
    C.PageCohomology r a n →ₗ[ℚ] C.complex.X n ⧸ C.spectralBoundaries (r+1) a n :=
  (LinearMap.range (C.pageIncomingToCycles r a n)).liftQ
    (((C.ambientQuotientTransition r a n).comp (C.pageAmbientProjection r a n)).comp
      (C.pageCycles r a n).subtype) (by
        rintro x ⟨w,rfl⟩
        obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r (a+(r:ℤ)) (n-1))
          (C.spectralBoundaries r (a+(r:ℤ)) (n-1))).mkQ_surjective w
        change (C.spectralBoundaries (r+1) a n).mkQ ((C.complex.d (n-1) n).hom v.val)=0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        apply Submodule.mem_sup_right
        refine ⟨v.val,?_,rfl⟩
        change v.val ∈ (C.weight (n-1)).step (a+((r+1:ℕ):ℤ)-1)
        rw [show a+((r+1:ℕ):ℤ)-1=a+(r:ℤ) by omega]
        exact v.property.1)

theorem pageCohomologyAmbientMap_quotient (r : ℕ) (a n : ℤ) :
    (C.pageCohomologyAmbientMap r a n).comp (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ =
      ((C.ambientQuotientTransition r a n).comp (C.pageAmbientProjection r a n)).comp
        (C.pageCycles r a n).subtype := Submodule.liftQ_mkQ _ _ _

theorem pageCohomologyAmbientMap_nextPage (r : ℕ) (a n : ℤ) :
    (C.pageCohomologyAmbientMap r a n).comp (C.nextPageEquiv r a n).toLinearMap =
      C.pageAmbientProjection (r+1) a n := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles (r+1) a n)
    (C.spectralBoundaries (r+1) a n)).mkQ_surjective x
  rfl

theorem nextPageEquiv_projection (r : ℕ) (a n : ℤ) :
    (C.nextPageEquiv r a n).toLinearMap.comp
      (gradedClass (C.spectralCycles (r+1) a n) (C.spectralBoundaries (r+1) a n)) =
      (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ.comp (C.nextCyclesToPageCycles r a n) := by
  ext x
  rfl

theorem nextCyclesToPageCycles_subtype (r : ℕ) (a n : ℤ) :
    (C.pageCycles r a n).subtype.comp (C.nextCyclesToPageCycles r a n) =
      (gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)).comp
        ((C.spectralCycles (r+1) a n).inclusion (C.spectralCycles_succ_le r a n)) := by
  ext x
  rfl


theorem pageDirectHodge_le_induced_next (r : ℕ) (a n p : ℤ)
    (F : DecreasingFiltration ℂ (Carrier (C.SpectralPage r a n)))
    (hF : (C.pageDirectHodge r a n).step p ≤ F.step p) :
    (C.pageDirectHodge (r+1) a n).step p ≤
      ((C.pageHomologyHodge r a n F).step p).comap
        ((C.nextPageEquiv r a n).baseChange ℚ ℂ _ _).toLinearMap := by
  rintro x ⟨v,hv,rfl⟩
  change ((C.nextPageEquiv r a n).toLinearMap.baseChange ℂ)
    (complexGradedProjection (C.spectralCycles (r+1) a n) (C.spectralBoundaries (r+1) a n) v) ∈
    ((F.step p).comap ((C.pageCycles r a n).subtype.baseChange ℂ)).map
      ((LinearMap.range (C.pageIncomingToCycles r a n)).mkQ.baseChange ℂ)
  refine ⟨(C.nextCyclesToPageCycles r a n).baseChange ℂ v,?_,?_⟩
  · change ((C.pageCycles r a n).subtype.baseChange ℂ)
      ((C.nextCyclesToPageCycles r a n).baseChange ℂ v) ∈ F.step p
    have hs := congrArg (fun l => l.baseChange ℂ) (C.nextCyclesToPageCycles_subtype r a n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hs
    rw [← LinearMap.comp_apply,hs,LinearMap.comp_apply]
    apply hF
    refine ⟨((C.spectralCycles (r+1) a n).inclusion (C.spectralCycles_succ_le r a n)).baseChange ℂ v,?_,?_⟩
    · change ((C.spectralCycles r a n).subtype.baseChange ℂ)
        (((C.spectralCycles (r+1) a n).inclusion (C.spectralCycles_succ_le r a n)).baseChange ℂ v) ∈
          (C.hodge n).step p
      have hnat : (C.spectralCycles r a n).subtype.comp
          ((C.spectralCycles (r+1) a n).inclusion (C.spectralCycles_succ_le r a n)) =
        (C.spectralCycles (r+1) a n).subtype := rfl
      have hn := congrArg (fun l => l.baseChange ℂ) hnat
      rw [LinearMap.baseChange_comp] at hn
      rw [← LinearMap.comp_apply,hn]
      exact hv
    · rw [complexGradedProjection_eq_baseChange]
  · have hq := congrArg (fun l => l.baseChange ℂ) (C.nextPageEquiv_projection r a n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hq
    rw [complexGradedProjection_eq_baseChange]
    exact (congrArg (fun l => l v) hq).symm

theorem pageInduced_next_le_dual (r : ℕ) (a n p : ℤ)
    (F : DecreasingFiltration ℂ (Carrier (C.SpectralPage r a n)))
    (hF : F.step p ≤ C.pageDualHodgeStep r a n p) :
    ((C.pageHomologyHodge r a n F).step p).comap
      ((C.nextPageEquiv r a n).baseChange ℚ ℂ _ _).toLinearMap ≤
        C.pageDualHodgeStep (r+1) a n p := by
  intro x hx
  change ((C.nextPageEquiv r a n).toLinearMap.baseChange ℂ) x ∈
    ((F.step p).comap ((C.pageCycles r a n).subtype.baseChange ℂ)).map
      ((LinearMap.range (C.pageIncomingToCycles r a n)).mkQ.baseChange ℂ) at hx
  obtain ⟨k,hk,hkx⟩ := hx
  have hd := hF hk
  obtain ⟨z,hz,hzk⟩ := hd
  refine ⟨z,hz,?_⟩
  have hquot : (C.ambientQuotientTransition r a n).comp (C.spectralBoundaries r a n).mkQ =
      (C.spectralBoundaries (r+1) a n).mkQ := by ext v; rfl
  have hq := congrArg (fun l => l.baseChange ℂ) hquot
  rw [LinearMap.baseChange_comp] at hq
  have hker := congrArg (fun l => l.baseChange ℂ) (C.pageCohomologyAmbientMap_quotient r a n)
  simp only [LinearMap.baseChange_comp] at hker
  have hnext := congrArg (fun l => l.baseChange ℂ) (C.pageCohomologyAmbientMap_nextPage r a n)
  rw [LinearMap.baseChange_comp] at hnext
  change (C.spectralBoundaries r a n).mkQ.baseChange ℂ z =
    (C.pageAmbientProjection r a n).baseChange ℂ ((C.pageCycles r a n).subtype.baseChange ℂ k) at hzk
  change (C.spectralBoundaries (r+1) a n).mkQ.baseChange ℂ z =
    (C.pageAmbientProjection (r+1) a n).baseChange ℂ x
  calc
    _ = (C.ambientQuotientTransition r a n).baseChange ℂ
        ((C.spectralBoundaries r a n).mkQ.baseChange ℂ z) :=
      (congrArg (fun l => l z) hq).symm
    _ = (C.ambientQuotientTransition r a n).baseChange ℂ
        ((C.pageAmbientProjection r a n).baseChange ℂ
          ((C.pageCycles r a n).subtype.baseChange ℂ k)) := congrArg _ hzk
    _ = (C.pageCohomologyAmbientMap r a n).baseChange ℂ
        ((LinearMap.range (C.pageIncomingToCycles r a n)).mkQ.baseChange ℂ k) :=
      (congrArg (fun l => l k) hker).symm
    _ = (C.pageCohomologyAmbientMap r a n).baseChange ℂ
        ((C.nextPageEquiv r a n).toLinearMap.baseChange ℂ x) := congrArg _ hkx
    _ = (C.pageAmbientProjection (r+1) a n).baseChange ℂ x :=
      congrArg (fun l => l x) hnext

/-- Lemma 3.11(2), lower inclusion, on every finite page. -/
theorem pageDirectHodge_le_inductive (r : ℕ) (a n p : ℤ) :
    (C.pageDirectHodge r a n).step p ≤ (C.pageInductiveHodge r a n).step p := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact C.pageDirectHodge_le_induced_next r a n p (C.pageInductiveHodge r a n) ih

/-- Lemma 3.11(2), upper inclusion, on every finite page. -/
theorem pageInductiveHodge_le_dual (r : ℕ) (a n p : ℤ) :
    (C.pageInductiveHodge r a n).step p ≤ C.pageDualHodgeStep r a n p := by
  induction r with
  | zero => exact C.pageDirectHodge_le_dual 0 a n p
  | succ r ih => exact C.pageInduced_next_le_dual r a n p (C.pageInductiveHodge r a n) ih

/-- Lemma 3.11(1), agreement of all three filtrations on E_0. -/
theorem pageThreeFiltrations_zero (a n p : ℤ) :
    (C.pageDirectHodge 0 a n).step p=(C.pageInductiveHodge 0 a n).step p ∧
      (C.pageInductiveHodge 0 a n).step p=C.pageDualHodgeStep 0 a n p :=
  ⟨rfl,C.pageDirectHodge_zero_eq_dual a n p⟩

/-- Lemma 3.11(1), agreement of all three filtrations on E_1. -/
theorem pageThreeFiltrations_one (a n p : ℤ) :
    (C.pageDirectHodge 1 a n).step p=(C.pageInductiveHodge 1 a n).step p ∧
      (C.pageInductiveHodge 1 a n).step p=C.pageDualHodgeStep 1 a n p := by
  have h : (C.pageInductiveHodge 1 a n).step p=(C.pageDirectHodge 1 a n).step p :=
    le_antisymm ((C.pageInductiveHodge_le_dual 1 a n p).trans_eq (C.pageDirectHodge_one_eq_dual a n p).symm)
      (C.pageDirectHodge_le_inductive 1 a n p)
  exact ⟨h.symm,h.trans (C.pageDirectHodge_one_eq_dual a n p)⟩

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
