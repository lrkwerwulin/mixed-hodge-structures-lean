import CodexAIGCPetersSteenbrinkCh04Sec02Geometry
import CodexAIGCSNCComplementDense

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace

namespace CodexAIGC.ResidueCleanLocus
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem clean_iff_boundary (I : Finset (Fin D.count))
    (x : intersectionSpace D I) :
    x ∈ cleanIntersectionSet D I ↔
      x ∈ (SNCBoundaryOnIntersection.divisor D I).openComplement := by
  constructor
  · intro h hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact h ⟨(SNCBoundaryLabels.labels D I j).val, (SNCBoundaryLabels.labels D I j).property, hj⟩
  · intro h hx
    obtain ⟨j, hj, hmem⟩ := hx
    let i := (SNCBoundaryLabels.labels D I).symm ⟨j, hj⟩
    apply h
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change x.val ∈ D.component (SNCBoundaryLabels.labels D I i).val
    simp only [i, Equiv.apply_symm_apply]
    exact hmem

theorem dense_stratum (I : Finset (Fin D.count)) :
    Dense (cleanIntersectionSet D I) := by
  have h := SNCComplementDense.complement (SNCBoundaryOnIntersection.divisor D I)
  exact h.mono (fun x hx => (clean_iff_boundary D I x).2 hx)

private def cleanOpen (I : Finset (Fin D.count)) : Opens X.space :=
  ⟨(remainingDivisorSupport D I)ᶜ, by
    have h : remainingDivisorSupport D I = ⋃ j : {j : Fin D.count // j ∉ I}, D.component j.val := by
      ext x
      constructor
      · rintro ⟨j, hj, h⟩
        exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩
      · intro hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        exact ⟨j.val, j.property, hj⟩
    have hc : IsClosed (remainingDivisorSupport D I) := by
      rw [h]
      exact isClosed_iUnion_of_finite (fun j => D.component_closed j.val)
    exact hc.isOpen_compl⟩

variable (m : ℕ)
abbrev M := multipleIntersectionModel D m
abbrev point (y : (M D m).analytic.space) := (M D m).underlying y

def good : Set (M D m).analytic.space :=
  {y | (point D m y).2 ∈ cleanIntersectionSet D (point D m y).1.val}

private def sheet (I : IntersectionIndex D m) (x : intersectionSpace D I.val) :
    (M D m).analytic.space := (M D m).underlying.symm ⟨I, x⟩

private theorem sheet_continuous (I : IntersectionIndex D m) : Continuous (sheet D m I) :=
  (M D m).underlying.symm.continuous.comp continuous_sigmaMk

private theorem sheet_point (I : IntersectionIndex D m) (x : intersectionSpace D I.val) :
    point D m (sheet D m I x) = ⟨I, x⟩ := (M D m).underlying.apply_symm_apply _

theorem dense : Dense (good D m) := by
  apply dense_iff_inter_open.mpr
  intro U hU hnonempty
  obtain ⟨y, hy⟩ := hnonempty
  let I := (point D m y).1
  have hy' : sheet D m I (point D m y).2 = y := (M D m).underlying.symm_apply_apply y
  have hpre : IsOpen (sheet D m I ⁻¹' U) := hU.preimage (sheet_continuous D m I)
  have hnon : (sheet D m I ⁻¹' U).Nonempty := by
    refine ⟨(point D m y).2, ?_⟩
    change sheet D m I (point D m y).2 ∈ U
    rwa [hy']
  obtain ⟨x, hxU, hx⟩ := (dense_stratum D I.val).inter_open_nonempty _ hpre hnon
  refine ⟨sheet D m I x, hxU, ?_⟩
  change (point D m (sheet D m I x)).2 ∈ cleanIntersectionSet D (point D m (sheet D m I x)).1.val
  rw [sheet_point]
  exact hx

theorem refine_open (U : Opens X.space) (O : Opens (M D m).analytic.space)
    (y : (M D m).analytic.space) (hg : y ∈ good D m) (hy : y ∈ O)
    (hU : (M D m).map y ∈ U) :
    ∃ W : Opens X.space, (M D m).map y ∈ W ∧ W ≤ U ∧
      Opens.comap (M D m).map.hom W ≤ O := by
  let I := (point D m y).1
  let x := (point D m y).2
  let P : Set (intersectionSpace D I.val) := sheet D m I ⁻¹' (O : Set (M D m).analytic.space)
  have hP : IsOpen P := O.isOpen.preimage (sheet_continuous D m I)
  obtain ⟨S, hS, hPS⟩ := isOpen_induced_iff.mp hP
  let S' : Opens X.space := ⟨S, hS⟩
  let W := (U ⊓ cleanOpen D I.val) ⊓ S'
  have hx : x ∈ P := by
    change sheet D m I (point D m y).2 ∈ O
    rw [show sheet D m I (point D m y).2 = y from (M D m).underlying.symm_apply_apply y]
    exact hy
  have hxS : x.val ∈ S := by
    change x ∈ Subtype.val ⁻¹' S
    rwa [hPS]
  refine ⟨W, ⟨⟨hU, hg⟩, hxS⟩, inf_le_left.trans inf_le_left, ?_⟩
  intro z hz
  let J := (point D m z).1
  have hzclean : (point D m z).2.val ∈ cleanOpen D I.val := hz.1.2
  have hs : J.val ⊆ I.val := by
    intro j hj
    by_contra h
    exact hzclean ⟨j, h, (point D m z).2.property j hj⟩
  have hJI : J = I := Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [J.property, I.property]))
  have hSheet :
      (M D m).underlying z ∈ (fun x : intersectionSpace D I.val =>
        (⟨I, x⟩ : multipleIntersectionSpace D m)) '' P := by
    rcases hz' : (point D m z) with ⟨J', x'⟩
    have hJ' : J' = I := (congrArg Sigma.fst hz').symm.trans hJI
    subst J'
    refine ⟨x', ?_, hz'.symm⟩
    rw [← hPS]
    change x'.val ∈ S
    have hmem : (point D m z).2.val ∈ S := hz.2
    rwa [hz'] at hmem
  obtain ⟨z', hz'P, he⟩ := hSheet
  have he' : sheet D m I z' = z := by
    exact (congrArg (M D m).underlying.symm he).trans ((M D m).underlying.symm_apply_apply z)
  change sheet D m I z' ∈ O at hz'P
  rwa [he'] at hz'P

end CodexAIGC.ResidueCleanLocus

#print axioms CodexAIGC.ResidueCleanLocus.dense
#print axioms CodexAIGC.ResidueCleanLocus.refine_open
