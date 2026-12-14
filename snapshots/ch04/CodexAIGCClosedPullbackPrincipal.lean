import CodexAIGCAffineClosedPullback

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable {X Y : SmoothVariety} {f : VarietyMorphism X Y}
variable {d : AffineAnalyticChart Y.toBase Y.analytic Y.points}
variable (C : AffineClosedPullback f d)

def targetLocalizedQuotientMap (s : chartRing d) :
    Localization.Away s →ₐ[ℂ] Localization.Away (targetQuotientMap C s) :=
  IsLocalization.Away.mapₐ (R := ℂ) (A := chartRing d) (B := closedPullbackRing C)
    _ _ (targetQuotientMap C) s

/-- The quotient map of a closed immersion stays surjective on the
coordinate rings of corresponding distinguished affine opens. -/
theorem targetLocalizedQuotientMap_surjective (s : chartRing d) :
    Function.Surjective (targetLocalizedQuotientMap C s) :=
  IsLocalization.Away.mapₐ_surjective_of_surjective s (targetQuotientMap_surjective C)

private abbrev principalIntoSource (r : closedPullbackRing C) :
    Spec (CommRingCat.of (Localization.Away r)) ⟶ X.scheme :=
  Spec.map (CommRingCat.ofHom (algebraMap (closedPullbackRing C) (Localization.Away r))) ≫
    C.embedding

variable [IsClosedImmersion f.algebraic]
variable (c : AffineAnalyticChart X.toBase X.analytic X.points)

private theorem zariskiPoint_on_closedPullback
    (z : closedPullbackDomain (f := f) (d := d)) :
    zariskiPoint X z.val = C.embedding
      (affineZariskiPoint (closedPullbackRing C) (closedPullbackEvaluation C z)) := by
  unfold zariskiPoint
  rw [← closedPullbackEvaluation_point C z]
  rfl

/-- At a point of an original source chart above a target chart, a
distinguished open of the affine pullback factors through the source chart. -/
theorem exists_closedPullback_principal_factor (x : c.domain)
    (hx : f.analyticMap x.val ∈ d.domain) :
    ∃ r : closedPullbackRing C, closedPullbackEvaluation C ⟨x.val, hx⟩ r ≠ 0 ∧
      ∃ φ : CommRingCat.of (chartRing c) ⟶ CommRingCat.of (Localization.Away r),
        Spec.map φ ≫ c.embedding = principalIntoSource C r := by
  let A := closedPullbackRing C
  let z : closedPullbackDomain (f := f) (d := d) := ⟨x.val, hx⟩
  let p := affineZariskiPoint A (closedPullbackEvaluation C z)
  letI : IsOpenImmersion c.embedding := c.openImmersion
  let W : Opens (PrimeSpectrum A) := ⟨(fun w => C.embedding w) ⁻¹' Set.range c.embedding,
    (IsOpenImmersion.isOpen_range c.embedding).preimage C.embedding.continuous⟩
  have hp : p ∈ W := by
    change C.embedding p ∈ Set.range c.embedding
    have hZ : zariskiPoint X x.val = C.embedding p := zariskiPoint_on_closedPullback C z
    rw [← hZ]
    exact (mem_chart_iff_zariskiPoint_mem_range c x.val).1 x.property
  obtain ⟨_, ⟨r, rfl⟩, hr, hRW⟩ :=
    Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A)) hp
  have hr0 : closedPullbackEvaluation C z r ≠ 0 := by
    change closedPullbackEvaluation C z r ∉ IsLocalRing.maximalIdeal ℂ at hr
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hr
    exact hr
  let j : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
  have hjrange : Set.range j = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  have hjg : Set.range (j ≫ C.embedding) ⊆ Set.range c.embedding := by
    rintro _ ⟨w, rfl⟩
    change C.embedding (j w) ∈ Set.range c.embedding
    have hw : j w ∈ Set.range j := ⟨w, rfl⟩
    have hWr : Set.range j ⊆ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) :=
      hjrange.subset
    exact hRW (hWr hw)
  let k := IsOpenImmersion.lift c.embedding (j ≫ C.embedding) hjg
  have hk : k ≫ c.embedding = j ≫ C.embedding := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective k
  refine ⟨r, hr0, φ, ?_⟩
  rw [hφ]
  exact hk

variable {C c}

private theorem closedPullback_localizedEvaluation_agrees
    {r : closedPullbackRing C}
    (φ : CommRingCat.of (chartRing c) ⟶ CommRingCat.of (Localization.Away r))
    (hφ : Spec.map φ ≫ c.embedding = principalIntoSource C r)
    (x : c.domain) (hx : f.analyticMap x.val ∈ d.domain)
    (hr : closedPullbackEvaluation C ⟨x.val, hx⟩ r ≠ 0) (a : chartRing c) :
    c.evaluation x a =
      localizedEvaluation (closedPullbackRing C) (closedPullbackEvaluation C) r
        ⟨⟨x.val, hx⟩, hr⟩ (φ.hom a) := by
  let A := closedPullbackRing C
  let z : closedPullbackDomain (f := f) (d := d) := ⟨x.val, hx⟩
  let e := localizedEvaluation A (closedPullbackEvaluation C) r ⟨z, hr⟩
  let p : complexBase ⟶ Spec (CommRingCat.of (Localization.Away r)) :=
    Spec.map (CommRingCat.ofHom e)
  let j : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))
  have hp : p ≫ j = (affinePoint A (closedPullbackEvaluation C z)).val := by
    change Spec.map (CommRingCat.ofHom e) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))) =
      Spec.map (CommRingCat.ofHom (closedPullbackEvaluation C z).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, localizedEvaluation_comp]
  letI : IsOpenImmersion c.embedding := c.openImmersion
  have h : Spec.map (CommRingCat.ofHom (c.evaluation x).toRingHom) = p ≫ Spec.map φ := by
    apply (cancel_mono c.embedding).mp
    rw [Category.assoc, hφ]
    change Spec.map (CommRingCat.ofHom (c.evaluation x).toRingHom) ≫ c.embedding =
      p ≫ j ≫ C.embedding
    rw [← Category.assoc, hp, closedPullbackEvaluation_point C z]
    exact (c.point_compatibility x).symm
  change Spec.map (CommRingCat.ofHom (c.evaluation x).toRingHom) =
    Spec.map (CommRingCat.ofHom e) ≫ Spec.map φ at h
  rw [← Spec.map_comp] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

abbrev targetValue (z : closedPullbackDomain (f := f) (d := d)) (a : chartRing d) : ℂ :=
  d.evaluation (closedPullbackTargetPoint z) a

def IsCoordinateFraction (c : AffineAnalyticChart X.toBase X.analytic X.points)
    (s : chartRing d) (a : chartRing c) (n : ℕ) (b : chartRing d) : Prop :=
  ∀ (y : c.domain) (hy : f.analyticMap y.val ∈ d.domain),
    targetValue (f := f) (d := d) ⟨y.val, hy⟩ s ≠ 0 →
      c.evaluation y a * (targetValue (f := f) (d := d) ⟨y.val, hy⟩ s)^n = targetValue (f := f) (d := d) ⟨y.val, hy⟩ b

omit [IsClosedImmersion f.algebraic] in
private theorem quotientValue_eq_targetValue
    (z : closedPullbackDomain (f := f) (d := d))
    {a : chartRing d} {u : closedPullbackRing C} (h : targetQuotientMap C a = u) :
    closedPullbackEvaluation C z u = targetValue z a :=
  (congrArg (closedPullbackEvaluation C z) h).symm.trans
    (closedPullbackEvaluation_apply_quotient C z a)

private theorem coordinateFraction_of_principal_factor
    {r : closedPullbackRing C}
    (φ : CommRingCat.of (chartRing c) ⟶ CommRingCat.of (Localization.Away r))
    (hφ : Spec.map φ ≫ c.embedding = principalIntoSource C r)
    (s : chartRing d) (hs : targetQuotientMap C s = r) (a : chartRing c) :
    ∃ (n : ℕ) (b : chartRing d), IsCoordinateFraction (f := f) (d := d) c s a n b := by
  let A := closedPullbackRing C
  let E := Localization.Away r
  let u : E := φ.hom a
  let e : closedPullbackDomain (f := f) (d := d) → A →ₐ[ℂ] ℂ := closedPullbackEvaluation C
  obtain ⟨n, b₀, hb₀⟩ := IsLocalization.Away.surj (R := A) (S := E) r u
  obtain ⟨b, hb⟩ := targetQuotientMap_surjective C b₀
  refine ⟨n, b, ?_⟩
  intro y hy hyS
  let w : closedPullbackDomain (f := f) (d := d) := ⟨y.val, hy⟩
  have hden : e w r = targetValue w s := quotientValue_eq_targetValue (C := C) w hs
  have hnum : e w b₀ = targetValue w b := quotientValue_eq_targetValue (C := C) w hb
  have hyR : e w r ≠ 0 := hden.symm ▸ hyS
  let z : {t : closedPullbackDomain (f := f) (d := d) // e t r ≠ 0} := ⟨w, hyR⟩
  let ε : E →+* ℂ := localizedEvaluation A e r z
  have hComp := localizedEvaluation_comp A e r z
  have hR := RingHom.congr_fun hComp r
  have hN := RingHom.congr_fun hComp b₀
  simp only [RingHom.comp_apply] at hR hN
  have hEq := congrArg (fun k : E => ε k) hb₀
  change ε (u * (algebraMap A E r)^n) = ε (algebraMap A E b₀) at hEq
  rw [map_mul, map_pow] at hEq
  have hEval : ε u * (e w r)^n = e w b₀ :=
    (congrArg (fun v : ℂ => ε u * v^n) hR).symm.trans (hEq.trans hN)
  have hval : c.evaluation y a = ε u :=
    closedPullback_localizedEvaluation_agrees (C := C) (c := c) φ hφ y hy hyR a
  change c.evaluation y a * (targetValue w s)^n = targetValue w b
  calc
    c.evaluation y a * (targetValue w s)^n = ε u * (e w r)^n :=
      congrArg₂ (fun x y : ℂ => x * y^n) hval hden.symm
    _ = e w b₀ := hEval
    _ = _ := hnum

/-- All regular functions in the original source affine chart are locally
fractions of pullbacks of target regular functions, with one common choice
of the distinguished open. -/
theorem closedImmersion_local_coordinate_fractions
    (c : AffineAnalyticChart X.toBase X.analytic X.points)
    (x : c.domain) (hx : f.analyticMap x.val ∈ d.domain) :
    ∃ s : chartRing d, targetValue (f := f) (d := d) ⟨x.val, hx⟩ s ≠ 0 ∧
      ∀ a : chartRing c, ∃ (n : ℕ) (b : chartRing d), IsCoordinateFraction (f := f) (d := d) c s a n b := by
  obtain ⟨C⟩ := nonempty_affineClosedPullback f d
  obtain ⟨r, hr, φ, hφ⟩ := exists_closedPullback_principal_factor C c x hx
  obtain ⟨s, hs⟩ := targetQuotientMap_surjective C r
  have hden := quotientValue_eq_targetValue (C := C) ⟨x.val, hx⟩ hs
  exact ⟨s, hden ▸ hr, coordinateFraction_of_principal_factor (C := C) (c := c) φ hφ s hs⟩

#print axioms targetLocalizedQuotientMap_surjective
#print axioms exists_closedPullback_principal_factor
#print axioms closedImmersion_local_coordinate_fractions

end CodexAIGC.AffineAnalyticPoints
