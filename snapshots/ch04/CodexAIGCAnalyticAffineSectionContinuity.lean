import CodexAIGCAnalyticAffineEvaluation

/-! A regular function on a scheme open is locally a quotient of affine
coordinate functions, so its evaluation on the complex points is continuous. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace AnalyticAffineEvaluation

private abbrev origin : complexBase := IsLocalRing.closedPoint ℂ

private theorem mem_basicOpen_iff {R : CommRingCat} (φ : R ⟶ CommRingCat.of ℂ)
    (a : Γ(Spec R, ⊤)) :
    Spec.map φ origin ∈ (Spec R).basicOpen a ↔ φ ((Scheme.ΓSpecIso R).hom a) ≠ 0 := by
  rw [basicOpen_eq_of_affine']
  change PrimeSpectrum.comap φ.hom origin ∈ PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso R).hom a) ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change φ ((Scheme.ΓSpecIso R).hom a) ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  simp [IsLocalRing.maximalIdeal_eq_bot]

/-- Coordinatewise continuity implies continuity of every regular evaluation
for complex points mapping to the chosen open in the affine scheme. -/
theorem continuous_affine_eval {T : Type} [TopologicalSpace T] {R : CommRingCat}
    (φ : T → (R ⟶ CommRingCat.of ℂ)) (hφ : ∀ r : R, Continuous (fun t => φ t r))
    (U : (Spec R).Opens) (hU : ∀ t, Spec.map (φ t) origin ∈ U) (s : Γ(Spec R, U)) :
    Continuous (fun t => evalOpen (Spec.map (φ t)) U (hU t) s) := by
  apply continuous_iff_continuousAt.2
  intro x
  let U₀ : Set (PrimeSpectrum R) := fun z => (show Spec R from z) ∈ U
  have hU₀ : IsOpen U₀ := U.isOpen
  have hx0 : (Spec.map (φ x) origin : PrimeSpectrum R) ∈ U₀ := hU x
  obtain ⟨_, ⟨r, rfl⟩, hx, hr⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx0 hU₀
  let a : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv r
  let V := (Spec R).basicOpen a
  have hV : V = PrimeSpectrum.basicOpen r := by simp [V, a, basicOpen_eq_of_affine']
  have hVU : V ≤ U := by
    intro z hz
    rw [hV] at hz
    change (show PrimeSpectrum R from z) ∈ U₀
    exact hr (show (show PrimeSpectrum R from z) ∈ (PrimeSpectrum.basicOpen r : Set _) from hz)
  have hxV : Spec.map (φ x) origin ∈ V := by
    rw [hV]
    exact hx
  let sV : Γ(Spec R, V) := (Spec R).presheaf.map (homOfLE hVU).op s
  letI : IsLocalization.Away a Γ(Spec R, V) := isLocalization_away_of_isAffine a
  obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (Submonoid.powers a) sV
  let F := fun (b : Γ(Spec R, ⊤)) (t : T) => φ t ((Scheme.ΓSpecIso R).hom b)
  let W := {t : T | F a t ≠ 0}
  have hw : IsOpen W := isClosed_singleton.isOpen_compl.preimage (hφ _)
  have hxW : x ∈ W := (mem_basicOpen_iff _ _).1 hxV
  have hden (t : T) (ht : t ∈ W) : F den.val t ≠ 0 := by
    obtain ⟨n, hn⟩ := den.property
    have hf : F den.val t = (F a t)^n := by
      change φ t ((Scheme.ΓSpecIso R).hom den.val) = _
      rw [← hn, map_pow, map_pow]
    rw [hf]
    exact pow_ne_zero _ ht
  have hc := (hφ ((Scheme.ΓSpecIso R).hom num)).continuousAt.div
    (hφ ((Scheme.ΓSpecIso R).hom den.val)).continuousAt (hden x hxW)
  apply hc.congr
  filter_upwards [hw.mem_nhds hxW] with t ht
  let p := Spec.map (φ t)
  have htV : p origin ∈ V := (mem_basicOpen_iff _ _).2 ht
  have hrest (b : Γ(Spec R, ⊤)) : evalOpen p V htV (algebraMap _ _ b) = F b t := by
    have e := ConcreteCategory.congr_hom (evalOpen_restrict p (V := V) le_top htV) b
    change evalOpen p V htV (algebraMap _ _ b) = evalOpen p ⊤ (by simp) b at e
    rw [evalOpen_top] at e
    exact e
  have hval : evalOpen p V htV sV = evalOpen p U (hU t) s :=
    ConcreteCategory.congr_hom (evalOpen_restrict p hVU htV) s
  have he := congrArg (fun z : Γ(Spec R, V) => evalOpen p V htV z) hfrac
  rw [map_mul, hrest, hrest, hval] at he
  exact ((eq_div_iff (hden t ht)).2 he).symm

end AnalyticAffineEvaluation
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
