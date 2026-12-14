import CodexAIGCAnalyticAffineSectionContinuity

/-! Analytic evaluation of sections on Zariski opens of any modeled variety. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Topology

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace AnalyticAffineEvaluation

open AnalyticClosedRange

private abbrev origin : complexBase := IsLocalRing.closedPoint ℂ

/-- The analytic points over a Zariski open. -/
def analyticOpen (X : SmoothVariety) (U : X.scheme.Opens) : Opens X.analytic.space :=
  ⟨schemePoint X ⁻¹' (U : Set X.scheme), U.isOpen.preimage (continuous_schemePoint X)⟩

private def chartRingMap {X : SmoothVariety} (C : AffineAnalyticChart X.toBase X.analytic X.points)
    (x : C.domain) : CommRingCat.of (ChartRing C) ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom (C.evaluation x).toRingHom

private theorem chartRingMap_compatibility {X : SmoothVariety}
    (C : AffineAnalyticChart X.toBase X.analytic X.points) (x : C.domain) :
    (X.points x.val).val = Spec.map (chartRingMap C x) ≫ C.embedding :=
  C.point_compatibility x

/-- Evaluation of a regular section at an analytic point over its domain. -/
def evaluate (X : SmoothVariety) (U : X.scheme.Opens) (s : Γ(X.scheme, U))
    (x : analyticOpen X U) : ℂ :=
  evalOpen (X.points x.val).val U x.property s

theorem evalOpen_congr {S : Scheme} {p q : complexBase ⟶ S} (h : p = q) (U : S.Opens)
    (hp : p origin ∈ U) (hq : q origin ∈ U) : evalOpen p U hp = evalOpen q U hq := by
  subst q
  rfl

theorem continuous_evaluate (X : SmoothVariety) (U : X.scheme.Opens) (s : Γ(X.scheme, U)) :
    Continuous (evaluate X U s) := by
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨C, _, hx⟩ := X.affine_covers x.val
  let W : Set (analyticOpen X U) := Subtype.val ⁻¹' (C.domain : Set X.analytic.space)
  have hW : IsOpen W := C.domain.isOpen.preimage continuous_subtype_val
  have hcont : ContinuousOn (evaluate X U s) W := by
    rw [continuousOn_iff_continuous_restrict]
    let α : W → C.domain := fun u => ⟨u.val.val, u.property⟩
    have hα : Continuous α :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    let φ : W → (CommRingCat.of (ChartRing C) ⟶ CommRingCat.of ℂ) :=
      fun u => chartRingMap C (α u)
    have hφ (r : ChartRing C) : Continuous (fun u => φ u r) :=
      ((continuous_apply r).comp C.euclideanTopology.continuous).comp hα
    let V := C.embedding ⁻¹ᵁ U
    have hV (u : W) : Spec.map (φ u) origin ∈ V := by
      change C.embedding (Spec.map (φ u) origin) ∈ U
      rw [← Scheme.Hom.comp_apply]
      change (Spec.map (chartRingMap C (α u)) ≫ C.embedding) origin ∈ U
      rw [← chartRingMap_compatibility C (α u)]
      exact u.val.property
    have h := continuous_affine_eval φ hφ V hV (C.embedding.app U s)
    apply h.congr
    intro u
    change evalOpen (Spec.map (φ u)) V (hV u) (C.embedding.app U s) =
      evalOpen (X.points u.val.val).val U u.val.property s
    have hi := ConcreteCategory.congr_hom
      (evalOpen_natural C.embedding (Spec.map (φ u)) U (hV u)) s
    have hu := ConcreteCategory.congr_hom
      (evalOpen_congr (chartRingMap_compatibility C (α u)) U u.val.property
        (by rw [Scheme.Hom.comp_apply]; exact hV u)) s
    exact hi.symm.trans hu.symm
  exact (hcont x hx).continuousAt (hW.mem_nhds hx)

/-- Any affine chart coordinate is represented by a regular function on the
scheme open which is the image of the chart. -/
theorem exists_chart_section {X : SmoothVariety}
    (C : AffineAnalyticChart X.toBase X.analytic X.points) (r : ChartRing C) :
    let U := C.embedding.opensRange (H := C.openImmersion)
    ∃ s : Γ(X.scheme, U), ∀ x : C.domain,
      evaluate X U s
        ⟨x.val, (mem_chart_iff C x.val).1 x.property⟩ = C.evaluation x r := by
  let g := C.embedding
  letI : IsOpenImmersion g := C.openImmersion
  let U := g.opensRange
  let A := Spec (CommRingCat.of (ChartRing C))
  let i : Γ(A, g ⁻¹ᵁ U) ⟶ Γ(A, ⊤) :=
    A.presheaf.map (eqToHom (Scheme.Hom.preimage_opensRange g).symm).op
  let p : Γ(X.scheme, U) ⟶ Γ(A, ⊤) := g.app U ≫ i
  haveI : IsIso (g.app U) := g.isIso_app U le_rfl
  haveI : IsIso p := by dsimp only [p, i]; infer_instance
  let v := (Scheme.ΓSpecIso (CommRingCat.of (ChartRing C))).inv r
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso p).2 v
  refine ⟨s, ?_⟩
  intro x
  let φ := chartRingMap C x
  let q := Spec.map φ
  have hq : g (q origin) ∈ U := Set.mem_range_self _
  have h1 := ConcreteCategory.congr_hom (evalOpen_natural g q U hq) s
  have h2 := ConcreteCategory.congr_hom (evalOpen_restrict q
    (V := ⊤) (U := g ⁻¹ᵁ U) (Scheme.Hom.preimage_opensRange g).ge (by simp)) (g.app U s)
  change evalOpen q ⊤ (by simp) (p s) = evalOpen q (g ⁻¹ᵁ U) hq (g.app U s) at h2
  rw [hs, evalOpen_top] at h2
  have h3 := ConcreteCategory.congr_hom
    (evalOpen_congr (chartRingMap_compatibility C x) U ((mem_chart_iff C x.val).1 x.property)
      (by rwa [Scheme.Hom.comp_apply])) s
  change evalOpen (X.points x.val).val U _ s = C.evaluation x r
  rw [h3, h1]
  change evalOpen q (g ⁻¹ᵁ U) hq (g.app U s) = C.evaluation x r
  rw [← h2]
  change φ ((Scheme.ΓSpecIso (CommRingCat.of (ChartRing C))).hom v) = C.evaluation x r
  exact congrArg (fun b : ChartRing C => φ b)
    (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (ChartRing C))) r)

end AnalyticAffineEvaluation
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
