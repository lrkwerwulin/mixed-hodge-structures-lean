import CodexAIGCAnalyticClosedRange
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Evaluation on affine charts and arbitrary scheme opens at complex points. -/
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

abbrev ChartRing {X : SmoothVariety} (C : AffineAnalyticChart X.toBase X.analytic X.points) :=
  MvPolynomial (Fin C.ambient) ℂ ⧸ C.relations

theorem mem_chart_iff {X : SmoothVariety} (C : AffineAnalyticChart X.toBase X.analytic X.points)
    (x : X.analytic.space) : x ∈ C.domain ↔ schemePoint X x ∈ Set.range C.embedding := by
  constructor
  · intro hx
    unfold schemePoint
    rw [C.point_compatibility ⟨x, hx⟩, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  · intro hx
    let p := X.points x
    letI : IsOpenImmersion C.embedding := C.openImmersion
    have hRange : Set.range p.val ⊆ Set.range C.embedding := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z origin]
      exact hx
    let f := IsOpenImmersion.lift C.embedding p.val hRange
    obtain ⟨φ, hφ⟩ := Spec.map_surjective f
    have hf : Spec.map φ ≫ C.embedding = p.val := by
      rw [hφ]
      exact IsOpenImmersion.lift_fac _ _ _
    let c : ℂ →+* ChartRing C := algebraMap ℂ (ChartRing C)
    have hbase : Spec.map φ ≫ Spec.map (CommRingCat.ofHom c) = 𝟙 _ := by
      change Spec.map φ ≫ Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℂ (ChartRing C))).op = 𝟙 _
      rw [← C.over, ← Category.assoc, hf]
      exact p.property
    have hmap : Spec.map (CommRingCat.ofHom (φ.hom.comp c)) =
        Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_id, Spec.map_id]
      exact hbase
    have hc : φ.hom.comp c = RingHom.id ℂ :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hmap)
    let a : ChartRing C →ₐ[ℂ] ℂ :=
      { φ.hom with commutes' := fun r => DFunLike.congr_fun hc r }
    obtain ⟨u, hu⟩ := C.evaluation_bijective.2 a
    have hu' : (X.points u.val).val = p.val := by
      rw [C.point_compatibility, hu]
      exact hf
    have hux : u.val = x := X.points.injective (Subtype.ext hu')
    rw [← hux]
    exact u.property

private theorem top_le_preimage {S : Scheme} (p : complexBase ⟶ S) (U : S.Opens)
    (hx : p origin ∈ U) : ⊤ ≤ p ⁻¹ᵁ U := by
  intro z _
  change p z ∈ U
  rw [Subsingleton.elim z origin]
  exact hx

/-- Pull a section back along the complex point and read it in the residue field ℂ. -/
def evalOpen {S : Scheme} (p : complexBase ⟶ S) (U : S.Opens)
    (hx : p origin ∈ U) : Γ(S, U) ⟶ CommRingCat.of ℂ :=
  p.appLE U ⊤ (top_le_preimage p U hx) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom

theorem evalOpen_restrict {S : Scheme} (p : complexBase ⟶ S) {U V : S.Opens}
    (h : V ≤ U) (hx : p origin ∈ V) :
    S.presheaf.map (homOfLE h).op ≫ evalOpen p V hx = evalOpen p U (h hx) := by
  simp only [evalOpen, Scheme.Hom.map_appLE_assoc]

theorem evalOpen_natural {S T : Scheme} (f : S ⟶ T) (p : complexBase ⟶ S)
    (U : T.Opens) (hx : f (p origin) ∈ U) :
    evalOpen (p ≫ f) U (by rwa [Scheme.Hom.comp_apply]) =
      f.app U ≫ evalOpen p (f ⁻¹ᵁ U) hx := by
  simp only [evalOpen, Scheme.Hom.comp_appLE, Category.assoc]

theorem evalOpen_top {R : CommRingCat} (φ : R ⟶ CommRingCat.of ℂ) :
    evalOpen (Spec.map φ) ⊤ (by simp) = (Scheme.ΓSpecIso R).hom ≫ φ := by
  simpa [evalOpen, Scheme.Hom.appLE] using Scheme.ΓSpecIso_naturality φ

end AnalyticAffineEvaluation
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
