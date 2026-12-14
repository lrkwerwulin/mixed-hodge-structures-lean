import CodexAIGCSNCNormalTorusOrdinaryCohomology
import CodexAIGCPuncturedPolydiskAngularRestriction

/-! A cofinal family for the actual direct-image presheaf. Its angular
maps, defined using one fixed adapted chart, commute with the inclusions
of inverse-image opens. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace ContinuousMap

namespace CodexAIGC.SNCNormalTorusOrdinaryCohomology

open MixedHodge.PetersSteenbrink.Ch04
open PuncturedPolydiskNormalHomotopy PuncturedPolydiskProduct SNCPuncturedPolydiskCharts

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) {x : X.space}
variable (c : AdaptedChart D.component x)

abbrev Neighborhood :=
  { U : OpenNhds x //
    ∃ r : ℝ, 0 < r ∧
      ∃ e : (U.1 ⊓ D.openComplement : Opens X.space) ≃ₜ
          ↥(domain (activeCoordinates D c) (c.chart.val x) r),
        ∀ y, (e y).val = c.chart.val y.val }

theorem neighborhood_cofinal (V : Opens X.space) (hx : x ∈ V) :
    ∃ U : Neighborhood D c, U.val.val ≤ V := by
  obtain ⟨W, r, hWV, hxW, hr, e, he⟩ := SNCPuncturedPolydiskCharts.neighborhoods D V hx c
  exact ⟨⟨⟨W, hxW⟩, r, hr, e, he⟩, hWV⟩

theorem neighborhood_smaller (U : Neighborhood D c) (V : Opens X.space) (hx : x ∈ V) :
    ∃ W : Neighborhood D c, W ≤ U ∧ W.val.val ≤ V := by
  obtain ⟨W, hW⟩ := neighborhood_cofinal D c (U.val.val ⊓ V) ⟨U.val.property, hx⟩
  exact ⟨W, hW.trans inf_le_left, hW.trans inf_le_right⟩

private abbrev radius (U : Neighborhood D c) : ℝ := Classical.choose U.property

private theorem radius_pos (U : Neighborhood D c) : 0 < radius D c U :=
  (Classical.choose_spec U.property).1

private def chartIso (U : Neighborhood D c) :
    (U.val.val ⊓ D.openComplement : Opens X.space) ≃ₜ
      ↥(domain (activeCoordinates D c) (c.chart.val x) (radius D c U)) :=
  Classical.choose (Classical.choose_spec U.property).2

private theorem chartIso_value (U : Neighborhood D c)
    (z : (U.val.val ⊓ D.openComplement : Opens X.space)) :
    (chartIso D c U z).val = c.chart.val z.val :=
  Classical.choose_spec (Classical.choose_spec U.property).2 z

/-- The inverse image under the original inclusion is the punctured open
set in the ambient manifold. The homeomorphism preserves the ambient point. -/
def puncturedPreimageHomeomorph (V : Opens X.space) :
    (Opens.comap D.inclusion.hom V) ≃ₜ (V ⊓ D.openComplement : Opens X.space) where
  toFun z := ⟨z.val.val, z.property, z.val.property⟩
  invFun z := ⟨⟨z.val, z.property.2⟩, z.property.1⟩
  left_inv z := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem center_zero :
    ∀ i ∈ activeCoordinates D c, c.chart.val x i = 0 :=
  fun _ hi => (Finset.mem_filter.1 hi).2.2

private def labelHomeomorph :
    NormalTorus (activeCoordinates D c) ≃ₜ NormalTorus (activeComponents D x) :=
  Homeomorph.piCongrLeft (Y := fun _ => AddCircle (1 : ℝ)) (activeLabelEquiv D c)

/-- The chosen angle map starts on the exact inverse-image open used by
`localDirectImageCohomologyPresheaf`. -/
def neighborhoodAngle (U : Neighborhood D c) :
    (Opens.comap D.inclusion.hom U.val.val) ≃ₕ NormalTorus (activeComponents D x) :=
  ((puncturedPreimageHomeomorph D U.val.val).trans (chartIso D c U)).toHomotopyEquiv.trans
    ((equiv (activeCoordinates D c) (c.chart.val x) (radius D c U)
      (radius_pos D c U) (center_zero D c)).trans (labelHomeomorph D c).toHomotopyEquiv)

set_option maxHeartbeats 1200000 in
private theorem angle_same_point {d : ℕ} {K : Finset (Fin d)} {a : Fin d → ℂ}
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (ha : ∀ i ∈ K, a i = 0)
    (z : ↥(domain K a s)) (w : ↥(domain K a r)) (hz : z.val = w.val) :
    equiv K a s hs ha z = equiv K a r hr ha w := by
  rcases le_total s r with h | h
  · have he : ContinuousMap.inclusion (domain_mono K a h) z = w := Subtype.ext hz
    have hw := congrArg (fun f : TopCat.of ↥(domain K a s) ⟶ TopCat.of (NormalTorus K) => f z)
      (angular_restriction K a h hs hr ha)
    change equiv K a r hr ha (ContinuousMap.inclusion (domain_mono K a h) z) =
      equiv K a s hs ha z at hw
    exact hw.symm.trans (congrArg (fun v => equiv K a r hr ha v) he)
  · have he : ContinuousMap.inclusion (domain_mono K a h) w = z := Subtype.ext hz.symm
    have hz' := congrArg (fun f : TopCat.of ↥(domain K a r) ⟶ TopCat.of (NormalTorus K) => f w)
      (angular_restriction K a h hr hs ha)
    change equiv K a s hs ha (ContinuousMap.inclusion (domain_mono K a h) w) =
      equiv K a r hr ha w at hz'
    exact (congrArg (fun v => equiv K a s hs ha v) he).symm.trans hz'

theorem neighborhoodAngle_restrict {U V : Neighborhood D c} (h : U ≤ V) :
    openInclusion (T := TopCat.of D.openComplement)
        (V := Opens.comap D.inclusion.hom U.val.val)
        (W := Opens.comap D.inclusion.hom V.val.val)
        (fun _ hz => (show U.val.val ≤ V.val.val from h) hz) ≫
      TopCat.ofHom (neighborhoodAngle D c V).toFun =
    TopCat.ofHom (neighborhoodAngle D c U).toFun := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  let z' : (Opens.comap D.inclusion.hom V.val.val) :=
    ⟨z.val, (show U.val.val ≤ V.val.val from h) z.property⟩
  let a := c.chart.val x
  let K := activeCoordinates D c
  let q (W : Neighborhood D c) := (puncturedPreimageHomeomorph D W.val.val).trans (chartIso D c W)
  change labelHomeomorph D c
    (equiv K a _ (radius_pos D c V) (center_zero D c) (q V z')) =
    labelHomeomorph D c (equiv K a _ (radius_pos D c U) (center_zero D c) (q U z))
  apply congrArg (labelHomeomorph D c)
  apply angle_same_point
  change (chartIso D c V (puncturedPreimageHomeomorph D V.val.val z')).val =
    (chartIso D c U (puncturedPreimageHomeomorph D U.val.val z)).val
  rw [chartIso_value, chartIso_value]
  rfl

end CodexAIGC.SNCNormalTorusOrdinaryCohomology

#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.neighborhood_cofinal
#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.neighborhood_smaller
#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.puncturedPreimageHomeomorph
#print axioms CodexAIGC.SNCNormalTorusOrdinaryCohomology.neighborhoodAngle_restrict
