import CodexAIGCStacksReesSheafBlowup
import CodexAIGCStacksReesExceptionalChart
import CodexAIGCStacksIdealSheafComap

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalChart.lean
SHA-256 3cf4d06871e6d76915007a1db8a2bd0889b9ea77ecd039d7af880354ffc26dcc
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits CommRingCat HomogeneousLocalization Opposite

universe u

namespace CodexAIGC.Stacks.Blowup

/-- Comapping an ideal along the inverse of a ring isomorphism is mapping it along the
isomorphism. -/
theorem comap_inv_eq_map_hom {A B : CommRingCat.{u}} (e : A ≅ B) (J : Ideal A) :
    J.comap e.inv.hom = J.map e.hom.hom :=
  Ideal.comap_symm (I := J) e.commRingCatIsoToRingEquiv

/-- Transporting a `Spec`-level ideal through the global sections of `Spec`: mapping along the
global sections of `Spec φ` after the canonical identification agrees with mapping along `φ`
first. -/
theorem map_appTop_map_ΓSpecIso_inv {R T : CommRingCat.{u}} (g : R ⟶ T) (J : Ideal R) :
    Ideal.map ((Spec.map g).appTop).hom (Ideal.map ((Scheme.ΓSpecIso R).inv).hom J)
      = Ideal.map ((Scheme.ΓSpecIso T).inv).hom (Ideal.map g.hom J) := by
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    Scheme.ΓSpecIso_inv_naturality]

/-- The inverse image of an ideal sheaf along an open immersion, on an affine open, is the image
of the ideal of the image affine open under the section isomorphism. -/
private theorem ideal_comap_eq_map_appIso_hom {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] (U : X.affineOpens) :
    (I.comap f).ideal U
      = Ideal.map (f.appIso U).hom.hom (I.ideal ⟨f ''ᵁ U, U.2.image_of_isOpenImmersion f⟩) := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, comap_inv_eq_map_hom]

variable {S : Scheme.{u}} (ℐ : S.IdealSheafData)

/-- **The inverse image of an ideal sheaf under the affine identification of an affine open.**
Read on `Spec Γ(S, U)` it is the ideal `ℐ(U)`. -/
theorem ideal_comap_fromSpec_top (U : S.affineOpens) :
    (ℐ.comap (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec).ideal
        ⟨⊤, isAffineOpen_top _⟩
      = Ideal.map ((Scheme.ΓSpecIso Γ(S, U.1)).inv).hom (ℐ.ideal U) := by
  have hV : ((CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec ''ᵁ
      (⊤ : (Spec Γ(S, U.1)).Opens)) ≤ (U : S.Opens) :=
    ((CodexAIGC.Stacks.RelativeProj.isAffineOpen U).opensRange_fromSpec ▸
      Scheme.Hom.image_top_eq_opensRange _).le
  have hρ : S.presheaf.map (homOfLE hV).op ≫
        ((CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec.appIso
          (⊤ : (Spec Γ(S, U.1)).Opens)).hom
      = (Scheme.ΓSpecIso Γ(S, U.1)).inv := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    simp only [Scheme.Hom.appLE, (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec_app_self,
      Category.assoc, ← Functor.map_comp, ← op_comp]
    simp
  have h1 := ideal_comap_eq_map_appIso_hom ℐ (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec
      ⟨⊤, isAffineOpen_top _⟩
  have h2 := ℐ.map_ideal (U := ⟨_, (isAffineOpen_top (Spec Γ(S, U.1))).image_of_isOpenImmersion
      (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec⟩) (V := U) hV
  rw [h1, ← h2, Ideal.map_map]
  exact congrArg (fun φ : Γ(S, U.1) ⟶ _ => Ideal.map φ.hom (ℐ.ideal U)) hρ

/-! ### The affine chart of a blowup over its base -/

/-- The chart of the blowup over an affine open `U`, composed with the blowup morphism, is the
structure morphism of the chart followed by the inclusion of `U`. -/
theorem blowUpChart_blowUpToBase (U : S.affineOpens) :
    blowUpChart ℐ U ≫ blowUpToBase ℐ =
      CodexAIGC.Stacks.RelativeProj.chartToOpen (fun W : S.affineOpens ↦ reesGrading (ℐ.ideal W)) U
        (reesBase ℐ U) ≫ U.1.ι :=
  (reesData ℐ).chartι_toBase U

/-- The ring of the homogeneous standard chart over an affine open of the base. -/
abbrev homogeneousChartRing (U : S.affineOpens) {a : Γ(S, U.1)} (ha : a ∈ ℐ.ideal U) :=
  Away (reesGrading (ℐ.ideal U)) (reesDegOne (ℐ.ideal U) ha)

/-- A homogeneous standard chart as an open subscheme of the blowup. -/
def blowUpHomogeneousChart (U : S.affineOpens) {a : Γ(S, U.1)} (ha : a ∈ ℐ.ideal U) :
    Spec (.of (homogeneousChartRing ℐ U ha)) ⟶ blowUp ℐ :=
  Proj.awayι (reesGrading (ℐ.ideal U)) _ (reesDegOne_mem_reesGrading _ ha) Nat.one_pos ≫
    blowUpChart ℐ U

instance (U : S.affineOpens) {a : Γ(S, U.1)} (ha : a ∈ ℐ.ideal U) :
    IsOpenImmersion (blowUpHomogeneousChart ℐ U ha) := IsOpenImmersion.comp _ _

theorem iSup_opensRange_blowUpHomogeneousChart (U : S.affineOpens) :
    ⨆ r : ℐ.ideal U, (blowUpHomogeneousChart ℐ U r.2).opensRange =
      blowUpToBase ℐ ⁻¹ᵁ (U : S.Opens) := by
  change _ = (reesData ℐ).toBase ⁻¹ᵁ (U : S.Opens)
  rw [(reesData ℐ).toBase_preimage_coe U]
  simp only [blowUpHomogeneousChart, Scheme.Hom.opensRange_comp, ← Scheme.Hom.image_iSup,
    Proj.opensRange_awayι, iSup_basicOpen_reesDegOne_eq_top, Scheme.Hom.image_top_eq_opensRange,
    blowUpChart]

/-- The regular chart uses the structure map from the base through degree-zero localization. -/
theorem blowUpHomogeneousChart_blowUpToBase (U : S.affineOpens) {a : Γ(S, U.1)}
    (ha : a ∈ ℐ.ideal U) :
    blowUpHomogeneousChart ℐ U ha ≫ blowUpToBase ℐ =
      Spec.map (CommRingCat.ofHom (R := Γ(S, U.1)) (S := homogeneousChartRing ℐ U ha)
        (exceptionalChartBase (ℐ.ideal U) a ha)) ≫
      (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec := by
  rw [blowUpHomogeneousChart, Category.assoc, blowUpChart_blowUpToBase,
    CodexAIGC.Stacks.RelativeProj.chartToOpen]
  simp only [Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).isoSpec_inv_ι,
    ← Spec.map_comp_assoc]; rfl

set_option maxHeartbeats 3000000 in
/-- The inverse image of the exceptional ideal on the spectrum of the homogeneous
standard chart is generated by the image of its defining section. -/
theorem ideal_comap_exceptionalIdeal_blowUpHomogeneousChart (U : S.affineOpens) {a : Γ(S, U.1)}
    (ha : a ∈ ℐ.ideal U) :
    ((exceptionalIdeal ℐ).comap (blowUpHomogeneousChart ℐ U ha)).ideal ⟨⊤, isAffineOpen_top _⟩
      = Ideal.span {((Scheme.ΓSpecIso
            (CommRingCat.of (homogeneousChartRing ℐ U ha))).inv.hom
          (exceptionalChartBase (ℐ.ideal U) a ha a))} := by
  have h0 := Scheme.IdealSheafData.comap_comp ℐ (blowUpHomogeneousChart ℐ U ha) (blowUpToBase ℐ)
  have h1 := congrArg (fun f : Spec (CommRingCat.of (homogeneousChartRing ℐ U ha)) ⟶ S =>
    ℐ.comap f) (blowUpHomogeneousChart_blowUpToBase ℐ U ha)
  have h2 := Scheme.IdealSheafData.comap_comp ℐ
    (Spec.map (CommRingCat.ofHom (exceptionalChartBase (ℐ.ideal U) a ha)))
    (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec
  have hgoal := congrArg
    (fun J : (Spec (CommRingCat.of (homogeneousChartRing ℐ U ha))).IdealSheafData =>
      J.ideal ⟨⊤, isAffineOpen_top _⟩) (h0.symm.trans (h1.trans h2))
  have hA := CodexAIGC.Stacks.IdealSheaf.ideal_comap_top_of_isAffine
    (ℐ.comap (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).fromSpec)
    (Spec.map (CommRingCat.ofHom (exceptionalChartBase (ℐ.ideal U) a ha)))
  have hB := congrArg
    (fun J : Ideal Γ(Spec Γ(S, U.1), ⊤) =>
      Ideal.map ((Spec.map (CommRingCat.ofHom
        (exceptionalChartBase (ℐ.ideal U) a ha))).appTop).hom J)
    (ideal_comap_fromSpec_top ℐ U)
  have hC := map_appTop_map_ΓSpecIso_inv
    (CommRingCat.ofHom (exceptionalChartBase (ℐ.ideal U) a ha)) (ℐ.ideal U)
  have hD := congrArg
    (fun J : Ideal (homogeneousChartRing ℐ U ha) =>
      Ideal.map ((Scheme.ΓSpecIso
        (CommRingCat.of (homogeneousChartRing ℐ U ha))).inv).hom J)
    (exceptionalChartBase_idealMap_eq_span (ℐ.ideal U) a ha)
  have hE : Ideal.map
      ((Scheme.ΓSpecIso (CommRingCat.of (homogeneousChartRing ℐ U ha))).inv).hom
      (Ideal.span {exceptionalChartBase (ℐ.ideal U) a ha a}) =
      Ideal.span {((Scheme.ΓSpecIso
        (CommRingCat.of (homogeneousChartRing ℐ U ha))).inv).hom
        (exceptionalChartBase (ℐ.ideal U) a ha a)} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact hgoal.trans (hA.trans (hB.trans (hC.trans (hD.trans hE))))

/-- A nonzerodivisor stays one under a ring isomorphism. -/
theorem mem_nonZeroDivisors_iso {A B : CommRingCat.{u}} (e : A ≅ B) {t : A}
    (ht : t ∈ nonZeroDivisors A) : e.hom.hom t ∈ nonZeroDivisors B := by
  rw [← MulEquivClass.map_nonZeroDivisors e.commRingCatIsoToRingEquiv]
  exact ⟨t, ht, rfl⟩

/-- The section obtained from the image of the chart generator by the two
isomorphisms of section rings. -/
def exceptionalChartSection (U : S.affineOpens) {a : Γ(S, U.1)} (ha : a ∈ ℐ.ideal U) :
    Γ(blowUp ℐ, blowUpHomogeneousChart ℐ U ha ''ᵁ ⊤) :=
  (((blowUpHomogeneousChart ℐ U ha).appIso
        (⊤ : (Spec (CommRingCat.of (homogeneousChartRing ℐ U ha))).Opens)).inv).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (homogeneousChartRing ℐ U ha))).inv.hom
      (exceptionalChartBase (ℐ.ideal U) a ha a))

/-- The exceptional ideal on the image of a standard chart is generated by
`exceptionalChartSection`. -/
theorem ideal_exceptionalIdeal_blowUpHomogeneousChart (U : S.affineOpens)
    {a : Γ(S, U.1)} (ha : a ∈ ℐ.ideal U) :
    (exceptionalIdeal ℐ).ideal ⟨blowUpHomogeneousChart ℐ U ha ''ᵁ ⊤,
        (isAffineOpen_top _).image_of_isOpenImmersion _⟩ =
      Ideal.span {exceptionalChartSection ℐ U ha} := by
  have h1 := ideal_comap_eq_map_appIso_hom (exceptionalIdeal ℐ) (blowUpHomogeneousChart ℐ U ha)
    ⟨⊤, isAffineOpen_top _⟩
  have h2 := ideal_comap_exceptionalIdeal_blowUpHomogeneousChart ℐ U ha
  have h5 := congrArg
    (fun J => Ideal.map (((blowUpHomogeneousChart ℐ U ha).appIso (⊤ : (Spec (CommRingCat.of
      (homogeneousChartRing ℐ U ha))).Opens)).inv).hom J)
    (h1.symm.trans h2)
  simp only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
    Ideal.map_id, Ideal.map_span, Set.image_singleton] at h5
  exact h5

/-- **Stacks Project, Tag 02OS, second assertion, affine-local form.** The generator of the
exceptional ideal on an affine chart of the blowup is a nonzerodivisor.

This is the sentence "`a` maps to a nonzerodivisor in `A'`" of the proof of Stacks tag 02OS. -/
theorem exceptionalChartSection_mem_nonZeroDivisors (U : S.affineOpens)
    {a : Γ(S, U.1)} (ha : a ∈ ℐ.ideal U) :
    exceptionalChartSection ℐ U ha ∈
      nonZeroDivisors Γ(blowUp ℐ, blowUpHomogeneousChart ℐ U ha ''ᵁ ⊤) :=
  mem_nonZeroDivisors_iso
    ((blowUpHomogeneousChart ℐ U ha).appIso (⊤ : (Spec (CommRingCat.of
      (homogeneousChartRing ℐ U ha))).Opens)).symm
    (mem_nonZeroDivisors_iso
      (Scheme.ΓSpecIso (CommRingCat.of (homogeneousChartRing ℐ U ha))).symm
      (exceptionalChartBase_mem_nonZeroDivisors (ℐ.ideal U) a ha))

/-- The exceptional ideal on a standard chart is generated by a nonzerodivisor. -/
theorem exists_span_eq_ideal_exceptionalIdeal_blowUpHomogeneousChart (U : S.affineOpens)
    {a : Γ(S, U.1)} (ha : a ∈ ℐ.ideal U) :
    ∃ t ∈ nonZeroDivisors Γ(blowUp ℐ, blowUpHomogeneousChart ℐ U ha ''ᵁ ⊤),
      (exceptionalIdeal ℐ).ideal ⟨blowUpHomogeneousChart ℐ U ha ''ᵁ ⊤,
          (isAffineOpen_top _).image_of_isOpenImmersion _⟩ = Ideal.span {t} :=
  ⟨exceptionalChartSection ℐ U ha, exceptionalChartSection_mem_nonZeroDivisors ℐ U ha,
    ideal_exceptionalIdeal_blowUpHomogeneousChart ℐ U ha⟩

/-- At each point of the blowup the exceptional ideal has a regular generator
on an affine open neighbourhood. -/
theorem exceptionalIdeal_locally_regular : ∀ x : blowUp ℐ,
    ∃ V : (blowUp ℐ).affineOpens, x ∈ V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(blowUp ℐ, V.1), (exceptionalIdeal ℐ).ideal V = Ideal.span {t} := by
  intro x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((blowUpToBase ℐ).base x)) isOpen_univ
  let U : S.affineOpens := ⟨V, hV⟩
  have hmem : x ∈ blowUpToBase ℐ ⁻¹ᵁ (U : S.Opens) := hxV
  rw [← iSup_opensRange_blowUpHomogeneousChart ℐ U, TopologicalSpace.Opens.mem_iSup] at hmem
  obtain ⟨r, hr⟩ := hmem
  refine ⟨⟨_, (isAffineOpen_top _).image_of_isOpenImmersion _⟩, ?_,
    exists_span_eq_ideal_exceptionalIdeal_blowUpHomogeneousChart ℐ U r.2⟩
  change x ∈ blowUpHomogeneousChart ℐ U r.2 ''ᵁ ⊤
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact hr

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.iSup_opensRange_blowUpHomogeneousChart
#print axioms CodexAIGC.Stacks.Blowup.blowUpHomogeneousChart_blowUpToBase
#print axioms CodexAIGC.Stacks.Blowup.ideal_exceptionalIdeal_blowUpHomogeneousChart
#print axioms CodexAIGC.Stacks.Blowup.exceptionalChartSection_mem_nonZeroDivisors
#print axioms CodexAIGC.Stacks.Blowup.exceptionalIdeal_locally_regular
