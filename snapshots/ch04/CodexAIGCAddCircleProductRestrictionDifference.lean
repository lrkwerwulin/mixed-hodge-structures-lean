import CodexAIGCDisjointOpenContinuousCohomology
import CodexAIGCAddCircleTwoArcProduct
import CodexAIGCTorusMayerVietorisLinear

/-! Under the actual second projections on the two rectangles and both
components of their overlap, the cohomology restriction difference is
the diagonal difference. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex TopologicalSpace ContinuousMap Set

namespace CodexAIGC.AddCircleTwoArcCover

open MixedHodge.RingContinuousSingular TorusMayerVietoris

variable (R : Type) [CommRing R] (Y : Type) [TopologicalSpace Y]

abbrev leftRect := rectangle Y (arc 0)
abbrev rightRect := rectangle Y (arc (1 / 2))
abbrev overlapRect := (leftRect Y ⊓ rightRect Y : Opens (Circle × Y))
abbrev pairCohomology (n : ℕ) := continuousCohomology R Y n × continuousCohomology R Y n

private def intervalProjection (a b : ℝ) (h : a < b) :
    (↥(Ioo a b) × Y) ≃ₕ Y := by
  letI : ContractibleSpace ↥(Ioo a b) :=
    (convex_Ioo a b).contractibleSpace ⟨(a + b) / 2, by constructor <;> linarith⟩
  exact ((Classical.choice (ContractibleSpace.hequiv_unit ↥(Ioo a b))).prodCongr
    (ContinuousMap.HomotopyEquiv.refl Y)).trans (Homeomorph.uniqueProd Unit Y).toHomotopyEquiv

def rectanglePairEquiv (n : ℕ) :
    pairCohomology R Y n ≃ₗ[R] (binaryMiddle R (leftRect Y) (rightRect Y)).homology n :=
  let l := (continuousHomotopyCohomologyIso R (rectangleProjection Y 0) n).toLinearEquiv
  let r := (continuousHomotopyCohomologyIso R (rectangleProjection Y (1 / 2)) n).toLinearEquiv
  (l.prodCongr r).trans (productCochainsHomologyIso R (continuousNativeCochains R (leftRect Y))
    (continuousNativeCochains R (rightRect Y)) n).toLinearEquiv.symm

private theorem rectanglePairEquiv_fst (n : ℕ) (x : pairCohomology R Y n) :
    (homologyMap (productCochainsFst R (continuousNativeCochains R (leftRect Y))
      (continuousNativeCochains R (rightRect Y))) n).hom (rectanglePairEquiv R Y n x) =
        (continuousHomotopyCohomologyIso R (rectangleProjection Y 0) n).toLinearEquiv x.1 := by
  let p := (productCochainsHomologyIso R (continuousNativeCochains R (leftRect Y))
    (continuousNativeCochains R (rightRect Y)) n).toLinearEquiv
  let l := (continuousHomotopyCohomologyIso R (rectangleProjection Y 0) n).toLinearEquiv
  let r := (continuousHomotopyCohomologyIso R (rectangleProjection Y (1 / 2)) n).toLinearEquiv
  have h := congrArg (fun f => f.hom (rectanglePairEquiv R Y n x))
    (productCochainsHomologyIso_fst R (continuousNativeCochains R (leftRect Y))
      (continuousNativeCochains R (rightRect Y)) n)
  change (p (p.symm (l x.1, r x.2))).1 = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private theorem rectanglePairEquiv_snd (n : ℕ) (x : pairCohomology R Y n) :
    (homologyMap (productCochainsSnd R (continuousNativeCochains R (leftRect Y))
      (continuousNativeCochains R (rightRect Y))) n).hom (rectanglePairEquiv R Y n x) =
        (continuousHomotopyCohomologyIso R (rectangleProjection Y (1 / 2)) n).toLinearEquiv x.2 := by
  let p := (productCochainsHomologyIso R (continuousNativeCochains R (leftRect Y))
    (continuousNativeCochains R (rightRect Y)) n).toLinearEquiv
  let l := (continuousHomotopyCohomologyIso R (rectangleProjection Y 0) n).toLinearEquiv
  let r := (continuousHomotopyCohomologyIso R (rectangleProjection Y (1 / 2)) n).toLinearEquiv
  have h := congrArg (fun f => f.hom (rectanglePairEquiv R Y n x))
    (productCochainsHomologyIso_snd R (continuousNativeCochains R (leftRect Y))
      (continuousNativeCochains R (rightRect Y)) n)
  change (p (p.symm (l x.1, r x.2))).2 = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private abbrev leftPiece := ↥(Ioo (0 : ℝ) (1 / 2)) × Y
private abbrev rightPiece := ↥(Ioo (1 / 2 : ℝ) 1) × Y

private def overlapHomeo : overlapRect Y ≃ₜ (leftPiece Y ⊕ rightPiece Y) :=
  rectangleOverlap Y

private def overlapProjection : C(overlapRect Y, Y) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

private def sumProjection : C(leftPiece Y ⊕ rightPiece Y, Y) :=
  ⟨Sum.elim Prod.snd Prod.snd, continuous_sumElim.2 ⟨continuous_snd, continuous_snd⟩⟩

private def leftPieceEquiv (n : ℕ) :
    continuousCohomology R Y n ≃ₗ[R] continuousCohomology R (leftPiece Y) n :=
  (continuousHomotopyCohomologyIso R (intervalProjection Y 0 (1 / 2) (by norm_num)) n).toLinearEquiv

private def rightPieceEquiv (n : ℕ) :
    continuousCohomology R Y n ≃ₗ[R] continuousCohomology R (rightPiece Y) n :=
  (continuousHomotopyCohomologyIso R (intervalProjection Y (1 / 2) 1 (by norm_num)) n).toLinearEquiv

private def overlapHomeoEquiv (n : ℕ) :
    continuousCohomology R (leftPiece Y ⊕ rightPiece Y) n ≃ₗ[R]
      continuousCohomology R (overlapRect Y) n :=
  (continuousHomotopyCohomologyIso R (overlapHomeo Y).toHomotopyEquiv n).toLinearEquiv

def overlapPairEquiv (n : ℕ) :
    continuousCohomology R (overlapRect Y) n ≃ₗ[R] pairCohomology R Y n :=
  (overlapHomeoEquiv R Y n).symm.trans
    ((sumCohomologyIso R (leftPiece Y) (rightPiece Y) n).toLinearEquiv.trans
      ((leftPieceEquiv R Y n).symm.prodCongr (rightPieceEquiv R Y n).symm))

private theorem overlapPairEquiv_projection (n : ℕ) (x : continuousCohomology R Y n) :
    overlapPairEquiv R Y n
      ((continuousCohomologyPullback R (overlapProjection Y) (overlapProjection Y).continuous n).hom x) =
      (x, x) := by
  let s := (sumCohomologyIso R (leftPiece Y) (rightPiece Y) n).toLinearEquiv
  let q := overlapHomeoEquiv R Y n
  let z := (continuousCohomologyPullback R (sumProjection Y) (sumProjection Y).continuous n).hom x
  have hq := continuousCohomologyPullback_comp R (overlapHomeo Y) (overlapHomeo Y).continuous
    (sumProjection Y) (sumProjection Y).continuous n
  let p := (sumProjection Y).comp (overlapHomeo Y).toHomotopyEquiv.toFun
  have hw : p = overlapProjection Y := ContinuousMap.ext (rectangleOverlap_snd Y)
  have hp := congrArg (fun f : C(overlapRect Y, Y) =>
    continuousCohomologyPullback R f f.continuous n) hw
  have hz : q z = (continuousCohomologyPullback R (overlapProjection Y)
      (overlapProjection Y).continuous n).hom x :=
    congrArg (fun f => f.hom x) (hq.symm.trans hp)
  have hl : (s z).1 = leftPieceEquiv R Y n x := by
    change ((sumCohomologyIso R (leftPiece Y) (rightPiece Y) n).hom.hom z).1 = _
    rw [sumCohomologyIso_fst]
    have hc := continuousCohomologyPullback_comp R
      (Sum.inl : leftPiece Y → leftPiece Y ⊕ rightPiece Y) continuous_inl
      (sumProjection Y) (sumProjection Y).continuous n
    exact congrArg (fun f => f.hom x) hc.symm
  have hr : (s z).2 = rightPieceEquiv R Y n x := by
    change ((sumCohomologyIso R (leftPiece Y) (rightPiece Y) n).hom.hom z).2 = _
    rw [sumCohomologyIso_snd]
    have hc := continuousCohomologyPullback_comp R
      (Sum.inr : rightPiece Y → leftPiece Y ⊕ rightPiece Y) continuous_inr
      (sumProjection Y) (sumProjection Y).continuous n
    exact congrArg (fun f => f.hom x) hc.symm
  change ((leftPieceEquiv R Y n).symm.prodCongr (rightPieceEquiv R Y n).symm)
    (s (q.symm ((continuousCohomologyPullback R (overlapProjection Y)
      (overlapProjection Y).continuous n).hom x))) = _
  rw [← hz, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply, hl, hr]
  simp only [LinearEquiv.symm_apply_apply]

theorem rectangleDifference_diagonal (n : ℕ) (x : pairCohomology R Y n) :
    overlapPairEquiv R Y n
      ((binaryCoverDifference R (leftRect Y) (rightRect Y) n).hom (rectanglePairEquiv R Y n x)) =
      diagonalDifference R (continuousCohomology R Y n) x := by
  let il : overlapRect Y → leftRect Y := Set.inclusion inf_le_left
  let ir : overlapRect Y → rightRect Y := Set.inclusion inf_le_right
  have hl : Continuous il := continuous_inclusion _
  have hr : Continuous ir := continuous_inclusion _
  let p := continuousCohomologyPullback R (overlapProjection Y) (overlapProjection Y).continuous n
  rw [binaryCoverDifference_eq]
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [rectanglePairEquiv_fst, rectanglePairEquiv_snd]
  have h₁ := continuousCohomologyPullback_comp R il hl (rectangleProjection Y 0)
    (rectangleProjection Y 0).continuous n
  have h₂ := continuousCohomologyPullback_comp R ir hr (rectangleProjection Y (1 / 2))
    (rectangleProjection Y (1 / 2)).continuous n
  have hleft : p.hom x.1 = (continuousCohomologyPullback R il hl n).hom
      ((continuousHomotopyCohomologyIso R (rectangleProjection Y 0) n).toLinearEquiv x.1) :=
    congrArg (fun f => f.hom x.1) h₁
  have hright : p.hom x.2 = (continuousCohomologyPullback R ir hr n).hom
      ((continuousHomotopyCohomologyIso R (rectangleProjection Y (1 / 2)) n).toLinearEquiv x.2) :=
    congrArg (fun f => f.hom x.2) h₂
  change overlapPairEquiv R Y n
      ((continuousCohomologyPullback R il hl n).hom
        ((continuousHomotopyCohomologyIso R (rectangleProjection Y 0) n).toLinearEquiv x.1) -
      (continuousCohomologyPullback R ir hr n).hom
        ((continuousHomotopyCohomologyIso R (rectangleProjection Y (1 / 2)) n).toLinearEquiv x.2)) = _
  rw [← hleft, ← hright, map_sub]
  rw [overlapPairEquiv_projection, overlapPairEquiv_projection]
  rfl

end CodexAIGC.AddCircleTwoArcCover

#print axioms CodexAIGC.AddCircleTwoArcCover.rectangleDifference_diagonal
