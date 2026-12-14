import CodexAIGCSec02ResidueRegularGerm
import CodexAIGCHolomorphicDenseExtension
import CodexAIGCSec02OrdinaryResidueSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace

namespace CodexAIGC.Sec02RestrictedResidueProof

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

/-- At weight |I| the defining logarithmic residue is the restriction of
a full holomorphic form on the original intersection stratum. -/
theorem ordinary_section (q : ℕ) (V : Opens X.space)
    (a : logWeightSubmodule D V (I.card + q) I.card) :
    ∃ b : HolomorphicForm (intersectionModel D I).analytic (stratumOpen D I V) q,
      ordinaryToLogSections (intersectionBoundary D I).divisor (stratumOpen D I V) q b =
        residueSections D I q V a.val := by
  let E := (intersectionBoundary D I).divisor
  let U := stratumOpen D I V
  let A := Sec02ResidueCleanHolomorphic.cleanSection a.val
  obtain ⟨b, hb⟩ := HolomorphicDenseExtension.exists_of_chart_germs E U q A
    (fun y hy => Sec02ResidueRegularGerm.exists_regular_germ a.val a.property y hy)
  let h := Sec02ResidueDifferential.derivativeLaw D I q V
  have he : residueSections D I q V = Sec02ResidueLogarithmicSections.linear D I q V h :=
    Sec02ResidueLocalNumerator.uniqueness D I q V _ _
      (residueSections_local_formula D I q V) (Sec02ResidueLogarithmicSections.law D I q V h)
  refine ⟨b, ?_⟩
  rw [he]
  exact Subtype.ext hb

/-- The IV–1 restriction is uniquely determined by Definition 4.5 and the
inclusion of ordinary forms into logarithmic forms on the stratum. -/
theorem existsUnique (r : logarithmicDeRham D ⟶ residueTarget D I) (hr : ResidueChainLaw D I r) :
    ∃! s : (logWeightSubcomplex D I.card : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I,
      s ≫ ordinaryResidueInclusion D I = (logWeightSubcomplex D I.card).arrow ≫ r :=
  Sec02OrdinaryResidueFactor.existsUnique_of_weight_term D I r
    (Sec02OrdinaryResidueSections.weightTermLift_of_sections D I r hr (ordinary_section D I))

#print axioms ordinary_section
#print axioms existsUnique

end CodexAIGC.Sec02RestrictedResidueProof
