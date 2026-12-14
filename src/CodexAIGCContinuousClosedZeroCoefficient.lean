import CodexAIGCContinuousCochainSheafAugmentation

/-! A closed degree-zero continuous cochain is locally the actual constant
cochain for a uniquely determined coefficient, with no kernel description
supplied as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

lemma continuousConstantZeroCochain_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (r : R) :
    (((continuousCochainFunctor R).map f.op).f 0) (continuousConstantZeroCochain R Y r) =
      continuousConstantZeroCochain R X r := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun z => r • z)
    (ConcreteCategory.congr_hom (continuousChainAugmentation_naturality R f) x)

lemma continuousConstantMap_zero_cochain {X Y : TopCat.{0}} (y : Y)
    (φ : ((continuousCochainFunctor R).obj (op Y)).X 0) :
    ∃ r : R, (((continuousCochainFunctor R).map
      (TopCat.ofHom (ContinuousMap.const X y)).op).f 0) φ =
        continuousConstantZeroCochain R X r := by
  let p : X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let q : TopCat.of PUnit ⟶ Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  let ψ := (((continuousCochainFunctor R).map q.op).f 0) φ
  refine ⟨pointZeroCochainEvaluation R ψ,?_⟩
  change (((continuousCochainFunctor R).map (p ≫ q).op).f 0) φ = _
  have hc : (continuousCochainFunctor R).map (p ≫ q).op =
      (continuousCochainFunctor R).map q.op ≫ (continuousCochainFunctor R).map p.op :=
    (continuousCochainFunctor R).map_comp q.op p.op
  rw [hc,HomologicalComplex.comp_f]
  change (((continuousCochainFunctor R).map p.op).f 0) ψ = _
  rw [←pointZeroCochain_constant_evaluation R ψ,continuousConstantZeroCochain_pullback]
  rw [pointZeroCochainEvaluation_constant]

lemma locallyContractible_closed_zero_cochain_coefficient
    {M : Type} [TopologicalSpace M] (hLC : LocallyContractibleSpace M)
    (U : Opens M) (x : M) (hx : x ∈ U)
    (φ : ((continuousOpenCochainPresheaf R M).obj (op U)).X 0)
    (hφ : (((continuousOpenCochainPresheaf R M).obj (op U)).d 0 1) φ = 0) :
    ∃ (V : Opens M) (hVU : V ≤ U), x ∈ V ∧ ∃ r : R,
      (((continuousOpenCochainPresheaf R M).map (homOfLE hVU).op).f 0) φ =
        continuousConstantZeroCochain R (TopCat.of V) r := by
  obtain ⟨V,hVU,hxV,y,he⟩ :=
    locallyContractible_closed_zero_cochain_locally_constant R hLC U x hx φ hφ
  obtain ⟨r,hr⟩ := continuousConstantMap_zero_cochain R (X := TopCat.of V) y φ
  exact ⟨V,hVU,hxV,r,he.trans hr⟩
end CodexAIGC.MixedHodge.ContinuousSingular
