import CodexAIGCRingContractibleContinuousCohomology

/-! Degree-zero continuous cohomology of a contractible space, via the
actual class of its constant cochain. This supplies the base of the
normal-torus calculation over the original coefficient ring. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.ContinuousSingular

variable (R : Type) [CommRing R]
variable (M : Type) [TopologicalSpace M]

theorem continuousConstantZeroCycles_injective [Nonempty M] :
    Function.Injective (continuousConstantZeroCycles R M) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let p : TopCat.of PUnit ⟶ TopCat.of M :=
    TopCat.ofHom (ContinuousMap.const PUnit x)
  intro r s h
  have h' : continuousConstantZeroCochain R (TopCat.of M) r =
      continuousConstantZeroCochain R (TopCat.of M) s := congrArg Subtype.val h
  have hp := congrArg
    (fun φ => (((continuousCochainFunctor R).map p.op).f 0) φ) h'
  simp only [continuousConstantZeroCochain_pullback] at hp
  have hev := congrArg (pointZeroCochainEvaluation R) hp
  simpa only [pointZeroCochainEvaluation_constant] using hev

/-- The element of the coefficient ring is sent to the class of the
corresponding constant cochain. -/
def contractible_continuousCohomologyZeroIso [ContractibleSpace M] :
    ModuleCat.of R R ≅ ((continuousCochainFunctor R).obj (op (TopCat.of M))).homology 0 := by
  let C := (continuousCochainFunctor R).obj (op (TopCat.of M))
  let S := C.sc' 0 0 1
  let e : C.sc 0 ≅ S := C.isoSc' 0 0 1 (by simp) (by simp)
  letI : Nonempty M := ⟨Classical.choose (id_nullhomotopic M)⟩
  let constant := LinearEquiv.ofBijective (continuousConstantZeroCycles R M)
    ⟨continuousConstantZeroCycles_injective R M, continuousConstantZeroCycles_surjective R M⟩
  exact constant.toModuleIso ≪≫ S.moduleCatCyclesIso.symm ≪≫
    (ShortComplex.cyclesMapIso e).symm ≪≫ C.isoHomologyπ 0 0 (by simp) (C.shape _ _ (by simp))

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.continuousConstantZeroCycles_injective
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.contractible_continuousCohomologyZeroIso
