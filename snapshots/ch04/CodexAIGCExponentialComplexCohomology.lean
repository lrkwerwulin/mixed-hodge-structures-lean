import CodexAIGCCh04DivisorialLogCore
import CodexAIGCGodementDirectImageDegreeZero
import CodexAIGCCanonicalTruncationComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.ExponentialComplexCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def modelNat : CochainComplex (ModuleSheaf ℤ X.space) ℕ :=
  CochainComplex.of
    (fun n : ℕ => if n=0 then holomorphicIntegerSheaf X
      else if n=1 then groupCompletionSheaf (divisorialMonoidSheaf D) else
        (CategoryTheory.constantSheaf (Opens.grothendieckTopology X.space)
          (ModuleCat ℤ)).obj (ModuleCat.of ℤ (Fin 0 → ℤ)))
    (fun n => if h : n=0 then
      eqToHom (by subst n; simp) ≫ exponentialSheaf D ≫ eqToHom (by subst n; simp)
      else 0) (by
        intro n
        have hn : n+1 ≠ 0 := by omega
        simp only [dif_neg hn, comp_zero])

private theorem model_eq : exponentialComplex D = (modelNat D).extend ComplexShape.embeddingUpNat := rfl

private def zeroTerm : (modelNat D).X 0 ≅ holomorphicIntegerSheaf X :=
  eqToIso (by rfl)

private def oneTerm : (modelNat D).X 1 ≅ groupCompletionSheaf (divisorialMonoidSheaf D) :=
  eqToIso (by rfl)

private theorem differential :
    (modelNat D).d 0 1 ≫ (oneTerm D).hom = (zeroTerm D).hom ≫ exponentialSheaf D := by
  simp [modelNat, CochainComplex.of.d, zeroTerm, oneTerm]

private theorem extended_high_isZero (q : ℤ) (hq : 1 < q) :
    IsZero ((exponentialComplex D).X q) := by
  let F := CategoryTheory.constantSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℤ)
  letI : F.IsLeftAdjoint :=
    (constantSheafAdj (Opens.grothendieckTopology X.space) (ModuleCat ℤ)
      (isTerminalTop : IsTerminal (⊤ : Opens X.space))).isLeftAdjoint
  have h := F.map_isZero (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Fin 0 → ℤ)))
  have hq0 : 0 ≤ q := by omega
  lift q to ℕ using hq0
  rw [model_eq D]
  have hn0 : q ≠ 0 := by omega
  have hn1 : q ≠ 1 := by omega
  have hn : IsZero ((modelNat D).X q) := by
    simpa [modelNat, CochainComplex.of_X, hn0, hn1] using h
  exact IsZero.of_iso hn ((modelNat D).extendXIso ComplexShape.embeddingUpNat (i := q) rfl)

/-- The cohomology sheaf in degree zero of the original exponential complex. -/
def degreeZero :
    (exponentialComplex D).homology 0 ≅ kernel (exponentialSheaf D) := by
  rw [model_eq D]
  let C := modelNat D
  exact C.extendHomologyIso ComplexShape.embeddingUpNat (show (0 : ℤ) = 0 from rfl) ≪≫
    (asIso (C.homologyπ 0)).symm ≪≫
    (C.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso (kernelIsKernel (C.d 0 1)) ≪≫
    kernel.mapIso (C.d 0 1) (exponentialSheaf D) (zeroTerm D) (oneTerm D) (differential D)

/-- The cohomology sheaf in degree one of the original exponential complex. -/
def degreeOne :
    (exponentialComplex D).homology 1 ≅ cokernel (exponentialSheaf D) := by
  rw [model_eq D]
  let C := modelNat D
  have hz : C.d 1 2 = 0 := by simp [C, modelNat, CochainComplex.of.d]
  exact C.extendHomologyIso ComplexShape.embeddingUpNat (show (1 : ℤ) = 1 from rfl) ≪≫
    C.isoHomologyι 1 2 (by simp) hz ≪≫
    (C.opcyclesIsCokernel 0 1 (by simp)).coconePointUniqueUpToIso (cokernelIsCokernel (C.d 0 1)) ≪≫
    cokernel.mapIso (C.d 0 1) (exponentialSheaf D) (zeroTerm D) (oneTerm D) (differential D)

private def truncatedIso (q : ℤ) (hq : q ≤ 1) :
    ((canonicalSubcomplex (godementDirectImageConstant ℤ D) 1 : Complex ℤ X.space)).homology q ≅
      (godementDirectImageConstant ℤ D).homology q := by
  let A := godementDirectImageConstant ℤ D
  let W := canonicalSubcomplex A 1
  have hW := Classical.choose_spec (exists_canonicalSubcomplex A 1)
  have hq' : QuasiIsoAt W.arrow q :=
    CanonicalTruncationComparison.canonical_quasiIsoAt A 1 W hW q hq
  letI : IsIso (homologyMap W.arrow q) := (quasiIsoAt_iff_isIso_homologyMap W.arrow q).mp hq'
  exact asIso (homologyMap W.arrow q)

/-- The degree-zero comparison uses the original exponential kernel and the
degree-zero Godement direct image, with no assumption on degree one. -/
theorem compare_zero :
    Nonempty ((exponentialComplex D).homology 0 ≅
      ((canonicalSubcomplex (godementDirectImageConstant ℤ D) 1 : Complex ℤ X.space)).homology 0) := by
  obtain ⟨e⟩ := exponential_kernel D
  obtain ⟨p⟩ := constant_directImage_open D
  exact ⟨degreeZero D ≪≫ e ≪≫ p ≪≫
    (GodementDirectImageDegreeZero.iso ℤ D.inclusion (constantSheaf ℤ (TopCat.of D.openComplement))).symm ≪≫
      (truncatedIso D 0 (by omega)).symm⟩

/-- All remaining comparison degrees, given the original degree-one calculation. -/
theorem compare
    (h₁ : Nonempty (divisorialCharacteristic D ≅ (godementDirectImageConstant ℤ D).homology 1))
    (q : ℤ) :
    Nonempty ((exponentialComplex D).homology q ≅
      ((canonicalSubcomplex (godementDirectImageConstant ℤ D) 1 : Complex ℤ X.space)).homology q) := by
  let A := godementDirectImageConstant ℤ D
  let W := canonicalSubcomplex A 1
  let K : Complex ℤ X.space := W
  let C := exponentialComplex D
  by_cases hq0 : q < 0
  · have hzC : IsZero (C.X q) := by
      change IsZero ((exponentialComplex D).X q)
      rw [model_eq D]
      exact (modelNat D).isZero_extend_X ComplexShape.embeddingUpNat q (by
        intro i h
        change (i : ℤ) = q at h
        omega)
    let F := TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion
    letI : F.IsRightAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℤ) D.inclusion).isRightAdjoint
    have hzA : IsZero (A.X q) := F.map_isZero
      ((godementConstantNat ℤ (TopCat.of D.openComplement)).isZero_extend_X
        ComplexShape.embeddingUpNat q (by intro i h; change (i : ℤ) = q at h; omega))
    have hzK : IsZero (K.X q) := IsZero.of_mono (W.arrow.f q) hzA
    exact ⟨((C.sc q).isZero_homology_of_isZero_X₂ hzC).iso
      ((K.sc q).isZero_homology_of_isZero_X₂ hzK)⟩
  · by_cases hq1 : 1 < q
    · have hzC : IsZero (C.homology q) :=
        (C.sc q).isZero_homology_of_isZero_X₂ (extended_high_isZero D q hq1)
      have hzK : IsZero (K.homology q) :=
        CanonicalTruncationComparison.canonical_high_homology_zero A 1 W
          (Classical.choose_spec (exists_canonicalSubcomplex A 1)) q hq1
      exact ⟨hzC.iso hzK⟩
    · have hq : q = 0 ∨ q = 1 := by omega
      rcases hq with rfl | rfl
      · exact compare_zero D
      · obtain ⟨e⟩ := exponential_cokernel D
        obtain ⟨b⟩ := h₁
        exact ⟨degreeOne D ≪≫ e ≪≫ b ≪≫ (truncatedIso D 1 le_rfl).symm⟩

#print axioms compare_zero
#print axioms compare

end CodexAIGC.ExponentialComplexCohomology
