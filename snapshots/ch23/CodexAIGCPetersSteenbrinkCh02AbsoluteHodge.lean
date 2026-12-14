import CodexAIGCPetersSteenbrinkCh02AlgebraicAnalyticForms
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCRationalTateTensorFunctor
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Remarks 2.36–2.37. The algebraic-to-Betti comparison is obtained from
the map on algebraic de Rham generators after resolving the analytic target. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry HomologicalComplex
open Ch04 NativeModuleSheaves NativeSheafCoefficients

namespace EmbeddedAnalytification

variable {k : Type} [Field k] {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of k)}
    {σ : k →+* ℂ} (A : EmbeddedAnalytification s σ)

private abbrev Z := (S : TopCat)

private def directImage : ModuleSheaf ℂ A.X.space ⥤ ModuleSheaf k (Z (S := S)) :=
  restrict A.X.space σ ⋙ TopCat.Sheaf.pushforward (ModuleCat k) A.zariskiMap

private instance : (A.directImage).IsRightAdjoint := by
  dsimp only [directImage]
  let F := TopCat.Sheaf.pushforward (ModuleCat k) A.zariskiMap
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) A.zariskiMap).isRightAdjoint
  change (restrict A.X.space σ ⋙ F).IsRightAdjoint
  infer_instance

private abbrev analyticResolution := nativePlusInjectiveComplex ℂ A.X.space (holomorphicDeRhamPlus A.X)

private def resolutionAugmentation : holomorphicDeRham A.X ⟶ A.analyticResolution := by
  let C := holomorphicDeRhamPlus A.X
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound ℂ A.X.space C) := Classical.choose_spec C.property
  exact nativeComplexInjectiveReplacementι ℂ A.X.space C.obj (nativePlusLowerBound ℂ A.X.space C)

private def pushedAnalyticResolution : CochainComplex.Plus (ModuleSheaf k (Z (S := S))) :=
  ⟨(A.directImage.mapHomologicalComplex (.up ℤ)).obj A.analyticResolution, by sorry⟩

private theorem pushedAnalyticResolution_isKInjective : A.pushedAnalyticResolution.obj.IsKInjective := by
  sorry

private def extensionComparison :
    A.analyticDirectImageNat.extend ComplexShape.embeddingUpNat ≅
      (A.directImage.mapHomologicalComplex (.up ℤ)).obj (holomorphicDeRham A.X) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => by
    by_cases h : 0 ≤ n
    · let j := n.toNat
      have hj : ComplexShape.embeddingUpNat.f j = n := Int.toNat_of_nonneg h
      exact (A.analyticDirectImageNat.extendXIso _ hj) ≪≫
        A.directImage.mapIso ((holomorphicDeRhamNat A.X).extendXIso _ hj).symm
    · exact IsZero.iso (by sorry) (by sorry)) (by sorry)

/-- The map to the pushed injective resolution uses the normalized map
of complexes and the canonical injective augmentation. -/
def mapToPushedResolution : schemeDeRham k s ⟶ A.pushedAnalyticResolution :=
  ObjectProperty.homMk
    (HomologicalComplex.extendMap A.algebraicAnalyticMap ComplexShape.embeddingUpNat ≫
      A.extensionComparison.hom ≫
      (A.directImage.mapHomologicalComplex (.up ℤ)).map A.resolutionAugmentation)

private def directImageSectionsIso :
    A.directImage ⋙ nativeGlobalSections k (Z (S := S)) ≅
      nativeGlobalSections ℂ A.X.space ⋙ ModuleCat.restrictScalars σ :=
  NatIso.ofComponents (fun F =>
    (globalSectionsWholeIso (Z (S := S)) k).app _ ≪≫
      eqToIso (by
        change ((restrict A.X.space σ).obj F).obj.obj (op ((Opens.map A.zariskiMap).obj ⊤)) =
          (ModuleCat.restrictScalars σ).obj (F.obj.obj (op ⊤))
        congr 2) ≪≫
      (ModuleCat.restrictScalars σ).mapIso ((globalSectionsWholeIso A.X.space ℂ).symm.app F))
    (by sorry)

private def pushedSectionsIso :
    ((nativeGlobalSections k (Z (S := S))).mapHomologicalComplex (.up ℤ)).obj A.pushedAnalyticResolution.obj ≅
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj
        (((nativeGlobalSections ℂ A.X.space).mapHomologicalComplex (.up ℤ)).obj A.analyticResolution) :=
  (NatIso.mapHomologicalComplex A.directImageSectionsIso (.up ℤ)).app A.analyticResolution

/-- The comparison after deriving sections and adjoining the complex
scalars through the specified embedding. -/
def algebraicDeRhamToBetti (n : ℤ) :
    (ModuleCat.extendScalars σ).obj (algebraicDeRhamCohomology k s n) ⟶
      ordinaryCohomology ℂ A.X.space n := by
  letI := A.pushedAnalyticResolution_isKInjective
  let T := ModuleCat.restrictScalars σ
  letI : T.PreservesHomology := by sorry
  let H := (CochainComplex.Plus.quasiIso (ModuleSheaf k (Z (S := S)))).Q ⋙
    nativeHypercohomologyFunctor k (Z (S := S)) n
  let e := nativeHypercohomologyAnyReplacementIso k (Z (S := S)) A.pushedAnalyticResolution
      A.pushedAnalyticResolution.obj (𝟙 _) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (.up ℤ) n).mapIso A.pushedSectionsIso ≪≫
    mappedCohomologyIso T _ n ≪≫
    T.mapIso (nativeHypercohomologyComputedIso ℂ A.X.space (holomorphicDeRhamPlus A.X) n).symm ≪≫
    T.mapIso (complexBettiToDeRham A.X n).symm
  exact ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _).symm
    (H.map A.mapToPushedResolution ≫ e.hom)

/-- The comparison of 2.36 is the map induced by the analytic realization
of the algebraic de Rham complex. -/
theorem remark_2_36_comparison (n : ℤ) : IsIso (A.algebraicDeRhamToBetti n) := by
  sorry

end EmbeddedAnalytification

section AbsoluteHodge

variable {k : Type} [Field k] [CharZero k] {S : Scheme.{0}}
variable (s : S ⟶ Spec (CommRingCat.of k))

/-- A geometric model for 2.37, with all complex realizations taken
from the smooth separated finite-type ground-field scheme. -/
structure AbsoluteHodgeVariety where
  transcendenceDegree_finite : Algebra.trdeg ℚ k < Cardinal.aleph0
  smooth : Smooth s
  finiteType : LocallyOfFiniteType s
  separated : IsSeparated s
  complexModels : ∀ σ : k →+* ℂ, EmbeddedAnalytification s σ

/-- The Tate-twisted de Rham carrier (H^{2d}_{\rm DR}(X/k)(d)). -/
abbrev AbsoluteHodgeCarrier (d : ℕ) :=
  (RationalTateTensor.moduleFunctor k d).obj (algebraicDeRhamCohomology k s (2*(d : ℤ)))

/-- The image in complex Betti cohomology uses the literal Tate period. -/
def bettiImageOfTateClass {σ : k →+* ℂ} (A : EmbeddedAnalytification s σ) (d : ℕ)
    (b : AbsoluteHodgeCarrier s d) : ordinaryCohomology ℂ A.X.space (2*(d : ℤ)) :=
  let n : ℤ := 2*(d : ℤ)
  let V := algebraicDeRhamCohomology k s n
  let b₀ := RationalTateTensor.basisEquiv k d V b
  TateComplexLattice.period d •
    (A.algebraicDeRhamToBetti n) (((ModuleCat.extendRestrictScalarsAdj σ).unit.app V) b₀)

/-- A rational image is the image of rational Betti cohomology equipped
with the same Tate period. -/
def IsTateRationalBetti {σ : k →+* ℂ} (A : EmbeddedAnalytification s σ) (d : ℕ)
    (c : ordinaryCohomology ℂ A.X.space (2*(d : ℤ))) : Prop :=
  ∃ a : ordinaryCohomology ℚ A.X.space (2*(d : ℤ)),
    TateComplexLattice.period d • (ordinaryComplexification A.X.space _ (1 ⊗ₜ[ℚ] a)) = c

/-- Definition 2.37. Rationality is tested at every embedding of k in C. -/
def IsAbsoluteHodgeClass (X : AbsoluteHodgeVariety s) (d : ℕ)
    (b : AbsoluteHodgeCarrier s d) : Prop :=
  ∀ σ : k →+* ℂ,
    IsTateRationalBetti s (X.complexModels σ) d (bettiImageOfTateClass s (X.complexModels σ) d b)

/-- The one-embedding clause following Definition 2.37. -/
def IsHodgeClassAtEmbedding (X : AbsoluteHodgeVariety s) (σ : k →+* ℂ) (d : ℕ)
    (b : AbsoluteHodgeCarrier s d) : Prop :=
  IsTateRationalBetti s (X.complexModels σ) d (bettiImageOfTateClass s (X.complexModels σ) d b)

end AbsoluteHodge
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
