import CodexAIGCPetersSteenbrinkCh02QuotientForms
import CodexAIGCPetersSteenbrinkCh02DeRhamDegeneration
import CodexAIGCPetersSteenbrinkCh04ConstantSheafMaps
import CodexAIGCPetersSteenbrinkCh04ScalarBetti

/-! The actual Hodge filtration and comparison in the proof of 2.43. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Ch04 NativeModuleSheaves NativeSheafFilteredComplexData

variable {X : VManifold} (S : VRegularLocus X)

def VRegularLocus.reflexiveDeRhamPlus : CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨S.reflexiveDeRham.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- The degree-zero map is the actual inclusion of constant functions
into holomorphic functions on the regular locus. -/
def VRegularLocus.constantAugmentation : constantPlus ℂ X.space ⟶ S.reflexiveDeRhamPlus :=
  ObjectProperty.homMk (HomologicalComplex.mkHomFromSingle
    (constantDirectImageUnit ℂ S.inclusion ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) S.inclusion).map (holomorphicConstantZero S.manifold) ≫
      (S.reflexiveDeRham.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv) (by sorry))

theorem VRegularLocus.constantAugmentation_quasiIso : QuasiIso S.constantAugmentation.hom := by
  sorry

private def reflexiveTruncation (p : ℤ) : Subobject S.reflexiveDeRhamPlus.obj :=
  Classical.choose (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
    S.reflexiveDeRhamPlus.obj p)

def VRegularLocus.filteredReflexiveDeRham : SingleFilteredSheafComplex (X := X.space) where
  source := S.reflexiveDeRhamPlus
  hodge := {
    step := reflexiveTruncation S
    antitone := by
      intro p q hpq
      exact CodexAIGC.SubcomplexOfDegreeSubobjects.stupid_antitone p q hpq
        (reflexiveTruncation S p) (reflexiveTruncation S q)
        (Classical.choose_spec (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
          S.reflexiveDeRhamPlus.obj p))
        (Classical.choose_spec (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
          S.reflexiveDeRhamPlus.obj q))
    degree_lower := fun n => ⟨n,
      (Classical.choose_spec (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
        S.reflexiveDeRhamPlus.obj n) n).1 le_rfl⟩
    degree_upper := fun n => ⟨n+1,
      (Classical.choose_spec (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
        S.reflexiveDeRhamPlus.obj (n+1)) n).2 (by omega)⟩ }

/-- The map in the comparison is the actual unit on rational
constants followed by the augmentation of the reflexive forms. -/
def VRegularLocus.bettiReflexiveComparison (n : ℤ) :
    (ℂ ⊗[ℚ] ordinaryCohomology ℚ X.space n) →ₗ[ℂ]
      hypercohomology ℂ X.space S.reflexiveDeRhamPlus n := by
  let Γ := (CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)).Q ⋙
    nativeHypercohomologyFunctor ℂ X.space n
  exact (Γ.map S.constantAugmentation).hom.comp (ordinaryComplexification X.space n)

/-- For a compact almost Kähler V-manifold the actual stupid-reflexive
de Rham filtration gives the weight-n Hodge structure on Betti cohomology. -/
theorem theorem_2_43_filtration (X : VManifold) [CompactSpace X.space]
    (_ : AlmostKahlerVManifold X) (S : VRegularLocus X) (n : ℤ) :
    (let C := S.filteredReflexiveDeRham.godementNative.toBifiltered.filtrationAsWeight
     ∀ r : ℕ, 1 ≤ r → ∀ p j : ℤ, C.spectralDifferential r (-p) j = 0) ∧
    ∃ h : Module.Finite ℚ (ordinaryCohomology ℚ X.space n),
      letI := h
      ∃ H : PureHodgeStructure (ordinaryCohomology ℚ X.space n) n,
        Function.Bijective (S.bettiReflexiveComparison n) ∧
          ∀ p : ℤ, (H.hodge.step p).map (S.bettiReflexiveComparison n) =
            (S.filteredReflexiveDeRham.hypercohomologyHodge n).step p := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
