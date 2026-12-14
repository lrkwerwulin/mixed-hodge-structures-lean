import CodexAIGCGeneralHodgeComplexMorphisms
import CodexAIGCComparisonDiagramComposition

/-! Actual identity and composition retain the comparison-diagram data.
Prepared source: not yet compiled. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace NativeFilteredCochain.Hom
variable {K : Type*} [Field K] {C D E : NativeFilteredCochain K}
def id (C : NativeFilteredCochain K) : NativeFilteredCochain.Hom C C where
  chain := 𝟙 C.complex
  preserves := by intro n p; simp

def comp (f : NativeFilteredCochain.Hom C D) (g : NativeFilteredCochain.Hom D E) :
    NativeFilteredCochain.Hom C E where
  chain := f.chain ≫ g.chain
  preserves := by
    intro n p
    rintro z ⟨x,hx,rfl⟩
    exact g.preserves n p ⟨(f.chain.f n).hom x,f.preserves n p ⟨x,hx,rfl⟩,rfl⟩

@[ext] theorem ext {f g : NativeFilteredCochain.Hom C D} (h : f.chain=g.chain) : f=g := by
  cases f
  cases g
  cases h
  rfl
end NativeFilteredCochain.Hom
namespace GeneralCoefficientHodgeComplex.Hom
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {m : ℤ} {H G J : GeneralCoefficientHodgeComplex R m}
def id (H : GeneralCoefficientHodgeComplex R m) : Hom H H where
  source := 𝟙 H.source
  native := NativeFilteredCochain.Hom.id H.native
  comparison := Comparison.PseudoMorphism.Hom.id H.comparison
  comparison_source := rfl
  comparison_target := by
    change 𝟙 ((restrictBoundedCochain (algebraMap R ℂ)).obj H.native.toBounded) =
      (restrictBoundedCochain (algebraMap R ℂ)).map (𝟙 H.native.toBounded)
    exact ((restrictBoundedCochain (algebraMap R ℂ)).map_id _).symm

def comp (f : Hom H G) (g : Hom G J) : Hom H J where
  source := f.source ≫ g.source
  native := f.native.comp g.native
  comparison := f.comparison.comp g.comparison
  comparison_source := by simp only [Comparison.PseudoMorphism.Hom.comp_source,
    f.comparison_source,g.comparison_source]
  comparison_target := by
    simp only [Comparison.PseudoMorphism.Hom.comp_target,f.comparison_target,g.comparison_target]
    exact ((restrictBoundedCochain (algebraMap R ℂ)).map_comp _ _).symm
end GeneralCoefficientHodgeComplex.Hom
end CodexAIGC.MixedHodge