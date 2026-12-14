import CodexAIGCNativeFlasqueGodementQuotients
import CodexAIGCNativeGodementSectionsComputation
import CodexAIGCNativeGodementResolutionExactness
import CodexAIGCNativeObjectAcyclicDimensionShift

/-! Actual flasque sheaf acyclicity from the genuine Godement resolution:
proved quotient flasqueness gives actual Gamma projection epimorphisms;
actual short exactness proves positive resolution exactness; the existing
Godement-derived computation then proves positive derived Gamma vanishes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open NativeGodement
variable {M : Type} [TopologicalSpace M]
local instance : (nativeGlobalSections ℝ (TopCat.of M)).IsRightAdjoint := by
  dsimp only [nativeGlobalSections]
  infer_instance
local instance : (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  infer_instance

private lemma exact_comp_epi_mono {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex C) (hS : S.Exact) {A B : C}
    (f : A ⟶ S.X₁) [Epi f] (g : S.X₃ ⟶ B) [Mono g] :
    (ShortComplex.mk (f ≫ S.f) (S.g ≫ g) (by simp [Category.assoc])).Exact := by
  let P := ShortComplex.mk (f ≫ S.f) S.g (by simp [Category.assoc])
  let a : P ⟶ S :=
    { τ₁ := f, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
      comm₁₂ := by simp [P], comm₂₃ := by simp [P] }
  haveI : Epi a.τ₁ := by change Epi f; infer_instance
  haveI : IsIso a.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  haveI : Mono a.τ₃ := by change Mono (𝟙 S.X₃); infer_instance
  have hP : P.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr hS
  let b : P ⟶ ShortComplex.mk (f ≫ S.f) (S.g ≫ g)
      (by simp [Category.assoc]) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := g,
      comm₁₂ := by simp [P], comm₂₃ := by simp [P] }
  haveI : Epi b.τ₁ := by change Epi (𝟙 A); infer_instance
  haveI : IsIso b.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  haveI : Mono b.τ₃ := by change Mono g; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp hP

lemma nativeFlasqueGodementSections_positive_exact
    (A : ModuleSheaf ℝ (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] (n : ℕ) :
    (nativeGodementSectionsComplex ℝ (TopCat.of M) A).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  let Γ := nativeGlobalSections ℝ (TopCat.of M)
  letI : Γ.PreservesZeroMorphisms := by
    change (nativeGlobalSections ℝ (TopCat.of M)).PreservesZeroMorphisms
    infer_instance
  letI : Γ.IsRightAdjoint := by
    change (nativeGlobalSections ℝ (TopCat.of M)).IsRightAdjoint
    infer_instance
  let B := (quotientIterFunctor ℝ (TopCat.of M) (n+1)).obj A
  let S := augmentationQuotientEvaluatedShortComplex ℝ (TopCat.of M) B
  letI : TopCat.Sheaf.IsFlasque B := realGodementQuotientIter_isFlasque A (n+1)
  letI : TopCat.Sheaf.IsFlasque S.X₁ := by
    change TopCat.Sheaf.IsFlasque B
    infer_instance
  have hS : (S.map Γ).ShortExact := nativeFlasqueGlobalSections_shortExact S
    (augmentationQuotientEvaluatedShortComplex_shortExact ℝ (TopCat.of M) B)
  letI : TopCat.Sheaf.IsFlasque
      ((quotientIterFunctor ℝ (TopCat.of M) n).obj A) :=
    realGodementQuotientIter_isFlasque A n
  letI : Epi (Γ.map ((quotientProjection ℝ (TopCat.of M)).app
      ((quotientIterFunctor ℝ (TopCat.of M) n).obj A))) :=
    realGodementQuotientProjection_globalSections_epi _
  letI : Mono (Γ.map ((augmentation ℝ (TopCat.of M)).app
      ((quotientIterFunctor ℝ (TopCat.of M) (n+2)).obj A))) := by
    letI := augmentation_app_mono ℝ (TopCat.of M)
      ((quotientIterFunctor ℝ (TopCat.of M) (n+2)).obj A)
    infer_instance
  have he := exact_comp_epi_mono (S.map Γ) hS.exact
    (Γ.map ((quotientProjection ℝ (TopCat.of M)).app
      ((quotientIterFunctor ℝ (TopCat.of M) n).obj A)))
    (Γ.map ((augmentation ℝ (TopCat.of M)).app
      ((quotientIterFunctor ℝ (TopCat.of M) (n+2)).obj A)))
  dsimp only [HomologicalComplex.sc',shortComplexFunctor']
  simp only [nativeGodementSectionsComplex,Functor.mapHomologicalComplex_obj_d,
    resolutionFunctor_d]
  simpa [Γ,S,B,
    augmentationQuotientEvaluatedShortComplex,augmentationQuotientShortComplex,
    differential,degreeFunctor,quotientIterFunctor] using he

lemma nativeFlasqueSheaf_globalSectionsAcyclic
    (A : ModuleSheaf ℝ (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] :
    NativeGlobalSectionsAcyclic ℝ (TopCat.of M) A := by
  intro n
  have hz : IsZero ((nativeGodementSectionsComplex ℝ (TopCat.of M) A).homology (n+1)) :=
    (exactAt_iff_isZero_homology _ _).mp (nativeFlasqueGodementSections_positive_exact A n)
  exact hz.of_iso (nativeGodementSectionsComputedIso ℝ (TopCat.of M) A (n+1))

lemma nativeFlasqueSheaf_positiveDerived_isZero
    (A : ModuleSheaf ℝ (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] (n : ℕ) :
    IsZero ((nativeDerivedGlobalSections ℝ (TopCat.of M) (n+1)).obj A) :=
  nativeFlasqueSheaf_globalSectionsAcyclic A n

end CodexAIGC.MixedHodge.NativeModuleSheaves
