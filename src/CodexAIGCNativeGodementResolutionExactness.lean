import CodexAIGCNativeGodementResolutionComplex
import CodexAIGCNativeKernelAugmentation

/-! The actual iterated-cokernel Godement resolution is exact
in positive degrees, and its actual augmentation is a quasi-isomorphism.
No exactness or quasi-isomorphism of that resolution is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u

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

variable (R : Type u) [Ring R] (X : TopCat.{u})

theorem resolution_positive_exact (A : SheafCategory R X) (n : ℕ) :
    ((resolutionFunctor R X).obj A).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  let B := (quotientIterFunctor R X (n+1)).obj A
  let S := augmentationQuotientEvaluatedShortComplex R X B
  have hS : S.ShortExact := augmentationQuotientEvaluatedShortComplex_shortExact R X B
  haveI : Epi ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A)) := by
    change Epi (((augmentationQuotientEvaluatedShortComplex R X
      ((quotientIterFunctor R X n).obj A))).g)
    exact (augmentationQuotientEvaluatedShortComplex_shortExact R X _).epi_g
  haveI : Mono ((augmentation R X).app ((quotientIterFunctor R X (n+2)).obj A)) :=
    augmentation_app_mono R X _
  dsimp only [HomologicalComplex.sc', shortComplexFunctor']
  simp only [resolutionFunctor_d]
  have he := exact_comp_epi_mono S hS.exact
    ((quotientProjection R X).app ((quotientIterFunctor R X n).obj A))
    ((augmentation R X).app ((quotientIterFunctor R X (n+2)).obj A))
  simpa [S, B, augmentationQuotientEvaluatedShortComplex,
    augmentationQuotientShortComplex, differential, degreeFunctor, quotientIterFunctor] using he
lemma augmentation_differential_zero (A : SheafCategory R X) :
    (augmentation R X).app A ≫ ((resolutionFunctor R X).obj A).d 0 1 = 0 := by
  change (augmentation R X).app A ≫ ((quotientProjection R X).app A ≫
    (augmentation R X).app ((quotientFunctor R X).obj A)) = 0
  rw [← Category.assoc]
  have hz := NatTrans.congr_app (cokernel.condition (augmentation R X)) A
  change (augmentation R X).app A ≫ (quotientProjection R X).app A = 0 at hz
  rw [hz, zero_comp]

def augmentation_kernel (A : SheafCategory R X) :
    IsLimit (KernelFork.ofι ((augmentation R X).app A)
      (augmentation_differential_zero R X A)) := by
  let S := augmentationQuotientEvaluatedShortComplex R X A
  let hS := augmentationQuotientEvaluatedShortComplex_shortExact R X A
  let hk := hS.fIsKernel
  letI : Mono ((augmentation R X).app ((quotientFunctor R X).obj A)) :=
    augmentation_app_mono R X _
  have zero_quotient {T : SheafCategory R X}
      (k : T ⟶ (degreeZeroFunctor R X).obj A)
      (h : k ≫ ((resolutionFunctor R X).obj A).d 0 1 = 0) :
      k ≫ (quotientProjection R X).app A = 0 := by
    apply (cancel_mono ((augmentation R X).app ((quotientFunctor R X).obj A))).mp
    rw [resolutionFunctor_d] at h
    simpa only [differential, quotientIterFunctor, Functor.comp_obj, Functor.id_obj, Category.assoc, zero_comp] using h
  exact KernelFork.IsLimit.ofι' _ _ (fun k h =>
    ⟨hk.lift (KernelFork.ofι k (zero_quotient k h)),
      Fork.IsLimit.lift_ι hk⟩)

theorem resolutionAugmentation_quasiIso (A : SheafCategory R X) :
    QuasiIso (resolutionAugmentation R X A) := by
  exact NativeModuleSheaves.nativeKernelAugmentation_quasiIso
    ((resolutionFunctor R X).obj A) ((augmentation R X).app A)
    (augmentation_differential_zero R X A) (augmentation_kernel R X A)
    (resolution_positive_exact R X A)

end CodexAIGC.MixedHodge.NativeGodement
