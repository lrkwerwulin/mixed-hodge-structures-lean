import CodexAIGCContinuousConstantStalkKernel
import CodexAIGCNativeKernelAugmentation
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Constant-germ augmentation of the actual continuous singular stalk
complex. Kernel and positive exactness are derived from local contractibility. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

abbrev continuousCochainStalkComplex (x : M) : CochainComplex (ModuleCat.{0} R) ℕ :=
  ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).mapHomologicalComplex
    (.up ℕ)).obj (continuousCochainPresheafComplex R M)

lemma continuousConstantStalkMap_closed (x : M) :
    continuousConstantStalkMap R x ≫ (continuousCochainStalkComplex R x).d 0 1 = 0 := by
  change (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
      (continuousConstantPresheafAugmentation R) ≫
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
      (continuousCochainPresheafDifferential R 0) = 0
  rw [←Functor.map_comp,continuousConstantPresheafAugmentation_closed,Functor.map_zero]

lemma continuousCochainStalkComplex_positive_exact (hLC : LocallyContractibleSpace M)
    (x : M) (n : ℕ) : (continuousCochainStalkComplex R x).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro a ha
  exact continuousCochainStalk_closed_has_primitive R hLC n x a ha

lemma continuousConstantStalkMap_exact (hLC : LocallyContractibleSpace M) (x : M) :
    Function.Exact (continuousConstantStalkMap R x).hom
      ((continuousCochainStalkComplex R x).d 0 1).hom := by
  intro a
  constructor
  · exact continuousConstantStalkMap_range_kernel R hLC x a
  · rintro ⟨b,rfl⟩
    have h := ConcreteCategory.congr_hom (continuousConstantStalkMap_closed R x) b
    exact h

noncomputable def continuousConstantStalkKernel (hLC : LocallyContractibleSpace M) (x : M) :
    IsLimit (KernelFork.ofι (continuousConstantStalkMap R x)
      (continuousConstantStalkMap_closed R x)) :=
  ModuleCat.isLimitKernelFork _ _ (continuousConstantStalkMap_exact R hLC x)
    (continuousConstantStalkMap_injective R x)

def continuousConstantStalkAugmentation (x : M) :
    (CochainComplex.single₀ (ModuleCat.{0} R)).obj
      ((continuousConstantCoefficientPresheaf R (M := M)).stalk x) ⟶
        continuousCochainStalkComplex R x :=
  NativeModuleSheaves.nativeKernelAugmentation _ (continuousConstantStalkMap R x)
    (continuousConstantStalkMap_closed R x)

lemma continuousConstantStalkAugmentation_quasiIso (hLC : LocallyContractibleSpace M)
    (x : M) : QuasiIso (continuousConstantStalkAugmentation R x) :=
  NativeModuleSheaves.nativeKernelAugmentation_quasiIso _ _ _
    (continuousConstantStalkKernel R hLC x)
    (continuousCochainStalkComplex_positive_exact R hLC x)

end CodexAIGC.MixedHodge.ContinuousSingular

