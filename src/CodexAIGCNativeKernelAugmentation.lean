import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-! A genuine kernel augmentation into a
positive-degree exact cochain complex is a quasi-isomorphism. The inputs
are a kernel universal property and exactness, not a quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
variable {C : Type*} [Category* C] [Abelian C]

def nativeKernelAugmentation (K : CochainComplex C ℕ) {A : C}
    (ι : A ⟶ K.X 0) (hι : ι ≫ K.d 0 1 = 0) :
    (CochainComplex.single₀ C).obj A ⟶ K :=
  (CochainComplex.fromSingle₀Equiv K A).symm ⟨ι, hι⟩

lemma nativeKernelAugmentation_zero (K : CochainComplex C ℕ) {A : C}
    (ι : A ⟶ K.X 0) (hι : ι ≫ K.d 0 1 = 0) :
    (nativeKernelAugmentation K ι hι).f 0 = ι :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero ι hι

lemma nativeKernelAugmentation_quasiIso (K : CochainComplex C ℕ) {A : C}
    (ι : A ⟶ K.X 0) (hι : ι ≫ K.d 0 1 = 0)
    (hkernel : IsLimit (KernelFork.ofι ι hι))
    (hexact : ∀ n : ℕ, K.ExactAt (n + 1)) :
    QuasiIso (nativeKernelAugmentation K ι hι) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [quasiIsoAt_iff' _ 0 0 1 (by simp) (by simp)]
    apply (ShortComplex.quasiIso_iff_of_zeros _ (by simp) (by simp) (by simp)).mpr
    dsimp only [shortComplexFunctor, shortComplexFunctor']
    constructor
    · have he : (ShortComplex.mk ι (K.d 0 1) hι).Exact :=
        ShortComplex.exact_of_f_is_kernel _ hkernel
      simpa only [nativeKernelAugmentation_zero] using he
    · have hm : Mono ι := mono_of_isLimit_fork hkernel
      simpa only [nativeKernelAugmentation_zero] using hm
  | succ n =>
    exact (quasiIsoAt_iff_exactAt _ (n + 1)
      (CochainComplex.exactAt_succ_single_obj A n)).mpr (hexact n)

end CodexAIGC.MixedHodge.NativeModuleSheaves
