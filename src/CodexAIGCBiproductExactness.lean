import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.BiproductExactness
variable {A : Type*} [Category A] [Abelian A]

theorem zero (S T : ShortComplex A) :
    biprod.map S.f T.f ≫ biprod.map S.g T.g = 0 := by
  apply biprod.hom_ext
  · calc
      _ = biprod.fst ≫ (S.f ≫ S.g) := by
        simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc]
      _ = _ := by rw [S.zero,Limits.comp_zero,Limits.zero_comp]
  · calc
      _ = biprod.snd ≫ (T.f ≫ T.g) := by
        simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc]
      _ = _ := by rw [T.zero,Limits.comp_zero,Limits.zero_comp]

theorem exact (S T : ShortComplex A) (hS : S.ShortExact) (hT : T.ShortExact) :
    (ShortComplex.mk (biprod.map S.f T.f) (biprod.map S.g T.g) (zero S T)).Exact := by
  letI : Mono S.f := hS.mono_f
  letI : Mono T.f := hT.mono_f
  apply ShortComplex.exact_of_f_is_kernel
  apply KernelFork.IsLimit.ofι'
  intro Z u hu
  have huS : (u ≫ biprod.fst) ≫ S.g = 0 := by
    calc
      _ = u ≫ biprod.map S.g T.g ≫ biprod.fst := by simp only [biprod.map_fst,Category.assoc]
      _ = 0 := by rw [← Category.assoc,hu,Limits.zero_comp]
  have huT : (u ≫ biprod.snd) ≫ T.g = 0 := by
    calc
      _ = u ≫ biprod.map S.g T.g ≫ biprod.snd := by simp only [biprod.map_snd,Category.assoc]
      _ = 0 := by rw [← Category.assoc,hu,Limits.zero_comp]
  let vS := hS.fIsKernel.lift (KernelFork.ofι (u ≫ biprod.fst) huS)
  let vT := hT.fIsKernel.lift (KernelFork.ofι (u ≫ biprod.snd) huT)
  have hvS : vS ≫ S.f = u ≫ biprod.fst := hS.fIsKernel.fac _ WalkingParallelPair.zero
  have hvT : vT ≫ T.f = u ≫ biprod.snd := hT.fIsKernel.fac _ WalkingParallelPair.zero
  refine ⟨biprod.lift vS vT,?_⟩
  apply biprod.hom_ext
  · simpa only [Category.assoc,biprod.map_fst,biprod.lift_fst_assoc] using hvS
  · simpa only [Category.assoc,biprod.map_snd,biprod.lift_snd_assoc] using hvT

end CodexAIGC.BiproductExactness
