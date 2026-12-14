import CodexAIGCGodementOpenSectionEpis
import CodexAIGCGodementDirectImageDegreeOne
import CodexAIGCNativeGodementQuotientExactness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementDirectImageSnake

open CategoryTheory CategoryTheory.Limits
  MixedHodge.NativeGodement MixedHodge.NativeModuleSheaves

variable (R : Type) [CommRing R] {X Y : TopCat} (j : X ⟶ Y)

local notation "P" => TopCat.Sheaf.pushforward (ModuleCat R) j

private theorem pushed_augmentation_quotient_zero (A : SheafCategory R X) :
    (P).map ((augmentation R X).app A) ≫ (P).map ((quotientProjection R X).app A) = 0 := by
  rw [← (P).map_comp, show (augmentation R X).app A ≫ (quotientProjection R X).app A = 0
    from NatTrans.congr_app (cokernel.condition (augmentation R X)) A, (P).map_zero]

private def quotientKernel (A : SheafCategory R X)
    [PreservesFiniteLimits P] :
    IsLimit (KernelFork.ofι ((P).map ((augmentation R X).app A))
      (pushed_augmentation_quotient_zero R j A)) := by
  let S := augmentationQuotientEvaluatedShortComplex R X A
  have hS := augmentationQuotientEvaluatedShortComplex_shortExact R X A
  letI : Mono S.f := hS.mono_f
  exact KernelFork.mapIsLimit (c := KernelFork.ofι S.f S.zero) hS.exact.fIsKernel P

/-- Pushing forward the Godement augmentation gives the snake diagram for
the first higher direct image of a short exact sequence. -/
def input (S : ShortComplex (SheafCategory R X)) (hS : S.ShortExact) :
    ShortComplex.SnakeInput (SheafCategory R Y) := by
  let G := degreeZeroFunctor R X
  let Q := quotientFunctor R X
  letI : (P).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) j).isRightAdjoint
  letI : (G ⋙ P).PreservesHomology := GodementOpenSectionEpis.pushforward_preservesHomology R j
  letI : PreservesFiniteColimits (G ⋙ P) :=
    (G ⋙ P).preservesFiniteColimits_of_preservesHomology
  letI : Epi S.g := hS.epi_g
  let a := S.mapNatTrans (Functor.whiskerRight (augmentation R X) P)
  let b := S.mapNatTrans (Functor.whiskerRight (quotientProjection R X) P)
  have hab : a ≫ b = 0 := by
    ext
    · exact pushed_augmentation_quotient_zero R j S.X₁
    · exact pushed_augmentation_quotient_zero R j S.X₂
    · exact pushed_augmentation_quotient_zero R j S.X₃
  have hker : IsLimit (KernelFork.ofι a hab) := by
    apply ShortComplex.isLimitOfIsLimitπ
    · exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι a hab) ShortComplex.π₁).symm
        (quotientKernel R j S.X₁)
    · exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι a hab) ShortComplex.π₂).symm
        (quotientKernel R j S.X₂)
    · exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι a hab) ShortComplex.π₃).symm
        (quotientKernel R j S.X₃)
  let SQ := S.map Q
  have hQ := quotient_map_shortExact R X S hS
  letI : Mono SQ.f := hQ.mono_f
  letI : Mono ((P).map SQ.f) := inferInstance
  refine { L₀ := S.map P, L₁ := S.map (G ⋙ P), L₂ := S.map (Q ⋙ P)
           L₃ := cokernel b, v₀₁ := a, v₁₂ := b, v₂₃ := cokernel.π b
           w₀₂ := hab, w₁₃ := cokernel.condition b,
           h₀ := hker, h₃ := cokernelIsCokernel b,
           L₁_exact := hS.exact.map (G ⋙ P), epi_L₁_g := preserves_epi_of_preservesColimit (G ⋙ P) S.g,
           L₂_exact := ?_, mono_L₂_f := inferInstanceAs (Mono ((P).map SQ.f)) }
  apply ShortComplex.exact_of_f_is_kernel
  exact KernelFork.mapIsLimit (c := KernelFork.ofι SQ.f SQ.zero) hQ.exact.fIsKernel P

#print axioms input

end CodexAIGC.GodementDirectImageSnake
