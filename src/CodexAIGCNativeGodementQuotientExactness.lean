import CodexAIGCNativeGodementDegreeZeroExactness
import CodexAIGCNativeGodementQuotientFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-! Actual: the actual cokernel Godement quotient is exact.
The snake diagram consists of the actual augmentation, actual quotient
projection, and their genuine kernel/cokernel universal properties. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits ZeroObject
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def quotientSnakeInput (S : ShortComplex (SheafCategory R X)) (hS : S.ShortExact) :
    ShortComplex.SnakeInput (SheafCategory R X) := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  let a := S.mapNatTrans (augmentation R X)
  let b := S.mapNatTrans (quotientProjection R X)
  have hab : a ≫ b = 0 := by
    ext
    · exact NatTrans.congr_app (cokernel.condition (augmentation R X)) S.X₁
    · exact NatTrans.congr_app (cokernel.condition (augmentation R X)) S.X₂
    · exact NatTrans.congr_app (cokernel.condition (augmentation R X)) S.X₃
  haveI : Mono a := {
    right_cancellation := by
      intro T f g h
      ext
      · apply (cancel_mono ((augmentation R X).app S.X₁)).mp
        exact congrArg (fun k => k.τ₁) h
      · apply (cancel_mono ((augmentation R X).app S.X₂)).mp
        exact congrArg (fun k => k.τ₂) h
      · apply (cancel_mono ((augmentation R X).app S.X₃)).mp
        exact congrArg (fun k => k.τ₃) h
  }
  have hb : IsColimit (CokernelCofork.ofπ b hab) := by
    apply ShortComplex.isColimitOfIsColimitπ
    · refine (isColimitMapCoconeCoforkEquiv' ShortComplex.π₁ hab).symm ?_
      exact (augmentationQuotientEvaluatedShortComplex_shortExact R X S.X₁).gIsCokernel
    · refine (isColimitMapCoconeCoforkEquiv' ShortComplex.π₂ hab).symm ?_
      exact (augmentationQuotientEvaluatedShortComplex_shortExact R X S.X₂).gIsCokernel
    · refine (isColimitMapCoconeCoforkEquiv' ShortComplex.π₃ hab).symm ?_
      exact (augmentationQuotientEvaluatedShortComplex_shortExact R X S.X₃).gIsCokernel
  letI : PreservesFiniteLimits (degreeZeroFunctor R X) :=
    (degreeZeroFunctor R X).preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits (degreeZeroFunctor R X) :=
    (degreeZeroFunctor R X).preservesFiniteColimits_of_preservesHomology
  have hG := hS.map (degreeZeroFunctor R X)
  have hId := hS.map (𝟭 (SheafCategory R X))
  exact
    { L₀ := 0, L₁ := S.map (𝟭 _), L₂ := S.map (degreeZeroFunctor R X)
      L₃ := S.map (quotientFunctor R X)
      v₀₁ := 0, v₁₂ := a, v₂₃ := b
      w₀₂ := by simp
      w₁₃ := hab
      h₀ := KernelFork.IsLimit.ofMonoOfIsZero _ inferInstance (isZero_zero _)
      h₃ := hb
      L₁_exact := hId.exact, epi_L₁_g := hId.epi_g
      L₂_exact := hG.exact, mono_L₂_f := hG.mono_f }

theorem quotient_map_shortExact (S : ShortComplex (SheafCategory R X))
    (hS : S.ShortExact) : (S.map (quotientFunctor R X)).ShortExact := by
  let T := quotientSnakeInput R X S hS
  have hz : IsZero T.L₀.X₃ := by
    change IsZero ((0 : ShortComplex (SheafCategory R X)).X₃)
    exact (ShortComplex.π₃).map_isZero (isZero_zero (ShortComplex (SheafCategory R X)))
  have hδ : T.δ = 0 := hz.eq_zero_of_src _
  letI : Epi T.L₂.g := by
    change Epi ((degreeZeroFunctor R X).map S.g)
    letI := hS.epi_g
    infer_instance
  exact
    { exact := T.L₃_exact
      mono_f := (T.L₂'.exact_iff_mono hδ).mp T.L₂'_exact
      epi_g := inferInstanceAs (Epi T.L₃.g) }

instance quotient_preservesHomology : (quotientFunctor R X).PreservesHomology :=
  ((quotientFunctor R X).exact_tfae.out 0 2).mp (quotient_map_shortExact R X)

end CodexAIGC.MixedHodge.NativeGodement

