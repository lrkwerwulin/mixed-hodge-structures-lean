import CodexAIGCLeviNativeFrameCoefficients

/-! Prepared/unverified: identification of the actual native tensorial
Koszul construction with the musical image of the constructed
Levi-Civita operator. Smoothness is not an input or a conclusion here;
this is the algebraic dictionary needed by the coordinate smoothness
proof. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Bundle Manifold ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

def nativeKoszulTensor (Y : Π x : M, TangentSpace I x) (x : M)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Y y)) x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  TensorialAt.mkHom₂ (fun X Z => CovariantDerivative.leviCivitaAuxInner I X Y Z x) x
    (fun _Z hZ => CovariantDerivative.tensorialAt_leviCivitaAuxInner₁ I x hY hZ)
    (fun _X hX => CovariantDerivative.tensorialAt_leviCivitaAuxInner₃ I x hY hX)

lemma nativeKoszulTensor_apply
    (X Y Z : Π x : M, TangentSpace I x) (x : M)
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (X y)) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Y y)) x)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Z y)) x) :
    nativeKoszulTensor I Y x hY (X x) (Z x) =
      CovariantDerivative.leviCivitaAuxInner I X Y Z x := by
  exact TensorialAt.mkHom₂_apply _ _ hX hZ

lemma nativeLevi_musical_tensor
    (Y : Π x : M, TangentSpace I x) (x : M)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Y y)) x) :
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (CovariantDerivative.leviCivitaAuxOfMDiffAt I hY) = nativeKoszulTensor I Y x hY := by
  apply ContinuousLinearMap.ext
  intro v
  change (InnerProductSpace.toDual ℝ (TangentSpace I x))
    ((InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (nativeKoszulTensor I Y x hY v)) = nativeKoszulTensor I Y x hY v
  exact (InnerProductSpace.toDual ℝ (TangentSpace I x)).apply_symm_apply _
end CodexAIGC.MixedHodge.LeviMetricSmoothness


