import CodexAIGCLeviNativeKoszulTensorIdentification
import CodexAIGCManifoldFunctionDifferential
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! Prepared/unverified: smoothness of genuine native Koszul values on
smooth vector fields, including all Lie-bracket terms for arbitrary
frames. This derives the regularity of the tensor's scalar values and
does not assume regularity of the resulting connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Bundle Manifold ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun y : M => TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M => TangentSpace I y)] in
lemma nativeScalarDerivative_contMDiffAt
    (f : M → ℝ) (X : Π y : M, TangentSpace I y) (x : M)
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (X y)) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => mvfderiv I f y (X y)) x := by
  have hd : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] ℝ) y (mfderiv I 𝓘(ℝ) f y)) x := by
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simp_rw [ManifoldDifferentialForms.functionDifferential_coordinates]
    exact hf.mfderiv_const (by simp)
  have he := ContMDiffAt.clm_bundle_apply
    (E₁ := fun y : M => TangentSpace I y) (E₂ := Bundle.Trivial M ℝ)
    (F₁ := E) (F₂ := ℝ) hd hX
  have hs := (Bundle.contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mp he
  change ContMDiffAt I 𝓘(ℝ) ∞ (fun y => mfderiv I 𝓘(ℝ) f y (X y)) x at hs
  exact hs

lemma nativeKoszulValues_contMDiffAt
    (X Y Z : Π y : M, TangentSpace I y) (x : M)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (X y)) x)
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (Y y)) x)
    (hZ : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (Z y)) x) :
    ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => CovariantDerivative.leviCivitaAuxInner I X Y Z y) x := by
  letI : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  letI : IsManifold I ((⊤ : ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hXZ := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZ (by
    simp [minSmoothness_of_isRCLikeNormedField])
  have hYX := hY.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX (by
    simp [minSmoothness_of_isRCLikeNormedField])
  have hZY := hZ.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by
    simp [minSmoothness_of_isRCLikeNormedField])
  have ha := nativeScalarDerivative_contMDiffAt I _ X x (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M => TangentSpace I y) hY hZ) hX
  have hb := nativeScalarDerivative_contMDiffAt I _ Y x (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M => TangentSpace I y) hZ hX) hY
  have hc := nativeScalarDerivative_contMDiffAt I _ Z x (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M => TangentSpace I y) hX hY) hZ
  exact (((ha.add hb).sub hc).sub (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M => TangentSpace I y) hY hXZ) |>.sub
    (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M => TangentSpace I y) hZ hYX) |>.add (ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M => TangentSpace I y) hX hZY)).div_const 2
end CodexAIGC.MixedHodge.LeviMetricSmoothness



