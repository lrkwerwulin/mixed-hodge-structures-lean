import CodexAIGCExtendedSimplexCubicalBoundary
import CodexAIGCManifoldOpenInclusionDerivative

/-! Equal underlying singular maps give equal genuine native pullbacks
on the common open cube; its omitted upper faces have measure zero. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Set MeasureTheory BoxIntegral
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def cubeInterior (n : ℕ) : Opens (Fin n → ℝ) :=
  ⟨Set.pi Set.univ (fun _ => Ioo (0:ℝ) 1),
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem ExtendedSimplex.cubeInterior_le_cubeDomain {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) : cubeInterior n ≤ s.cubeDomain := by
  intro x hx
  apply s.unitCube_mem_cubeDomain x
  intro i
  exact Ioo_subset_Icc_self (hx i (Set.mem_univ i))

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem cubeInterior_ae_unitCube (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂volume.restrict (unitCubeBox n : Set (Fin n → ℝ)),
      x ∈ cubeInterior n := by
  have hn (i : Fin n) : ∀ᵐ x : Fin n → ℝ ∂volume, x i ≠ (1:ℝ) :=
    Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 1
  have hall : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ i, x i ≠ (1:ℝ) :=
    (ae_all_iff).mpr hn
  filter_upwards [ae_restrict_of_ae hall,
    self_mem_ae_restrict (Box.measurableSet_coe (unitCubeBox n))] with x hne hx
  intro i _
  have hi : (0:ℝ) < x i ∧ x i ≤ 1 := hx i
  exact ⟨hi.1,lt_of_le_of_ne hi.2 (hne i)⟩

omit [I.Boundaryless] in
theorem ExtendedSimplex.cubeForms_eq_on_interior {n k : ℕ}
    (s t : ExtendedSimplex (M := M) I n)
    (hst : s.continuousSimplex I = t.continuousSimplex I)
    (α : SmoothForm (M := M) I k) :
    openFormRestriction 𝓘(ℝ,Fin n → ℝ) s.cubeInterior_le_cubeDomain k (s.cubeForm α) =
      openFormRestriction 𝓘(ℝ,Fin n → ℝ) t.cubeInterior_le_cubeDomain k (t.cubeForm α) := by
  have hp : s.cubeExtension ∘ Opens.inclusion s.cubeInterior_le_cubeDomain =
      t.cubeExtension ∘ Opens.inclusion t.cubeInterior_le_cubeDomain := by
    funext x
    have hx : ∀ i, (x : Fin n → ℝ) i ∈ Icc (0:ℝ) 1 :=
      fun i => Ioo_subset_Icc_self (x.2 i (Set.mem_univ i))
    exact congrArg (fun σ : C(stdSimplex ℝ (Fin (n+1)),M) =>
      σ ⟨cubeSimplexPolynomial n x,cubeSimplexPolynomial_mem n x hx⟩) hst
  change pullback _ _ (Opens.inclusion s.cubeInterior_le_cubeDomain)
      (contMDiff_inclusion s.cubeInterior_le_cubeDomain)
      (pullback _ _ s.cubeExtension s.cubeExtension_contMDiff α) =
    pullback _ _ (Opens.inclusion t.cubeInterior_le_cubeDomain)
      (contMDiff_inclusion t.cubeInterior_le_cubeDomain)
      (pullback _ _ t.cubeExtension t.cubeExtension_contMDiff α)
  rw [←pullback_comp,←pullback_comp]
  simp only [hp]

omit [I.Boundaryless] in
theorem ExtendedSimplex.cubeCoefficients_eq_on_interior {n : ℕ}
    (s t : ExtendedSimplex (M := M) I n)
    (hst : s.continuousSimplex I = t.continuousSimplex I)
    (α : SmoothForm (M := M) I n) (x : Fin n → ℝ) (hx : x ∈ cubeInterior n) :
    modelNativeFormExtension s.cubeDomain n (s.cubeForm α) x (fun i => Pi.single i 1) =
      modelNativeFormExtension t.cubeDomain n (t.cubeForm α) x (fun i => Pi.single i 1) := by
  let y : cubeInterior n := ⟨x,hx⟩
  have h := congrArg (fun β : SmoothForm (M := cubeInterior n) 𝓘(ℝ,Fin n → ℝ) n =>
    β y (fun i => Pi.single i 1)) (s.cubeForms_eq_on_interior t hst α)
  rw [openFormRestriction_pointValue,openFormRestriction_pointValue] at h
  simp only [modelNativeFormExtension,
    dif_pos (s.cubeInterior_le_cubeDomain hx),dif_pos (t.cubeInterior_le_cubeDomain hx)]
  exact h

end CodexAIGC.MixedHodge.SmoothSingular
