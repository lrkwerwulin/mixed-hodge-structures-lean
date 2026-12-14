import CodexAIGCLeviNativeKoszulCoordinates

/-! Prepared/unverified: the actual native Levi-Civita operator in a local
trivialization equals the genuine inverse metric applied to the native
Koszul tensor. No regularity of the connection is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Module
open scoped Bundle Manifold ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [Fintype ι]
  (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I) → M))
  [MemTrivializationAtlas e] (b : Basis ι ℝ E)

def nativeLeviCoordinates (Y : Π x : M, TangentSpace I x) (x : M) : E →L[ℝ] E :=
  (e.continuousLinearMapAt ℝ x).comp
    ((CovariantDerivative.leviCivitaConnection I M Y x).comp (e.symmL ℝ x))

lemma nativeLeviCoordinates_pairing_basis
    (Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ e.baseSet)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Y y)) x) (i j : ι) :
    nativeMetricCoordinates I e b x (nativeLeviCoordinates I e Y x (b i)) (b j) =
      CovariantDerivative.leviCivitaAuxInner I (e.localFrame b i) Y (e.localFrame b j) x := by
  rw [nativeMetricCoordinates_pullback I e b x hx]
  simp only [nativeLeviCoordinates, ContinuousLinearMap.comp_apply,
    ← e.coe_continuousLinearEquivAt_eq' (R := ℝ) hx,
    ← e.symm_continuousLinearEquivAt_eq' (R := ℝ) hx]
  have hi : (e.continuousLinearEquivAt ℝ x hx).symm (b i) = e.localFrame b i x := by
    rw [e.localFrame_apply_of_mem_baseSet b hx]
    rfl
  have hj : (e.continuousLinearEquivAt ℝ x hx).symm (b j) = e.localFrame b j x := by
    rw [e.localFrame_apply_of_mem_baseSet b hx]
    rfl
  change inner ℝ ((e.continuousLinearEquivAt ℝ x hx).symm
    ((e.continuousLinearEquivAt ℝ x hx)
      (CovariantDerivative.leviCivitaConnection I M Y x
        ((e.continuousLinearEquivAt ℝ x hx).symm (b i)))))
      ((e.continuousLinearEquivAt ℝ x hx).symm (b j)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, hi, hj]
  exact CovariantDerivative.leviCivitaAux_apply_inner I
    ((contMDiffAt_localFrame_of_mem ∞ e b i hx).mdifferentiableAt (by simp)) hY
    ((contMDiffAt_localFrame_of_mem ∞ e b j hx).mdifferentiableAt (by simp))

lemma nativeLeviCoordinates_musical
    (Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ e.baseSet)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Y y)) x) :
    (nativeMetricCoordinates I e b x).comp (nativeLeviCoordinates I e Y x) =
      nativeKoszulCoordinates I e b Y x := by
  have he : ((nativeMetricCoordinates I e b x).comp
      (nativeLeviCoordinates I e Y x)).toLinearMap =
        (nativeKoszulCoordinates I e b Y x).toLinearMap := by
    apply b.ext
    intro i
    apply ContinuousLinearMap.ext
    intro w
    have hj : (((nativeMetricCoordinates I e b x).comp
        (nativeLeviCoordinates I e Y x)) (b i)).toLinearMap =
          (nativeKoszulCoordinates I e b Y x (b i)).toLinearMap := by
      apply b.ext
      intro j
      exact (nativeLeviCoordinates_pairing_basis I e b Y x hx hY i j).trans
        (nativeKoszulCoordinates_basis I e b Y x i j).symm
    exact DFunLike.congr_fun hj w
  apply ContinuousLinearMap.ext
  intro u
  exact DFunLike.congr_fun he u

lemma nativeLeviCoordinates_eq_inverse_metric
    (Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ e.baseSet)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Y y)) x) :
    nativeLeviCoordinates I e Y x =
      (ContinuousLinearMap.inverse (nativeMetricCoordinates I e b x)).comp
        (nativeKoszulCoordinates I e b Y x) := by
  let q := positiveBilinearMusicalEquiv (nativeMetricCoordinates I e b x)
    (nativeMetricCoordinates_positive I e b x hx)
  have hq : (q : E →L[ℝ] (E →L[ℝ] ℝ)) = nativeMetricCoordinates I e b x :=
    positiveBilinearMusicalEquiv_coe _ _
  rw [← hq, ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.ext
  intro u
  apply q.injective
  change q (nativeLeviCoordinates I e Y x u) = q (q.symm (nativeKoszulCoordinates I e b Y x u))
  rw [q.apply_symm_apply]
  change (q : E →L[ℝ] (E →L[ℝ] ℝ)) (nativeLeviCoordinates I e Y x u) = _
  rw [hq]
  exact DFunLike.congr_fun (nativeLeviCoordinates_musical I e b Y x hx hY) u
end CodexAIGC.MixedHodge.LeviMetricSmoothness

