import CodexAIGCAnalyticCoordinateUnit
import CodexAIGCLabelledFiniteProducts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology BigOperators
open Filter
namespace CodexAIGC.AnalyticCoordinateRatio
open CoordinateDivisionCoefficients
variable {d : ℕ} (i : Fin d)

theorem coordinate {b : E d → ℂ} (x : E d) (hb : AnalyticAt ℂ b x)
    (hz : ∀ᶠ z in 𝓝 x, z i = 0 ↔ b z = 0)
    (hs : b x = 0 → Function.Surjective (fderiv ℂ b x)) :
    ∃ q : E d → ℂ, AnalyticAt ℂ q x ∧ q x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, z i = q z * b z := by
  by_cases hx : x i = 0
  · have hbx : b x = 0 := (Filter.Eventually.self_of_nhds hz).mp hx
    have hv : ∀ᶠ z in 𝓝 x, z i = 0 → b z = 0 := hz.mono (fun _ h => h.mp)
    obtain ⟨g,hg,hgn,he⟩ := AnalyticCoordinateUnit.exists_unit i x hx hb hv (hs hbx)
    refine ⟨fun z => (g z)⁻¹,hg.inv hgn,inv_ne_zero hgn,?_⟩
    filter_upwards [he,hg.continuousAt.eventually_ne hgn] with z hez hgz
    rw [hez]
    field_simp
  · have hbx : b x ≠ 0 := fun h => hx ((Filter.Eventually.self_of_nhds hz).mpr h)
    have hc : AnalyticAt ℂ (fun z : E d => z i) x :=
      (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt x
    refine ⟨fun z => z i * (b z)⁻¹,hc.mul (hb.inv hbx),mul_ne_zero hx (inv_ne_zero hbx),?_⟩
    filter_upwards [hb.continuousAt.eventually_ne hbx] with z hbz
    field_simp

theorem one {b : E d → ℂ} (x : E d) (hb : AnalyticAt ℂ b x) (hbx : b x ≠ 0) :
    ∃ q : E d → ℂ, AnalyticAt ℂ q x ∧ q x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, (1 : ℂ) = q z * b z := by
  refine ⟨fun z => (b z)⁻¹,hb.inv hbx,inv_ne_zero hbx,?_⟩
  filter_upwards [hb.continuousAt.eventually_ne hbx] with z hbz
  exact (inv_mul_cancel₀ hbz).symm

theorem labelled {A B : Type} [Fintype A] [Fintype B]
    (coords : A → Fin d) (l : A ↪ B) (b : B → E d → ℂ) (x : E d)
    (hb : ∀ j, AnalyticAt ℂ (b j) x)
    (hz : ∀ j, ∀ᶠ z in 𝓝 x,
      LabelledFiniteProducts.factor l (fun a => z (coords a)) j = 0 ↔ b j z = 0)
    (hs : ∀ j, b j x = 0 → Function.Surjective (fderiv ℂ (b j) x)) :
    ∃ q : E d → ℂ, AnalyticAt ℂ q x ∧ q x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, (∏ a, z (coords a)) = q z * ∏ j, b j z := by
  have hq (j : B) : ∃ qj : E d → ℂ, AnalyticAt ℂ qj x ∧ qj x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x,
        LabelledFiniteProducts.factor l (fun a => z (coords a)) j = qj z * b j z := by
    by_cases hj : ∃ a, l a = j
    · obtain ⟨a,rfl⟩ := hj
      have hz' : ∀ᶠ z in 𝓝 x, z (coords a) = 0 ↔ b (l a) z = 0 := by
        simpa only [LabelledFiniteProducts.factor_at] using hz (l a)
      obtain ⟨qj,ha,hn,he⟩ := coordinate (coords a) x (hb (l a)) hz' (hs (l a))
      exact ⟨qj,ha,hn,by simpa only [LabelledFiniteProducts.factor_at] using he⟩
    · have hz' : ∀ᶠ z in 𝓝 x, (1 : ℂ) = 0 ↔ b j z = 0 := by
        simpa only [LabelledFiniteProducts.factor_off l _ j hj] using hz j
      have hn : b j x ≠ 0 := fun h => one_ne_zero ((Filter.Eventually.self_of_nhds hz').mpr h)
      obtain ⟨qj,ha,hne,he⟩ := one x (hb j) hn
      exact ⟨qj,ha,hne,by simpa only [LabelledFiniteProducts.factor_off l _ j hj] using he⟩
  choose q ha hn he using hq
  refine ⟨fun z => ∏ j, q j z,Finset.univ.analyticAt_fun_prod (fun j _ => ha j),
    Finset.prod_ne_zero_iff.mpr (fun j _ => hn j),?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with z hzq
  rw [← LabelledFiniteProducts.product l (fun a => z (coords a))]
  simp_rw [hzq]
  exact Finset.prod_mul_distrib

end CodexAIGC.AnalyticCoordinateRatio
