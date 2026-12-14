import CodexAIGCPuncturedDiscEulerExtension
import CodexAIGCPuncturedDiscEulerTangent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerSplit.Data

open CoordinateDivisionCoefficients PuncturedDiscDescent

variable {d : ℕ} {r : ℝ} {P : Set (E d)} {z₀ : ℂ} {f : E d × ℂ → ℂ}

private theorem face_limit {g H : E d × ℂ → ℂ} {p : E d} {s : ℝ} (hs : 0 < s)
    (hH : AnalyticAt ℂ H (p,0))
    (heq : EqOn (fun w => g (p,w)) (fun w => H (p,w)) (puncturedDisc s)) :
    limUnder (𝓝[≠] (0 : ℂ)) (fun w => g (p,w)) = H (p,0) := by
  have hc : Continuous (fun w : ℂ => (p,w)) := continuous_const.prodMk continuous_id
  have ht : Tendsto (fun w : ℂ => H (p,w)) (𝓝 (0 : ℂ)) (𝓝 (H (p,0))) :=
    hH.continuousAt.tendsto.comp (hc.continuousAt (x := (0 : ℂ))).tendsto
  have hn : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), w ≠ 0 := self_mem_nhdsWithin
  have hb : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) s :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hs)
  have he : (fun w => H (p,w)) =ᶠ[𝓝[≠] (0 : ℂ)] fun w => g (p,w) := by
    filter_upwards [hn,hb] with w hw hwball
    have hnorm : ‖w‖ < s := by simpa only [mem_ball, dist_zero_right] using hwball
    exact (heq ⟨hw,hnorm⟩).symm
  exact ((ht.mono_left nhdsWithin_le_nhds).congr' he).limUnder_eq

/-- When the input is holomorphic on the unpunctured product, the Euler
splitting yields its evaluation on the face and a holomorphic primitive
on that same product. -/
theorem regular (S : Data r P z₀ f) (i : Fin (d+1)) (hr : 0 < r) (hP : IsOpen P)
    (hf : AnalyticOnNhd ℂ f (P ×ˢ ball (0 : ℂ) r)) :
    EqOn S.coefficient (fun p => f (p,0)) P ∧
      ∃ G : E d × ℂ → ℂ, AnalyticOnNhd ℂ G (P ×ˢ ball (0 : ℂ) r) ∧
        EqOn G S.primitive (P ×ˢ puncturedDisc r) := by
  have hf₀ {p : E d} (hp : p ∈ P) : AnalyticAt ℂ f (p,0) :=
    hf _ ⟨hp,mem_ball_self hr⟩
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨s,H,hs,_,_,h⟩ := S.extends_across_face i hr hP hp (hf₀ hp)
    exact (h p (mem_ball_self hs)).1
  let G (x : E d × ℂ) : ℂ :=
    if x.2 = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun w => S.primitive (x.1,w))
    else S.primitive x
  have heG : EqOn G S.primitive (P ×ˢ puncturedDisc r) := by
    intro x hx
    exact if_neg hx.2.1
  refine ⟨G,?_,heG⟩
  rintro ⟨p,z⟩ hx
  by_cases hz : z = 0
  · subst z
    obtain ⟨s,H,hs,hsr,hH,heq⟩ := S.extends_across_face i hr hP hx.1 (hf₀ hx.1)
    obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp hH.eventually_analyticAt
    let b := min s a
    have hb : 0 < b := lt_min hs ha
    have hnear : H =ᶠ[𝓝 (p,(0 : ℂ))] G := by
      filter_upwards [ball_mem_nhds (p,(0 : ℂ)) hb] with x hxb
      have hdist : max (dist x.1 p) (dist x.2 (0 : ℂ)) < b := by
        simpa only [mem_ball, Prod.dist_eq] using hxb
      have hd := max_lt_iff.mp hdist
      have hq : x.1 ∈ ball p s := (hd.1.trans_le (min_le_left _ _))
      by_cases hxz : x.2 = 0
      · have hqA : (x.1,(0 : ℂ)) ∈ ball (p,0) a := by
          simp only [mem_ball, Prod.dist_eq, dist_self]
          exact max_lt (hd.1.trans_le (min_le_right _ _)) ha
        have hlim := face_limit hs (hA hqA) (heq x.1 hq).2
        have hx' : (x.1,(0 : ℂ)) = x := Prod.ext rfl hxz.symm
        change H x = if x.2 = 0 then _ else _
        rw [if_pos hxz, hlim, hx']
      · have hD : x.2 ∈ puncturedDisc s :=
          ⟨hxz, by simpa only [dist_zero_right] using hd.2.trans_le (min_le_left _ _)⟩
        change H x = if x.2 = 0 then _ else _
        rw [if_neg hxz]
        exact ((heq x.1 hq).2 hD).symm
    exact hH.congr hnear
  · have hU : IsOpen (puncturedDisc r) := by
      change IsOpen ({0}ᶜ ∩ {w : ℂ | ‖w‖ < r})
      exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)
    have hzp : z ∈ puncturedDisc r :=
      ⟨hz, by simpa only [mem_ball, dist_zero_right] using hx.2⟩
    have h : (p,z) ∈ P ×ˢ puncturedDisc r := ⟨hx.1,hzp⟩
    exact (S.primitive_analytic _ h).congr (((hP.prod hU).eventually_mem h).mono
      (fun _ hx' => (heG hx').symm))

#print axioms regular

end CodexAIGC.PuncturedDiscEulerSplit.Data

namespace CodexAIGC.PuncturedDiscEulerDegreeZero

open CoordinateDivisionCoefficients PuncturedDiscDescent PuncturedDiscEulerSplit

variable {d : ℕ} {r : ℝ} {P : Set (E d)} {z₀ : ℂ} {f G : E d × ℂ → ℂ}

/-- A holomorphic extension of the Euler derivative on the entire disk
gives a holomorphic extension of the original coefficient on the same disk. -/
theorem extends_on_product (i : Fin (d+1)) (hr : 0 < r) (hP : IsOpen P)
    (hz₀ : z₀ ∈ puncturedDisc r) (hf : AnalyticOnNhd ℂ f (P ×ˢ puncturedDisc r))
    (hG : AnalyticOnNhd ℂ G (P ×ˢ ball (0 : ℂ) r))
    (hEq : EqOn (euler f) G (P ×ˢ puncturedDisc r)) :
    ∃ F : E d × ℂ → ℂ, AnalyticOnNhd ℂ F (P ×ˢ ball (0 : ℂ) r) ∧
      EqOn f F (P ×ˢ puncturedDisc r) := by
  let S := (Data.ofEuler hf hz₀).congr hEq
  obtain ⟨_,H,hH,he⟩ := S.regular i hr hP hG
  let F (x : E d × ℂ) := H x + f (x.1,z₀)
  refine ⟨F,?_,?_⟩
  · intro x hx
    have hmap : AnalyticAt ℂ (fun y : E d × ℂ => (y.1,z₀)) x :=
      analyticAt_fst.prod analyticAt_const
    have hbase := (hf (x.1,z₀) ⟨hx.1,hz₀⟩).comp (f := fun y : E d × ℂ => (y.1,z₀)) hmap
    exact (hH x hx).add hbase
  · intro x hx
    have hval : f x - f (x.1,z₀) = H x := (he hx).symm
    exact eq_add_of_sub_eq hval

#print axioms extends_on_product

end CodexAIGC.PuncturedDiscEulerDegreeZero
