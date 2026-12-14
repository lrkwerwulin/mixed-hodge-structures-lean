import CodexAIGCHalfPlanePrimitive
import CodexAIGCAnalyticCoordinatePrimitive

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.AnalyticHalfPlanePrimitive

open PuncturedDiscDescent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def primitive (f : E × ℂ → ℂ) (c : ℂ) (a : E × ℂ) : ℂ :=
  ComplexSegmentPrimitive.primitive (fun z => f (a.1,z)) c a.2

private theorem vertical_differentiable {r : ℝ} {P : Set E} {f : E × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (P ×ˢ halfPlane r)) {p : E} (hp : p ∈ P) :
    DifferentiableOn ℂ (fun z => f (p,z)) (halfPlane r) := by
  intro z hz
  have hin : AnalyticAt ℂ (fun w : ℂ => (p,w)) z := analyticAt_const.prod analyticAt_id
  exact ((hf (p,z) ⟨hp,hz⟩).comp (f := fun w : ℂ => (p,w)) hin).differentiableAt.differentiableWithinAt

theorem hasDerivAt {r : ℝ} {P : Set E} {f : E × ℂ → ℂ} {c z : ℂ} {p : E}
    (hf : AnalyticOnNhd ℂ f (P ×ˢ halfPlane r)) (hp : p ∈ P)
    (hc : c ∈ halfPlane r) (hz : z ∈ halfPlane r) :
    HasDerivAt (fun w => primitive f c (p,w)) (f (p,z)) z :=
  HalfPlanePrimitive.hasDerivAt hc hz (vertical_differentiable hf hp)

private theorem sub_eq_local {r : ℝ} {P : Set E} {f : E × ℂ → ℂ} {c u v : ℂ} {p : E}
    (hf : AnalyticOnNhd ℂ f (P ×ˢ halfPlane r)) (hp : p ∈ P)
    (hc : c ∈ halfPlane r) (hu : u ∈ halfPlane r) (hv : v ∈ halfPlane r) :
    primitive f c (p,v) - primitive f c (p,u) = AnalyticCoordinatePrimitive.primitive f u (p,v) :=
  HalfPlanePrimitive.primitive_sub hc hu hv (vertical_differentiable hf hp)

set_option maxHeartbeats 1000000 in
private theorem parameter_analyticAt {r : ℝ} {P : Set E} {f : E × ℂ → ℂ} {c : ℂ}
    (hP : IsOpen P) (hf : AnalyticOnNhd ℂ f (P ×ˢ halfPlane r)) (hc : c ∈ halfPlane r)
    {p : E} (hp : p ∈ P) {u : ℂ} (hu : u ∈ halfPlane r) :
    AnalyticAt ℂ (fun q : E => primitive f c (q,u)) p := by
  let S : Set ℂ := {w | AnalyticAt ℂ (fun q : E => primitive f c (q,w)) p}
  have hcS : c ∈ S := by
    have hzero : (fun q : E => primitive f c (q,c)) = fun _ : E => (0 : ℂ) := by
      funext q
      simp [primitive, ComplexSegmentPrimitive.primitive]
    change AnalyticAt ℂ (fun q : E => primitive f c (q,c)) p
    rw [hzero]
    exact analyticAt_const
  have hlc (v : ℂ) (hv : v ∈ halfPlane r) : ∀ᶠ w in 𝓝 v, w ∈ S ↔ v ∈ S := by
    obtain ⟨A,R,hA⟩ := hf (p,v) ⟨hp,hv⟩
    have ht : Tendsto (fun w : ℂ => (p,w)) (𝓝 v) (𝓝 (p,v)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hball : ∀ᶠ w in 𝓝 v, (p,w) ∈ eball (p,v) R := ht.eventually
      (isOpen_eball.eventually_mem (mem_eball_self hA.r_pos))
    filter_upwards [(HalfPlanePrimitive.isOpen_halfPlane r).eventually_mem hv, hball] with w hw hwball
    have hai := AnalyticCoordinatePrimitive.analyticOnNhd_eball hA (p,w) hwball
    have hparam : AnalyticAt ℂ (fun q : E => (q,w)) p := analyticAt_id.prod analyticAt_const
    have hlocal : AnalyticAt ℂ (fun q : E => AnalyticCoordinatePrimitive.primitive f v (q,w)) p :=
      hai.comp (f := fun q : E => (q,w)) hparam
    have he : ∀ᶠ q in 𝓝 p, primitive f c (q,w) - primitive f c (q,v) =
        AnalyticCoordinatePrimitive.primitive f v (q,w) :=
      (hP.eventually_mem hp).mono fun q hq => sub_eq_local hf hq hc hv hw
    constructor
    · intro hwS
      change AnalyticAt ℂ (fun q : E => primitive f c (q,w)) p at hwS
      change AnalyticAt ℂ (fun q : E => primitive f c (q,v)) p
      apply (hwS.sub hlocal).congr
      filter_upwards [he] with q hq
      change primitive f c (q,w) - AnalyticCoordinatePrimitive.primitive f v (q,w) = primitive f c (q,v)
      rw [← hq]
      abel
    · intro hvS
      change AnalyticAt ℂ (fun q : E => primitive f c (q,v)) p at hvS
      change AnalyticAt ℂ (fun q : E => primitive f c (q,w)) p
      apply (hlocal.add hvS).congr
      filter_upwards [he] with q hq
      exact (sub_eq_iff_eq_add.mp hq).symm
  have hSi {z : ℂ} (hz : z ∈ halfPlane r) (hs : z ∈ S) : z ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr ((hlc z hz).mono fun _ he => he.mpr hs)
  have hcover : halfPlane r ⊆ interior S ∪ interior Sᶜ := by
    intro z hz
    by_cases hs : z ∈ S
    · exact Or.inl (hSi hz hs)
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr ((hlc z hz).mono fun _ he => mt he.mp hs))
  have hd : Disjoint (interior S) (interior Sᶜ) := Set.disjoint_left.mpr fun _ h₁ h₂ =>
    (interior_subset h₂) (interior_subset h₁)
  change u ∈ S
  exact interior_subset ((HalfPlanePrimitive.convex_halfPlane r).isPreconnected.subset_left_of_subset_union
    isOpen_interior isOpen_interior hd hcover ⟨c,hc,hSi hc hcS⟩ hu)

/-- The half-plane segment integral is jointly holomorphic, including
in parameters held fixed on the path of integration. -/
theorem analyticOnNhd {r : ℝ} {P : Set E} {f : E × ℂ → ℂ} {c : ℂ}
    (hP : IsOpen P) (hf : AnalyticOnNhd ℂ f (P ×ˢ halfPlane r)) (hc : c ∈ halfPlane r) :
    AnalyticOnNhd ℂ (primitive f c) (P ×ˢ halfPlane r) := by
  rintro ⟨p,u⟩ hpu
  have hlocal := AnalyticCoordinatePrimitive.analyticAt_base (hf (p,u) hpu)
  have hpar : AnalyticAt ℂ (fun a : E × ℂ => primitive f c (a.1,u)) (p,u) :=
    (parameter_analyticAt hP hf hc hpu.1 hpu.2).comp (f := fun a : E × ℂ => a.1) analyticAt_fst
  apply (hlocal.add hpar).congr
  filter_upwards [(hP.prod (HalfPlanePrimitive.isOpen_halfPlane r)).eventually_mem hpu] with a ha
  exact (sub_eq_iff_eq_add.mp (sub_eq_local hf ha.1 hc hpu.2 ha.2)).symm

#print axioms hasDerivAt
#print axioms analyticOnNhd

end CodexAIGC.AnalyticHalfPlanePrimitive
