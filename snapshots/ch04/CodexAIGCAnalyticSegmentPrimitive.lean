import CodexAIGCAnalyticCoordinatePrimitive
import CodexAIGCComplexSegmentPrimitive

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.AnalyticSegmentPrimitive

open AnalyticCoordinatePrimitive (primitive)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Set E} {Q : Set ℂ} {f : E × ℂ → ℂ} {c : ℂ}

private theorem vertical_differentiable (hf : AnalyticOnNhd ℂ f (P ×ˢ Q)) {p : E}
    (hp : p ∈ P) : DifferentiableOn ℂ (fun z => f (p,z)) Q := by
  intro z hz
  have h : AnalyticAt ℂ (fun w : ℂ => (p,w)) z := analyticAt_const.prod analyticAt_id
  exact ((hf (p,z) ⟨hp,hz⟩).comp (f := fun w : ℂ => (p,w)) h).differentiableAt.differentiableWithinAt

/-- The actual segment primitive in a disk differentiates to the coefficient
with all parameters held fixed. -/
theorem hasDerivAt_disk {a : ℂ} {r : ℝ} {p : E} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f (P ×ˢ ball a r)) (hp : p ∈ P)
    (hc : c ∈ ball a r) (hz : z ∈ ball a r) :
    HasDerivAt (fun w => primitive f c (p,w)) (f (p,z)) z :=
  ComplexSegmentPrimitive.hasDerivAt_of_mem_ball hc hz (vertical_differentiable hf hp)

private theorem sub_eq_primitive (hf : AnalyticOnNhd ℂ f (P ×ˢ Q))
    (hQ : Convex ℝ Q) {p : E} (hp : p ∈ P) {u v : ℂ} (hu : u ∈ Q) (hv : v ∈ Q)
    (hD : ∀ z ∈ Q, HasDerivAt (fun w => primitive f c (p,w)) (f (p,z)) z) :
    primitive f c (p,v) - primitive f c (p,u) = primitive f u (p,v) := by
  exact (ComplexSegmentPrimitive.eq_sub_of_hasDerivAt (vertical_differentiable hf hp).continuousOn
    hD (ComplexSegmentPrimitive.mapsTo_segment hQ hu hv)).symm

set_option maxHeartbeats 1000000 in
private theorem parameter_analyticAt (hP : IsOpen P) (hQ : IsOpen Q)
    (hConvex : Convex ℝ Q) (hf : AnalyticOnNhd ℂ f (P ×ˢ Q)) (hc : c ∈ Q)
    (hD : ∀ p ∈ P, ∀ z ∈ Q, HasDerivAt (fun w => primitive f c (p,w)) (f (p,z)) z)
    {p : E} (hp : p ∈ P) {u : ℂ} (hu : u ∈ Q) :
    AnalyticAt ℂ (fun q : E => primitive f c (q,u)) p := by
  let S : Set ℂ := {w | AnalyticAt ℂ (fun q : E => primitive f c (q,w)) p}
  have hcS : c ∈ S := by
    have hzero : (fun q : E => primitive f c (q,c)) = fun _ : E => (0 : ℂ) := by
      funext q
      simp [primitive]
    change AnalyticAt ℂ (fun q : E => primitive f c (q,c)) p
    rw [hzero]
    exact analyticAt_const
  have hlc (v : ℂ) (hv : v ∈ Q) : ∀ᶠ w in 𝓝 v, w ∈ S ↔ v ∈ S := by
    obtain ⟨A,R,hA⟩ := hf (p,v) ⟨hp,hv⟩
    have ht : Tendsto (fun w : ℂ => (p,w)) (𝓝 v) (𝓝 (p,v)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hball : ∀ᶠ w in 𝓝 v, (p,w) ∈ eball (p,v) R := ht.eventually
      (isOpen_eball.eventually_mem (mem_eball_self hA.r_pos))
    filter_upwards [hQ.eventually_mem hv,hball] with w hw hwball
    have hlocal : AnalyticAt ℂ (fun q : E => primitive f v (q,w)) p :=
      (AnalyticCoordinatePrimitive.analyticOnNhd_eball hA (p,w) hwball).comp
        (f := fun q : E => (q,w)) (analyticAt_id.prod analyticAt_const)
    have he : ∀ᶠ q in 𝓝 p, primitive f c (q,w) - primitive f c (q,v) = primitive f v (q,w) :=
      (hP.eventually_mem hp).mono (fun q hq => sub_eq_primitive hf hConvex hq hv hw (hD q hq))
    change AnalyticAt ℂ (fun q : E => primitive f c (q,w)) p ↔
      AnalyticAt ℂ (fun q : E => primitive f c (q,v)) p
    constructor
    · intro hwS
      apply (hwS.sub hlocal).congr
      filter_upwards [he] with q hq
      change primitive f c (q,w) - primitive f v (q,w) = primitive f c (q,v)
      rw [← hq]
      abel
    · intro hvS
      apply (hlocal.add hvS).congr
      filter_upwards [he] with q hq
      exact (sub_eq_iff_eq_add.mp hq).symm
  have hSi {z : ℂ} (hz : z ∈ Q) (hs : z ∈ S) : z ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr ((hlc z hz).mono fun _ he => he.mpr hs)
  have hcover : Q ⊆ interior S ∪ interior Sᶜ := by
    intro z hz
    by_cases hs : z ∈ S
    · exact Or.inl (hSi hz hs)
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr ((hlc z hz).mono fun _ he => mt he.mp hs))
  have hd : Disjoint (interior S) (interior Sᶜ) := Set.disjoint_left.mpr fun _ h₁ h₂ =>
    (interior_subset h₂) (interior_subset h₁)
  change u ∈ S
  exact interior_subset (hConvex.isPreconnected.subset_left_of_subset_union
    isOpen_interior isOpen_interior hd hcover ⟨c,hc,hSi hc hcS⟩ hu)

/-- Joint analyticity of a normalized fibrewise segment primitive on a product. -/
theorem analyticOnNhd (hP : IsOpen P) (hQ : IsOpen Q) (hConvex : Convex ℝ Q)
    (hf : AnalyticOnNhd ℂ f (P ×ˢ Q)) (hc : c ∈ Q)
    (hD : ∀ p ∈ P, ∀ z ∈ Q, HasDerivAt (fun w => primitive f c (p,w)) (f (p,z)) z) :
    AnalyticOnNhd ℂ (primitive f c) (P ×ˢ Q) := by
  rintro ⟨p,u⟩ hpu
  have hlocal := AnalyticCoordinatePrimitive.analyticAt_base (hf (p,u) hpu)
  have hpar : AnalyticAt ℂ (fun a : E × ℂ => primitive f c (a.1,u)) (p,u) :=
    (parameter_analyticAt hP hQ hConvex hf hc hD hpu.1 hpu.2).comp
      (f := fun a : E × ℂ => a.1) analyticAt_fst
  apply (hlocal.add hpar).congr
  filter_upwards [(hP.prod hQ).eventually_mem hpu] with a ha
  exact (sub_eq_iff_eq_add.mp (sub_eq_primitive hf hConvex ha.1 hpu.2 ha.2 (hD _ ha.1))).symm

theorem analyticOnNhd_disk {a : ℂ} {r : ℝ} (hP : IsOpen P)
    (hf : AnalyticOnNhd ℂ f (P ×ˢ ball a r)) (hc : c ∈ ball a r) :
    AnalyticOnNhd ℂ (primitive f c) (P ×ˢ ball a r) :=
  analyticOnNhd hP isOpen_ball (convex_ball a r) hf hc (fun _ hp _ hz => hasDerivAt_disk hf hp hc hz)

#print axioms hasDerivAt_disk
#print axioms analyticOnNhd_disk

end CodexAIGC.AnalyticSegmentPrimitive
