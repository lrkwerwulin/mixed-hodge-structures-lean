import CodexAIGCPetersSteenbrinkCh04Sec03Functoriality
import CodexAIGCHolomorphicMapComposition
import CodexAIGCDirectImageIdentity
import CodexAIGCDirectImageComposition

/-!
# Strict coherence of the specified logarithmic pullback

The compact log-pair maps and the logarithmic pullbacks here are exactly
the Chapter-IV objects. Identity and composition are deduced from the
coordinate specifications; no coface coherence axiom is added.

This file inherits the analytic existence obligations in
`exists_logPullbackSections` and `exists_logPullbackMap`. Its new proofs
only establish consequences of those already specified constructions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Topology

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

namespace CompactLogPairMap

/-- Identity on the actual ambient space and its boundary. -/
def identity {U : SmoothVariety} (C : GoodCompactification U) :
    CompactLogPairMap C C where
  map := 𝟙 _
  holomorphic := fun e g =>
    C.ambient.analytic.analytic_transition e.val e.property g.val g.property
  boundary := rfl

/-- The actual composition of ambient maps. The boundary condition
follows by applying the two existing inverse-image equalities. -/
def compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) :
    CompactLogPairMap C K where
  map := Q.map ≫ P.map
  holomorphic := HolomorphicMapComposition.comp K.ambient.analytic
    E.ambient.analytic C.ambient.analytic Q.map P.map Q.holomorphic P.holomorphic
  boundary := by
    change Q.map ⁻¹' (P.map ⁻¹' C.divisor.analytic.support) =
      K.divisor.analytic.support
    rw [P.boundary, Q.boundary]

/-- A compact log-pair map has no additional data beyond its ambient map;
the holomorphic and boundary fields are propositions. -/
@[ext] theorem ext_map {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P Q : CompactLogPairMap C E) (h : P.map = Q.map) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

@[simp] theorem identity_map {U : SmoothVariety} (C : GoodCompactification U) :
    (identity C).map = 𝟙 _ := rfl

@[simp] theorem compose_map {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) :
    (compose P Q).map = Q.map ≫ P.map := rfl

end CompactLogPairMap

namespace LogPullbackCoherence

theorem sections_identity {U : SmoothVariety} (C : GoodCompactification U)
    (O : Opens C.ambient.analytic.space) (p : ℕ) :
    logPullbackSections (CompactLogPairMap.identity C) O p =
      LinearMap.id := by
  apply Eq.symm
  apply (Classical.choose_spec
    (exists_logPullbackSections (CompactLogPairMap.identity C) O p)).2
  intro a e g y hyO hyD he hg v
  have hy : y ∈ interior ((O : Set C.ambient.analytic.space) ∩
      C.divisor.analytic.openComplement) := by
    rw [(O.isOpen.inter C.divisor.analytic.openComplement.isOpen).interior_eq]
    exact ⟨hyO, hyD⟩
  exact a.val.property.1.2 e g y hy he hg v

/-- The derivative chain rule in the three actual charts used by two
composable logarithmic pullbacks. -/
theorem coordinate_derivative_comp {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K)
    (e : Chart K.ambient.analytic) (h : Chart E.ambient.analytic)
    (g : Chart C.ambient.analytic) (y : K.ambient.analytic.space)
    (he : y ∈ e.val.source) (hh : Q.map y ∈ h.val.source)
    (hg : P.map (Q.map y) ∈ g.val.source) :
    fderiv ℂ (fun z => g.val (P.map (Q.map (e.val.symm z)))) (e.val y) =
      (fderiv ℂ (fun z => g.val (P.map (h.val.symm z))) (h.val (Q.map y))).comp
        (fderiv ℂ (fun z => h.val (Q.map (e.val.symm z))) (e.val y)) := by
  let φ : Coordinates K.ambient.analytic → Coordinates E.ambient.analytic :=
    fun z => h.val (Q.map (e.val.symm z))
  let ψ : Coordinates E.ambient.analytic → Coordinates C.ambient.analytic :=
    fun z => g.val (P.map (h.val.symm z))
  let χ : Coordinates K.ambient.analytic → Coordinates C.ambient.analytic :=
    fun z => g.val (P.map (Q.map (e.val.symm z)))
  have hφ : AnalyticAt ℂ φ (e.val y) := by
    apply Q.holomorphic e h
    refine ⟨e.val.map_source he, ?_⟩
    simpa only [Set.mem_preimage, e.val.left_inv he] using hh
  have hφval : φ (e.val y) = h.val (Q.map y) := by
    dsimp only [φ]
    rw [e.val.left_inv he]
  have hψ : AnalyticAt ℂ ψ (φ (e.val y)) := by
    rw [hφval]
    apply P.holomorphic h g
    refine ⟨h.val.map_source hh, ?_⟩
    simpa only [Set.mem_preimage, h.val.left_inv hh] using hg
  have heq : (fun z => ψ (φ z)) =ᶠ[nhds (e.val y)] χ := by
    have hopen : IsOpen (e.val.target ∩ e.val.symm ⁻¹' Q.map ⁻¹' h.val.source) :=
      e.val.isOpen_inter_preimage_symm (h.val.open_source.preimage Q.map.hom.continuous)
    have hy : e.val y ∈ e.val.target ∩ e.val.symm ⁻¹' Q.map ⁻¹' h.val.source := by
      refine ⟨e.val.map_source he, ?_⟩
      simpa only [Set.mem_preimage, e.val.left_inv he] using hh
    filter_upwards [hopen.mem_nhds hy] with z hz
    dsimp only [ψ, φ, χ]
    rw [h.val.left_inv hz.2]
  change fderiv ℂ χ (e.val y) = _
  rw [← heq.fderiv_eq]
  change fderiv ℂ (ψ ∘ φ) (e.val y) =
    (fderiv ℂ ψ (h.val (Q.map y))).comp (fderiv ℂ φ (e.val y))
  rw [fderiv_comp (e.val y) hψ.differentiableAt hφ.differentiableAt, hφval]

/-- Composition of the existing logarithmic section maps, proved from
their coordinate formulas and the actual derivative chain rule. -/
theorem sections_compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K)
    (O : Opens C.ambient.analytic.space) (p : ℕ) :
    logPullbackSections (CompactLogPairMap.compose P Q) O p =
      (logPullbackSections Q (Opens.comap P.map.hom O) p).comp
        (logPullbackSections P O p) := by
  apply Eq.symm
  apply (Classical.choose_spec
    (exists_logPullbackSections (CompactLogPairMap.compose P Q) O p)).2
  intro a e g y hyO hyD he hg v
  obtain ⟨h, hhAtlas, hh⟩ := E.ambient.analytic.covers (Q.map y)
  let h' : Chart E.ambient.analytic := ⟨h, hhAtlas⟩
  have hyE : Q.map y ∈ E.divisor.analytic.openComplement := by
    change Q.map y ∉ E.divisor.analytic.support
    intro hD
    have hyK : y ∈ K.divisor.analytic.support := by
      rw [← Q.boundary]
      exact hD
    exact hyD hyK
  have hQ := (Classical.choose_spec
    (exists_logPullbackSections Q (Opens.comap P.map.hom O) p)).1
    (logPullbackSections P O p a) e h' y hyO hyD he hh v
  have hP := (Classical.choose_spec (exists_logPullbackSections P O p)).1
    a h' g (Q.map y) hyO hyE hh hg
      (fun j => fderiv ℂ (fun z => h'.val (Q.map (e.val.symm z))) (e.val y) (v j))
  change (logPullbackSections Q (Opens.comap P.map.hom O) p
      (logPullbackSections P O p a)).val.val e (e.val y) v =
    (logPullbackSections P O p a).val.val h' (h'.val (Q.map y))
      (fun j => fderiv ℂ (fun z => h'.val (Q.map (e.val.symm z))) (e.val y) (v j)) at hQ
  change (logPullbackSections P O p a).val.val h' (h'.val (Q.map y))
      (fun j => fderiv ℂ (fun z => h'.val (Q.map (e.val.symm z))) (e.val y) (v j)) =
    a.val.val g (g.val (P.map (Q.map y)))
      (fun j => fderiv ℂ (fun z => g.val (P.map (h'.val.symm z))) (h'.val (Q.map y))
        (fderiv ℂ (fun z => h'.val (Q.map (e.val.symm z))) (e.val y) (v j))) at hP
  change (logPullbackSections Q (Opens.comap P.map.hom O) p
      (logPullbackSections P O p a)).val.val e (e.val y) v = _
  rw [hQ, hP]
  change a.val.val g (g.val (P.map (Q.map y)))
      (fun j => fderiv ℂ (fun z => g.val (P.map (h'.val.symm z))) (h'.val (Q.map y))
        (fderiv ℂ (fun z => h'.val (Q.map (e.val.symm z))) (e.val y) (v j))) =
    a.val.val g (g.val (P.map (Q.map y)))
      (fun j => fderiv ℂ (fun z => g.val (P.map (Q.map (e.val.symm z)))) (e.val y) (v j))
  apply congrArg (fun w : Fin p → Coordinates C.ambient.analytic =>
    a.val.val g (g.val (P.map (Q.map y))) w)
  funext j
  exact congrArg (fun d : Coordinates K.ambient.analytic →L[ℂ]
      Coordinates C.ambient.analytic => d (v j))
    (coordinate_derivative_comp P Q e h' g y he hh hg).symm

end LogPullbackCoherence
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
