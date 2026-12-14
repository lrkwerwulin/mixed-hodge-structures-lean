import CodexAIGCSec02ResidueRegularGerm
import CodexAIGCSec02ResidueAmbientExtension
import CodexAIGCSec02ResidueLeftLogWedge
import CodexAIGCSec02ResidueFoundation
import CodexAIGCHolomorphicChartRealization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace

namespace CodexAIGC.Sec02ResidueLocalLift

open MixedHodge.PetersSteenbrink.Ch04
open Sec02OrderedResidueSlice Sec02ResidueCoordinateContraction Sec02ResidueSimplePole
open Sec02PointwiseResidueRestriction Sec02ResiduePointValue Sec02ResidueTailWeight
open ComplexAnalysis

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ}

private abbrev M := intersectionModel D I
private abbrev Y := (M (D := D) (I := I)).analytic

set_option maxHeartbeats 550000 in
private theorem left_wedge_value {x : intersectionSpace D I} {U : Opens X.space}
    (c : IntersectionAdaptedChart D I x) (b : HolomorphicForm X U q) (z : Coordinates X) :
    contract (q := q) (normal c) (ambientEmbedding c)
      (Sec02ResidueSaturatedWeight.scaledExpression (logCoordinateScaling (normalIndices (bound c)) z)
        (Sec02ResidueLeftLogWedge.expression c.adapted b (fun i : Fin I.card => Fin.castLE c.enough i)) z) =
      (b.val c.adapted.chart z).compContinuousLinearMap (ambientEmbedding c) := by
  let F := ambientEmbedding c
  let S := normalIndices (bound c)
  let T := logCoordinateScaling S z
  let L (i : Fin I.card) : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.castLE (bound c) i)
  have hT (v : Coordinates (Y (D := D) (I := I))) : T (F v) = F v := by
    funext i
    change logCoordinateScaling S z (F v) i = F v i
    rw [logCoordinateScaling_apply]
    by_cases hi : i ∈ S
    · let j : Fin I.card := ⟨i.val, (mem_normalIndices (bound c) i).mp hi⟩
      have hij : i = Fin.castLE (bound c) j := Fin.ext rfl
      have hzero : F v i = 0 := hij.symm ▸ Sec02ResidueNormalizedGerm.tangent_normal_zero c v j
      rw [if_pos hi, hzero, mul_zero]
    · rw [if_neg hi, one_mul]
  have hn (i j : Fin I.card) (hij : i ≠ j) : L i (normal c j) = 0 := by
    have hne : Fin.castLE (bound c) i ≠ Fin.castLE (bound c) j := fun h =>
      hij (Fin.ext (congrArg (fun k : Fin X.dimension => k.val) h))
    change (Pi.single (Fin.castLE (bound c) j) 1 : Coordinates X) (Fin.castLE (bound c) i) = 0
    rw [Pi.single_eq_of_ne hne]
  have hL (i : Fin I.card) : L i (normal c i) = 1 := by
    change (Pi.single (Fin.castLE (bound c) i) 1 : Coordinates X) (Fin.castLE (bound c) i) = 1
    exact Pi.single_eq_same _ _
  rw [Sec02ResidueLeftLogWedge.scaled_expression]
  apply ContinuousAlternatingMap.ext
  intro v
  change Sec02ResidueNormalInsertion.prependAll
      ((b.val c.adapted.chart z).compContinuousLinearMap T) L
      (Fin.append (normal c) (fun j => F (v j))) = b.val c.adapted.chart z (fun j => F (v j))
  rw [Sec02ResidueNormalInsertion.prependAll_apply_append _ L (normal c) (fun j => F (v j)) hn
    (fun i j => Sec02ResidueNormalizedGerm.tangent_normal_zero c (v j) i)]
  simp only [hL, Finset.prod_const_one, one_mul, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have htangent : T ∘ (fun j : Fin q => F (v j)) = fun j => F (v j) :=
    funext fun j => hT (v j)
  rw [htangent]

set_option maxHeartbeats 800000 in
/-- The lift can be taken to be the left wedge supported on exactly
the ordered branches of the chosen intersection. -/
theorem exists_near_displayed {V : Opens X.space}
    (b : HolomorphicForm (Y (D := D) (I := I)) (stratumOpen D I V) q)
    (y : (Y (D := D) (I := I)).space) (hy : y ∈ stratumOpen D I V) :
    ∃ U : Opens X.space, ∃ hUV : U ≤ V, (M (D := D) (I := I)).map y ∈ U ∧
      ∃ (c : IntersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
        (hsrc : (U : Set X.space) ⊆ c.adapted.chart.val.source)
        (B : HolomorphicForm X U q),
        residueSections D I q U
          (Sec02ResidueLeftLogWedge.weightSection c.adapted hsrc B (Fin.castLE c.enough)).val =
          ordinaryToLogSections (intersectionBoundary D I).divisor
          (stratumOpen D I U) q (formRestrict (Y (D := D) (I := I)) (stratumRestriction D I hUV) q b) := by
  classical
  let c := Classical.choice (exists_intersectionAdaptedChart D I ((M (D := D) (I := I)).underlying y))
  obtain ⟨U, hyU, hUV, hsrc, B, hB⟩ := Sec02ResidueAmbientExtension.exists_extension b y hy c
  let J (i : Fin I.card) : Fin c.adapted.branches := Fin.castLE c.enough i
  let a := Sec02ResidueLeftLogWedge.weightSection c.adapted hsrc B J
  refine ⟨U, hUV, hyU, c, hsrc, B, ?_⟩
  let h := Sec02ResidueDifferential.derivativeLaw D I q U
  have hchosen : residueSections D I q U = Sec02ResidueLogarithmicSections.linear D I q U h :=
    Sec02ResidueLocalNumerator.uniqueness D I q U _ _
      (residueSections_local_formula D I q U) (Sec02ResidueLogarithmicSections.law D I q U h)
  rw [hchosen]
  apply Subtype.ext
  let e := chart c
  let U₀ := stratumOpen D I U
  let W := cleanOpen D I U
  change Sec02ResidueCleanHolomorphic.cleanSection a.val =
    formRestrict (Y (D := D) (I := I)) (show (W : Set (Y (D := D) (I := I)).space) ⊆ U₀ from inter_subset_left) q
      (formRestrict (Y (D := D) (I := I)) (stratumRestriction D I hUV) q b)
  have hW : (W : Set (Y (D := D) (I := I)).space) ⊆ e.val.source := by
    intro t ht
    have htU : t ∈ U₀ := inter_subset_left ht
    exact (source_iff c t).mpr (hsrc htU)
  apply HolomorphicChartRealization.ext_on_chart e hW
  intro z hz
  let t := e.val.symm z
  have ht : t ∈ W := interior_subset hz.2
  have hs : t ∈ e.val.source := e.val.map_target hz.1
  have htz : e.val t = z := e.val.right_inv hz.1
  have hzU : z ∈ chartDomain (Y (D := D) (I := I)) U₀ e := ⟨hz.1, interior_mono inter_subset_left hz.2⟩
  let E := Sec02ResidueLeftLogWedge.expression c.adapted B J
  have heval : ∀ w ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.adapted.chart,
      a.val.val.val c.adapted.chart w = E.evaluate w :=
    LogarithmicExpressionSections.evaluate c.adapted hsrc E
  have hFormula := Sec02ResidueRegularGerm.expression_value_of_chart c a.val t ht hs E heval
  dsimp only at hFormula
  rw [htz, left_wedge_value c B] at hFormula
  have ha : c.adapted.chart.val ((M (D := D) (I := I)).map t) = ambientEmbedding c z :=
    (ambient_coordinate c t hs).trans (congrArg (ambientEmbedding c) htz)
  have hBt := hB t ht.1
  rw [ha, htz] at hBt
  change raw a.val e z = (if z ∈ chartDomain (Y (D := D) (I := I)) W e then
    (if z ∈ chartDomain (Y (D := D) (I := I)) U₀ e then b.val e z else 0) else 0)
  rw [if_pos hz, if_pos hzU]
  exact hFormula.symm.trans hBt

/-- Near each point of the chosen stratum, every ordinary section is the
residue of a local section of the original weight-|I| submodule. -/
theorem exists_near {V : Opens X.space}
    (b : HolomorphicForm (Y (D := D) (I := I)) (stratumOpen D I V) q)
    (y : (Y (D := D) (I := I)).space) (hy : y ∈ stratumOpen D I V) :
    ∃ U : Opens X.space, ∃ hUV : U ≤ V, (M (D := D) (I := I)).map y ∈ U ∧
      ∃ a : logWeightSubmodule D U (I.card + q) I.card,
        residueSections D I q U a.val = ordinaryToLogSections (intersectionBoundary D I).divisor
          (stratumOpen D I U) q (formRestrict (Y (D := D) (I := I)) (stratumRestriction D I hUV) q b) := by
  obtain ⟨U, hUV, hyU, c, hsrc, B, h⟩ := exists_near_displayed b y hy
  exact ⟨U, hUV, hyU, Sec02ResidueLeftLogWedge.weightSection c.adapted hsrc B (Fin.castLE c.enough), h⟩

set_option maxHeartbeats 570000 in
/-- The local lifts exist at every ambient point, including points with
an open neighborhood disjoint from the chosen closed stratum. -/
theorem exists_near_ambient_cases {V : Opens X.space}
    (b : HolomorphicForm (Y (D := D) (I := I)) (stratumOpen D I V) q)
    (x : X.space) (hx : x ∈ V) :
    ∃ U : Opens X.space, ∃ hUV : U ≤ V, x ∈ U ∧
      ∃ a : logWeightSubmodule D U (I.card + q) I.card,
        residueSections D I q U a.val = ordinaryToLogSections (intersectionBoundary D I).divisor
          (stratumOpen D I U) q (formRestrict (Y (D := D) (I := I)) (stratumRestriction D I hUV) q b) ∧
        (a = 0 ∨ ∃ (t : intersectionSpace D I) (c : IntersectionAdaptedChart D I t)
          (hsrc : (U : Set X.space) ⊆ c.adapted.chart.val.source) (B : HolomorphicForm X U q),
          a = Sec02ResidueLeftLogWedge.weightSection c.adapted hsrc B (Fin.castLE c.enough)) := by
  classical
  by_cases hxI : x ∈ intersectionSet D I
  · let xt : intersectionSpace D I := ⟨x, hxI⟩
    let y := (M (D := D) (I := I)).underlying.symm xt
    have h : (M (D := D) (I := I)).map y = x := by
      change ((M (D := D) (I := I)).underlying y).val = xt.val
      exact congrArg Subtype.val ((M (D := D) (I := I)).underlying.apply_symm_apply xt)
    have hy : y ∈ stratumOpen D I V := by
      change (M (D := D) (I := I)).map y ∈ V
      rwa [h]
    obtain ⟨U, hUV, hyU, c, hsrc, B, ha⟩ := exists_near_displayed b y hy
    let a := Sec02ResidueLeftLogWedge.weightSection c.adapted hsrc B (Fin.castLE c.enough)
    exact ⟨U, hUV, h ▸ hyU, a, ha, Or.inr ⟨_, c, hsrc, B, rfl⟩⟩
  · let W : Opens X.space := ⟨(intersectionSet D I)ᶜ, (intersectionSet_closed D I).isOpen_compl⟩
    let U := V ⊓ W
    let hUV : U ≤ V := inf_le_left
    let b₀ := formRestrict (Y (D := D) (I := I)) (stratumRestriction D I hUV) q b
    have hbot : stratumOpen D I U = ⊥ := by
      apply le_bot_iff.mp
      intro t ht
      have h : (M (D := D) (I := I)).map t ∈ U := ht
      exact (h.2 ((M (D := D) (I := I)).underlying t).property).elim
    have hb₀ : b₀ = 0 := by
      apply Subtype.ext
      funext e z
      have hz : z ∉ chartDomain (Y (D := D) (I := I)) (stratumOpen D I U) e := by
        intro hz
        have ht : e.val.symm z ∈ stratumOpen D I U := interior_subset hz.2
        rw [hbot] at ht
        exact ht
      exact b₀.property.1.1 e z hz
    refine ⟨U, hUV, ⟨hx, hxI⟩, 0, ?_, Or.inl rfl⟩
    change residueSections D I q U 0 = ordinaryToLogSections (intersectionBoundary D I).divisor
      (stratumOpen D I U) q b₀
    rw [hb₀, map_zero, map_zero]

theorem exists_near_ambient {V : Opens X.space}
    (b : HolomorphicForm (Y (D := D) (I := I)) (stratumOpen D I V) q)
    (x : X.space) (hx : x ∈ V) :
    ∃ U : Opens X.space, ∃ hUV : U ≤ V, x ∈ U ∧
      ∃ a : logWeightSubmodule D U (I.card + q) I.card,
        residueSections D I q U a.val = ordinaryToLogSections (intersectionBoundary D I).divisor
          (stratumOpen D I U) q (formRestrict (Y (D := D) (I := I)) (stratumRestriction D I hUV) q b) := by
  obtain ⟨U, hUV, hxU, a, ha, _⟩ := exists_near_ambient_cases b x hx
  exact ⟨U, hUV, hxU, a, ha⟩

#print axioms exists_near_displayed
#print axioms exists_near
#print axioms exists_near_ambient_cases
#print axioms exists_near_ambient

end CodexAIGC.Sec02ResidueLocalLift
