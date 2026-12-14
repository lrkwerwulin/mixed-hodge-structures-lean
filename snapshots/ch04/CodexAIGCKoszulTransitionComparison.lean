import CodexAIGCPetersSteenbrinkCh04Sec04Koszul

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulTransitionComparison

open NativeModuleSheaves NativeSheafCoefficients
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem prepend_eq {A : Type} {n : ℕ} (x : A) (f : Fin n → A) :
    prependFunction x f = Fin.cons x f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [prependFunction]

/-- Adding the factor one leaves the exact normalized comparison generator unchanged. -/
theorem value_transition (p q : ℕ) (hq : q ≤ p) (V : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X V) (y : Fin q → DivisorialGroupRationalRaw D V) :
    koszulPhiValue D (p+1) q V
      (fun j => prependFunction (1 : HolomorphicFunction X V) f
        (Fin.cast (by omega : (p+1)-q=(p-q)+1) j)) y =
      koszulPhiValue D p q V f y := by
  let e := finCongr (by omega : (p+1)-q=(p-q)+1)
  let g := prependFunction (1 : HolomorphicFunction X V) f
  have hp : (∏ j, g (e j)) = ∏ i, f i := by
    rw [Equiv.prod_comp e]
    change (∏ i, prependFunction (1 : HolomorphicFunction X V) f i) = _
    rw [prepend_eq, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
  unfold koszulPhiValue
  change _ • logCoefficientMultiply D V q (∏ j, g (e j)) _ = _
  rw [hp]

private theorem nat_comm (p : ℕ) :
    Classical.choose (exists_koszulTransitionNat D p) ≫
        Classical.choose (exists_koszulPhiNat D (p+1)) =
      Classical.choose (exists_koszulPhiNat D p) := by
  apply (Classical.choose_spec (exists_koszulPhiNat D p)).2
  intro q hq V f y
  let t := Classical.choose (exists_koszulTransitionNat D p)
  let b := Classical.choose (exists_koszulPhiNat D (p+1))
  change ((b.f q).hom.app (op V)).hom
      (((t.f q).hom.app (op V)).hom ((koszulModel D p).toKoszulTerms.pure q hq V f y)) = _
  rw [(Classical.choose_spec (exists_koszulTransitionNat D p)).1 q hq V f y,
    (Classical.choose_spec (exists_koszulPhiNat D (p+1))).1 q (by omega) V,
    value_transition D p q hq V f y]

set_option maxHeartbeats 600000 in
/-- The actual unit-prepending transition commutes with the original comparison. -/
theorem comm (p : ℕ) : koszulTransition D p ≫ koszulPhi D (p+1) = koszulPhi D p := by
  let E := ComplexShape.embeddingUpNat
  let K := (koszulModel D p).complex
  let K' := (koszulModel D (p+1)).complex
  let L := logarithmicDeRhamNat D
  let F := restrict X.space (algebraMap ℚ ℂ)
  let t := Classical.choose (exists_koszulTransitionNat D p)
  let a := Classical.choose (exists_koszulPhiNat D p)
  let b := Classical.choose (exists_koszulPhiNat D (p+1))
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn with j hj
    subst n
    have ht : (koszulTransition D p).f (j : ℤ) =
        (K.extendXIso E rfl).hom ≫ t.f j ≫ (K'.extendXIso E rfl).inv :=
      HomologicalComplex.extendMap_f t E rfl
    have ha : (koszulPhi D p).f (j : ℤ) =
        (K.extendXIso E rfl).hom ≫ a.f j ≫ F.map (L.extendXIso E rfl).inv :=
      (Classical.choose_spec (exists_koszulPhi D p)).1 j
    have hb : (koszulPhi D (p+1)).f (j : ℤ) =
        (K'.extendXIso E rfl).hom ≫ b.f j ≫ F.map (L.extendXIso E rfl).inv :=
      (Classical.choose_spec (exists_koszulPhi D (p+1))).1 j
    have hnat : t.f j ≫ b.f j = a.f j :=
      congrArg (fun g => g.f j) (nat_comm D p)
    change (koszulTransition D p).f (j : ℤ) ≫ (koszulPhi D (p+1)).f (j : ℤ) =
      (koszulPhi D p).f (j : ℤ)
    rw [ht, hb, ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change (K.extendXIso E rfl).hom ≫ t.f j ≫ b.f j ≫ F.map (L.extendXIso E rfl).inv =
      (K.extendXIso E rfl).hom ≫ a.f j ≫ F.map (L.extendXIso E rfl).inv
    rw [← Category.assoc (t.f j) (b.f j), hnat]
  · exact (K.isZero_extend_X E n (by
      intro j hj
      change (j : ℤ) = n at hj
      omega)).eq_of_src _ _

end CodexAIGC.KoszulTransitionComparison

#print axioms CodexAIGC.KoszulTransitionComparison.comm