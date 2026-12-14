import CodexAIGCLogarithmicWeightLocalExact
import CodexAIGCLogWeightPresheafInclusion
import CodexAIGCPresheafCokernelExtendNat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightPositiveExact

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04 LogWeightPresheafComplex LogarithmicWeightLocalExact

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev MonotoneSections : Prop :=
  ∀ {l u : ℤ}, l ≤ u → ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
    LogWeightMembership D V p l a → LogWeightMembership D V p u a

private abbrev LocalDifferentiability (m : ℕ) : Prop :=
  ∀ {x : X.space} (c : AdaptedChart D.component x), DifferentiableExpressions c m

private abbrev LocalDerivativePresentation (m : ℕ) : Prop :=
  ∀ {x : X.space} (c : AdaptedChart D.component x), DerivativeExpressions c m

/-- The positive logarithmic weight grade is exact above its weight.
Its inputs are the already constructed native weight differential,
inclusions, and their expression-level evaluations in adapted charts. -/
theorem homology_zero (m : ℕ) (n : ℤ) (hn : ((m+1 : ℕ) : ℤ) < n)
    (hD : ∀ j, ClosedUnderDerivative D j) (hW : MonotoneSections D)
    (hDiff : LocalDifferentiability D m) (hDeriv : LocalDerivativePresentation D m) :
    IsZero (((logWeight D).graded ((m+1 : ℕ) : ℤ)).homology n) := by
  let u : ℤ := ((m+1 : ℕ) : ℤ)
  let l : ℤ := (m : ℤ)
  have hlu : l ≤ u := by dsimp only [l,u]; omega
  have hlu' : u-1 = l := by dsimp only [l,u]; omega
  let A := natComplex D l (hD l)
  let B := natComplex D u (hD u)
  let i := natMap D (hD l) (hD u) (hW hlu)
  let j := intMap D (hD l) (hD u) (hW hlu)
  let aι := LogWeightPresheafInclusion.inclusion D l (hD l)
  let bι := LogWeightPresheafInclusion.inclusion D u (hD u)
  have haι (j : ℤ) : imageSubobject (aι.f j) = imageSubobject ((logWeightSubcomplex D (u-1)).arrow.f j) := by
    rw [hlu']
    exact LogWeightPresheafInclusion.image_eq D l (hD l) j
  have hbι (j : ℤ) : imageSubobject (bι.f j) = imageSubobject ((logWeightSubcomplex D u).arrow.f j) :=
    LogWeightPresheafInclusion.image_eq D u (hD u) j
  obtain ⟨e⟩ := LogWeightQuotientTransport.grade_iso D u j aι bι haι hbι
    (LogWeightPresheafInclusion.inclusion_comp D (hD l) (hD u) (hW hlu))
  obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  cases r with
  | zero => omega
  | succ p =>
    have hp : m+1 ≤ p := by omega
    have hExact : ((LogWeightQuotientTransport.sectionsToSheaf X).obj (cokernel j)).ExactAt
        ((p+1 : ℕ) : ℤ) := by
      apply PresheafCokernelExtendNat.exactAt i p
      intro U x hx a ha
      obtain ⟨v,hv⟩ := ha
      let a₀ : logWeightSubmodule D U (p+1) u := a
      let v₀ : logWeightSubmodule D U (p+1+1) l := v
      have heq := congrArg (fun t : logWeightSubmodule D U (p+1+1) u => t.val) hv
      change (((i.f (p+1+1)).app (op U) v₀ : logWeightSubmodule D U (p+1+1) u).val) =
        (((B.d (p+1) (p+1+1)).app (op U) a₀ : logWeightSubmodule D U (p+1+1) u).val) at heq
      rw [inclusion_value D (hD l) (hD u) (hW hlu) (p+1+1) U v₀,
        differential_value D u (hD u) (p+1) U a₀] at heq
      have had : LogWeightMembership D U (p+1+1) l (logFormDerivative D U (p+1) a₀.val) :=
        heq ▸ v₀.property
      let c := Classical.choice (D.adapted x)
      obtain ⟨V,hxV,hVU,b,hb,hres⟩ := local_lift_succ c hp U hx a₀.val a₀.property had (hDiff c) (hDeriv c)
      let b₀ : logWeightSubmodule D V p u := ⟨b,hb⟩
      let z₀ : logWeightSubmodule D V (p+1) l :=
        ⟨logFormRestrict D hVU (p+1) a₀.val - logFormDerivative D V p b,hres⟩
      refine ⟨V,hxV,hVU,b₀,z₀,?_⟩
      apply Subtype.ext
      let ar : logWeightSubmodule D V (p+1) u := (B.X (p+1)).map (homOfLE hVU).op a₀
      let db : logWeightSubmodule D V (p+1) u := (B.d p (p+1)).app (op V) b₀
      change (ar - db).val = (((i.f (p+1)).app (op V) z₀ : logWeightSubmodule D V (p+1) u).val)
      have hsub : (ar - db).val = ar.val - db.val :=
        map_sub (logWeightSubmodule D V (p+1) u).subtype ar db
      rw [hsub, inclusion_value D (hD l) (hD u) (hW hlu) (p+1) V z₀]
      change logFormRestrict D hVU (p+1) a₀.val -
          (((B.d p (p+1)).app (op V) b₀ : logWeightSubmodule D V (p+1) u).val) = z₀.val
      rw [differential_value D u (hD u) p V b₀]
    let F := homologyFunctor (ModuleSheaf ℂ X.space) (.up ℤ) ((p+1 : ℕ) : ℤ)
    exact hExact.isZero_homology.of_iso (F.mapIso e).symm

#print axioms homology_zero

end CodexAIGC.LogWeightPositiveExact
