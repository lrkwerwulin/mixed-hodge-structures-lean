import CodexAIGCMixedStrictness
import CodexAIGCBifilteredStrictness
import Mathlib.Algebra.Exact.Basic

/-! Exactness descends to actual subspace quotients under the required strictness. -/
noncomputable section

namespace CodexAIGC.MixedHodge

section RelativeQuotients

variable {K V U T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T]

/-- The upper-step strictness of `f` and lower-step strictness of `g` give graded exactness. -/
theorem gradedMap_exact (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (P Q : Submodule K V) (P' Q' : Submodule K U)
    (P'' Q'' : Submodule K T) (hQ'P' : Q' ≤ P')
    (hfP : ∀ x, x ∈ P → f x ∈ P') (hfQ : ∀ x, x ∈ Q → f x ∈ Q')
    (hgP : ∀ x, x ∈ P' → g x ∈ P'') (hgQ : ∀ x, x ∈ Q' → g x ∈ Q'')
    (hsf : CodexAIGC.FilteredLinearMap.Strict f P P')
    (hsg : CodexAIGC.FilteredLinearMap.Strict g Q' Q'') :
    Function.Exact (gradedMap P Q P' Q' f hfP hfQ)
      (gradedMap P' Q' P'' Q'' g hgP hgQ) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    constructor
    · intro hy
      have hgy : g (x : U) ∈ Q'' := by
        exact (Submodule.Quotient.mk_eq_zero (relativeSubspace P'' Q'')).mp hy
      obtain ⟨u, hu, hgu⟩ := hsg.lift ⟨x, rfl⟩ hgy
      have hz : g ((x : U) - u) = 0 := by rw [map_sub, hgu, sub_self]
      have hzP : (x : U) - u ∈ P' := P'.sub_mem x.property (hQ'P' hu)
      obtain ⟨v, hv⟩ := (he _).mp hz
      obtain ⟨w, hw, hfw⟩ := hsf.lift ⟨v, hv⟩ hzP
      refine ⟨gradedClass P Q ⟨w, hw⟩, ?_⟩
      change (Submodule.Quotient.mk ⟨f w, hfP w hw⟩ : GradedQuotient P' Q') =
        Submodule.Quotient.mk x
      apply (Submodule.Quotient.eq _).mpr
      change f w - (x : U) ∈ Q'
      rw [hfw]
      simpa using Q'.neg_mem hu
    · rintro ⟨z, hz⟩
      rw [← hz]
      induction z using Submodule.Quotient.induction_on with
      | _ w =>
        apply (Submodule.Quotient.mk_eq_zero (relativeSubspace P'' Q'')).mpr
        change g (f (w : V)) ∈ Q''
        rw [he.apply_apply_eq_zero]
        exact Q''.zero_mem

theorem gradedMap_injective (f : V →ₗ[K] U) (P Q : Submodule K V)
    (P' Q' : Submodule K U)
    (hfP : ∀ x, x ∈ P → f x ∈ P') (hfQ : ∀ x, x ∈ Q → f x ∈ Q')
    (hf : Function.Injective f) (hs : CodexAIGC.FilteredLinearMap.Strict f Q Q') :
    Function.Injective (gradedMap P Q P' Q' f hfP hfQ) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
    have hfx : f (x : V) ∈ Q' :=
      (Submodule.Quotient.mk_eq_zero (relativeSubspace P' Q')).mp hz
    obtain ⟨u, hu, heu⟩ := hs.lift ⟨x, rfl⟩ hfx
    apply (Submodule.Quotient.mk_eq_zero (relativeSubspace P Q)).mpr
    change (x : V) ∈ Q
    simpa only [hf heu] using hu

theorem gradedMap_surjective (f : V →ₗ[K] U) (P Q : Submodule K V)
    (P' Q' : Submodule K U)
    (hfP : ∀ x, x ∈ P → f x ∈ P') (hfQ : ∀ x, x ∈ Q → f x ∈ Q')
    (hf : Function.Surjective f) (hs : CodexAIGC.FilteredLinearMap.Strict f P P') :
    Function.Surjective (gradedMap P Q P' Q' f hfP hfQ) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨u, hu, heu⟩ := hs.lift (hf x) x.property
    refine ⟨gradedClass P Q ⟨u, hu⟩, ?_⟩
    change Submodule.Quotient.mk ⟨f u, hfP u hu⟩ =
      (Submodule.Quotient.mk x : GradedQuotient P' Q')
    congr 1
    exact Subtype.ext heu

end RelativeQuotients

namespace DecreasingFiltration

variable {K V U T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T]

/-- The actual Hodge associated graded quotient `F^p / F^(p+1)`. -/
abbrev Graded (F : DecreasingFiltration K V) (p : ℤ) :=
  GradedQuotient (F.step p) (F.step (p + 1))

/-- A filtration-preserving linear map induces a map on Hodge graded quotients. -/
def gradedLinear (F : DecreasingFiltration K V) (G : DecreasingFiltration K U)
    (f : V →ₗ[K] U) (hf : F.Preserves G f) (p : ℤ) :
    F.Graded p →ₗ[K] G.Graded p :=
  gradedMap (F.step p) (F.step (p + 1)) (G.step p) (G.step (p + 1)) f
    (fun x hx => hf p ⟨x, hx, rfl⟩)
    (fun x hx => hf (p + 1) ⟨x, hx, rfl⟩)

theorem gradedLinear_exact (F : DecreasingFiltration K V)
    (G : DecreasingFiltration K U) (J : DecreasingFiltration K T)
    (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (hf : F.Preserves G f) (hg : G.Preserves J g)
    (he : Function.Exact f g)
    (hsf : ∀ p, CodexAIGC.FilteredLinearMap.Strict f (F.step p) (G.step p))
    (hsg : ∀ p, CodexAIGC.FilteredLinearMap.Strict g (G.step p) (J.step p)) (p : ℤ) :
    Function.Exact (F.gradedLinear G f hf p) (G.gradedLinear J g hg p) :=
  gradedMap_exact f g he (F.step p) (F.step (p + 1))
    (G.step p) (G.step (p + 1)) (J.step p) (J.step (p + 1))
    (G.antitone (by omega))
    (fun x hx => hf p ⟨x, hx, rfl⟩)
    (fun x hx => hf (p + 1) ⟨x, hx, rfl⟩)
    (fun x hx => hg p ⟨x, hx, rfl⟩)
    (fun x hx => hg (p + 1) ⟨x, hx, rfl⟩) (hsf p) (hsg (p + 1))

theorem gradedLinear_injective (F : DecreasingFiltration K V)
    (G : DecreasingFiltration K U) (f : V →ₗ[K] U) (hf : F.Preserves G f)
    (hi : Function.Injective f)
    (hs : ∀ p, CodexAIGC.FilteredLinearMap.Strict f (F.step p) (G.step p)) (p : ℤ) :
    Function.Injective (F.gradedLinear G f hf p) :=
  gradedMap_injective f _ _ _ _ _ _ hi (hs (p + 1))

theorem gradedLinear_surjective (F : DecreasingFiltration K V)
    (G : DecreasingFiltration K U) (f : V →ₗ[K] U) (hf : F.Preserves G f)
    (hi : Function.Surjective f)
    (hs : ∀ p, CodexAIGC.FilteredLinearMap.Strict f (F.step p) (G.step p)) (p : ℤ) :
    Function.Surjective (F.gradedLinear G f hf p) :=
  gradedMap_surjective f _ _ _ _ _ _ hi (hs p)

end DecreasingFiltration

/-- Scalar extension of an exact rational pair is exact on the actual complexification. -/
theorem complexification_exact {V U T : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup T] [Module ℚ T] (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) :
    Function.Exact (f.baseChange ℂ) (g.baseChange ℂ) := by
  simpa only [LinearMap.baseChange_eq_ltensor] using Module.Flat.lTensor_exact ℂ he

namespace PureHodgeMorphism

variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  {k : ℤ} {H : PureHodgeStructure V k} {H' : PureHodgeStructure U k}
  {H'' : PureHodgeStructure T k}

def hodgeGradedLinear (f : PureHodgeMorphism H H') (p : ℤ) :
    H.hodge.Graded p →ₗ[ℂ] H'.hodge.Graded p :=
  H.hodge.gradedLinear H'.hodge (f.linear.baseChange ℂ) f.preserves p

theorem hodgeGradedLinear_exact (f : PureHodgeMorphism H H')
    (g : PureHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear) (p : ℤ) :
    Function.Exact (f.hodgeGradedLinear p) (g.hodgeGradedLinear p) :=
  DecreasingFiltration.gradedLinear_exact H.hodge H'.hodge H''.hodge
    (f.linear.baseChange ℂ) (g.linear.baseChange ℂ) f.preserves g.preserves
    (complexification_exact f.linear g.linear he) f.strict_hodge_step g.strict_hodge_step p

end PureHodgeMorphism

namespace MixedHodgeMorphism

variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  {H : MixedHodgeStructure V} {H' : MixedHodgeStructure U}
  {H'' : MixedHodgeStructure T}

/-- The weight graded maps of an exact pair of mixed Hodge morphisms are exact. -/
theorem gradedLinear_exact (f : MixedHodgeMorphism H H') (g : MixedHodgeMorphism H' H'')
    (he : Function.Exact f.linear g.linear) (n : ℤ) :
    Function.Exact (f.gradedLinear n) (g.gradedLinear n) :=
  gradedMap_exact f.linear g.linear he
    (H.weight.step n) (H.weight.step (n - 1))
    (H'.weight.step n) (H'.weight.step (n - 1))
    (H''.weight.step n) (H''.weight.step (n - 1)) (H'.weight.predecessor_le n)
    (fun x hx => f.weight_preserves n ⟨x, hx, rfl⟩)
    (fun x hx => f.weight_preserves (n - 1) ⟨x, hx, rfl⟩)
    (fun x hx => g.weight_preserves n ⟨x, hx, rfl⟩)
    (fun x hx => g.weight_preserves (n - 1) ⟨x, hx, rfl⟩)
    (f.strict_weight_step n) (g.strict_weight_step (n - 1))

def hodgeGradedLinear (f : MixedHodgeMorphism H H') (p : ℤ) :
    H.hodge.Graded p →ₗ[ℂ] H'.hodge.Graded p :=
  H.hodge.gradedLinear H'.hodge (f.linear.baseChange ℂ) f.hodge_preserves p

/-- The Hodge graded maps of an exact pair of mixed morphisms are exact. -/
theorem hodgeGradedLinear_exact (f : MixedHodgeMorphism H H')
    (g : MixedHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear) (p : ℤ) :
    Function.Exact (f.hodgeGradedLinear p) (g.hodgeGradedLinear p) :=
  DecreasingFiltration.gradedLinear_exact H.hodge H'.hodge H''.hodge
    (f.linear.baseChange ℂ) (g.linear.baseChange ℂ) f.hodge_preserves g.hodge_preserves
    (complexification_exact f.linear g.linear he) f.strict_hodge_step g.strict_hodge_step p

def bigradedLinear (f : MixedHodgeMorphism H H') (n p : ℤ) :
    (H.graded n).hodge.Graded p →ₗ[ℂ] (H'.graded n).hodge.Graded p :=
  (f.graded n).hodgeGradedLinear p

/-- Exactness survives first taking weight graded pieces and then Hodge graded pieces. -/
theorem bigradedLinear_exact (f : MixedHodgeMorphism H H')
    (g : MixedHodgeMorphism H' H'') (he : Function.Exact f.linear g.linear) (n p : ℤ) :
    Function.Exact (f.bigradedLinear n p) (g.bigradedLinear n p) :=
  PureHodgeMorphism.hodgeGradedLinear_exact (f.graded n) (g.graded n)
    (f.gradedLinear_exact g he n) p

end MixedHodgeMorphism

end CodexAIGC.MixedHodge
