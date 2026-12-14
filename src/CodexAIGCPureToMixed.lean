import CodexAIGCTateTwist
import CodexAIGCPureMorphisms

/-! Pure rational Hodge structures as mixed structures with one weight. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The rational quotient of the full space by zero identifies canonically with the space. -/
def gradedTopBotEquiv : GradedQuotient (⊤ : Submodule ℚ V) ⊥ ≃ₗ[ℚ] V :=
  ((relativeSubspace (⊤ : Submodule ℚ V) ⊥).quotEquivOfEqBot (by simp)).trans
    Submodule.topEquiv

/-- Restriction and quotient on arbitrary numerator and denominator subspaces. -/
def relativeHodge (P Q : Submodule ℚ V) (F : DecreasingFiltration ℂ (Carrier V)) :
    DecreasingFiltration ℂ (Carrier (GradedQuotient P Q)) :=
  (F.comap (P.subtype.baseChange ℂ) (tensorSubspaceEmbedding_injective P)).map
    (complexGradedProjection P Q) (complexGradedProjection_surjective P Q)

omit [FiniteDimensional ℚ V] in
/-- The full-space, zero-denominator induced filtration is the canonical pure transport. -/
theorem relativeHodge_top_bot_step (F : DecreasingFiltration ℂ (Carrier V)) (p : ℤ) :
    (relativeHodge ⊤ ⊥ F).step p =
      (F.step p).comap (gradedTopBotEquiv.baseChange ℚ ℂ _ V).toLinearMap := by
  have hsquare :
      (gradedTopBotEquiv.baseChange ℚ ℂ _ V).toLinearMap.comp (complexGradedProjection ⊤ ⊥) =
        ((⊤ : Submodule ℚ V).subtype.baseChange ℂ) := by
    ext
    rfl
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (gradedTopBotEquiv.baseChange ℚ ℂ _ V).toLinearMap (complexGradedProjection ⊤ ⊥ y) ∈ F.step p
    rw [← LinearMap.comp_apply, hsquare]
    exact hy
  · intro hx
    obtain ⟨y, rfl⟩ := complexGradedProjection_surjective (⊤ : Submodule ℚ V) ⊥ x
    refine ⟨y, ?_, rfl⟩
    change ((⊤ : Submodule ℚ V).subtype.baseChange ℂ) y ∈ F.step p
    change (gradedTopBotEquiv.baseChange ℚ ℂ _ V).toLinearMap (complexGradedProjection ⊤ ⊥ y) ∈ F.step p at hx
    rw [← LinearMap.comp_apply, hsquare] at hx
    exact hx

/-- Purity survives the canonical full-space quotient construction. -/
theorem relativeHodge_pure_top_bot {k : ℤ} (H : PureHodgeStructure V k) :
    IsPure k (relativeHodge ⊤ ⊥ H.hodge) := by
  intro p
  rw [relativeHodge_top_bot_step, relativeHodge_top_bot_step]
  exact (H.transport gradedTopBotEquiv).opposed p

/-- Purity for the same actual quotient, expressed without any dependent casts. -/
theorem relativeHodge_pure_of_top_bot {k : ℤ} (H : PureHodgeStructure V k)
    (P Q : Submodule ℚ V) (hP : P = ⊤) (hQ : Q = ⊥) :
    IsPure k (relativeHodge P Q H.hodge) := by
  subst P
  subst Q
  exact relativeHodge_pure_top_bot H

/-- Every filtration on a zero rational space is pure of every weight. -/
theorem isPure_of_subsingleton {U : Type*} [AddCommGroup U] [Module ℚ U]
    [Subsingleton U] (F : DecreasingFiltration ℂ (Carrier U)) (n : ℤ) : IsPure n F := by
  intro p
  have hP : F.step p = ⊥ := Subsingleton.elim _ _
  have hQ : conjSubmodule (F.step (n - p + 1)) = ⊤ := Subsingleton.elim _ _
  rw [hP, hQ]
  exact isCompl_bot_top

namespace PureHodgeStructure
variable {k : ℤ}

/-- A pure structure becomes mixed by concentrating its weight filtration at its weight. -/
def toMixed (H : PureHodgeStructure V k) : MixedHodgeStructure V where
  weight := IncreasingFiltration.concentrated k
  hodge := H.hodge
  graded_pure := by
    intro n
    by_cases hn : n = k
    · subst n
      change IsPure k (relativeHodge
        ((IncreasingFiltration.concentrated (K := ℚ) (V := V) k).step k)
        ((IncreasingFiltration.concentrated (K := ℚ) (V := V) k).step (k - 1)) H.hodge)
      apply relativeHodge_pure_of_top_bot H <;> simp [IncreasingFiltration.concentrated]
    · have hz : Subsingleton ((IncreasingFiltration.concentrated (K := ℚ) (V := V) k).Graded n) := by
        by_cases hlt : n < k
        · change Subsingleton (GradedQuotient
            ((IncreasingFiltration.concentrated (K := ℚ) (V := V) k).step n)
            ((IncreasingFiltration.concentrated (K := ℚ) (V := V) k).step (n - 1)))
          simp only [IncreasingFiltration.concentrated_step, hlt, if_true]
          infer_instance
        · have hprev : ¬ n - 1 < k := by omega
          change Subsingleton (GradedQuotient
            ((IncreasingFiltration.concentrated (K := ℚ) (V := V) k).step n)
            ((IncreasingFiltration.concentrated (K := ℚ) (V := V) k).step (n - 1)))
          simp only [IncreasingFiltration.concentrated_step, hlt, hprev, if_false]
          exact Submodule.Quotient.subsingleton_iff.mpr (by simp [relativeSubspace])
      letI := hz
      exact isPure_of_subsingleton _ n

end PureHodgeStructure

/-- The rational mixed Tate object; no integral lattice is included. -/
def rationalTateMixed (m : ℤ) : MixedHodgeStructure ℚ := (rationalTate m).toMixed

end CodexAIGC.MixedHodge




namespace CodexAIGC.MixedHodge
variable {V V' V'' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']

/-- Equality of the underlying linear maps determines a mixed morphism. -/
theorem mixedMorphism_ext_forPureEmbedding {A : MixedHodgeStructure V}
    {B : MixedHodgeStructure V'} {f g : MixedHodgeMorphism A B}
    (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

namespace PureHodgeMorphism
variable {k : ℤ} {H : PureHodgeStructure V k} {H' : PureHodgeStructure V' k}
  {H'' : PureHodgeStructure V'' k}

/-- A same-weight pure morphism preserves both filtrations of the associated mixed structures. -/
def toMixed (f : PureHodgeMorphism H H') : MixedHodgeMorphism H.toMixed H'.toMixed where
  linear := f.linear
  weight_preserves := by
    intro n
    change (if n < k then (⊥ : Submodule ℚ V) else ⊤).map f.linear ≤
      if n < k then (⊥ : Submodule ℚ V') else ⊤
    by_cases h : n < k <;> simp [h]
  hodge_preserves := f.preserves

@[simp] theorem toMixed_linear (f : PureHodgeMorphism H H') :
    f.toMixed.linear = f.linear := rfl

@[simp] theorem toMixed_id (H : PureHodgeStructure V k) :
    (id H).toMixed = MixedHodgeMorphism.id H.toMixed := by
  apply mixedMorphism_ext_forPureEmbedding
  rfl

@[simp] theorem toMixed_comp (g : PureHodgeMorphism H' H'')
    (f : PureHodgeMorphism H H') :
    (g.comp f).toMixed = g.toMixed.comp f.toMixed := by
  apply mixedMorphism_ext_forPureEmbedding
  rfl

/-- The embedding on morphisms is faithful. -/
theorem toMixed_injective : Function.Injective (toMixed (H := H) (H' := H')) := by
  intro f g h
  have hl : f.linear = g.linear := congrArg MixedHodgeMorphism.linear h
  cases f
  cases g
  cases hl
  rfl

/-- Every mixed morphism between these fixed-weight objects is the corresponding pure morphism. -/
def ofMixed (f : MixedHodgeMorphism H.toMixed H'.toMixed) : PureHodgeMorphism H H' where
  linear := f.linear
  preserves := f.hodge_preserves

@[simp] theorem toMixed_ofMixed (f : MixedHodgeMorphism H.toMixed H'.toMixed) :
    (ofMixed f).toMixed = f := by
  apply mixedMorphism_ext_forPureEmbedding
  rfl

@[simp] theorem ofMixed_toMixed (f : PureHodgeMorphism H H') : ofMixed f.toMixed = f := by
  cases f
  rfl

end PureHodgeMorphism

@[simp] theorem rationalTateMixed_weight_step (m n : ℤ) :
    (rationalTateMixed m).weight.step n = if n < -2 * m then ⊥ else ⊤ := rfl

@[simp] theorem rationalTateMixed_hodge_step (m p : ℤ) :
    (rationalTateMixed m).hodge.step p = if p ≤ -m then ⊤ else ⊥ := rfl

end CodexAIGC.MixedHodge


namespace CodexAIGC.MixedHodge
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Canonical rational graded identification when the numerator is full and denominator is zero. -/
def gradedEquivOfTopBot (P Q : Submodule ℚ V) (hP : P = ⊤) (hQ : Q = ⊥) :
    GradedQuotient P Q ≃ₗ[ℚ] V := by
  subst P
  subst Q
  exact gradedTopBotEquiv

/-- At its unique weight, the concentrated filtration has the original rational space as graded piece. -/
def concentratedGradedEquiv (k : ℤ) :
    (IncreasingFiltration.concentrated (K := ℚ) (V := V) k).Graded k ≃ₗ[ℚ] V :=
  gradedEquivOfTopBot _ _ (by simp [IncreasingFiltration.concentrated])
    (by simp [IncreasingFiltration.concentrated])

omit [FiniteDimensional ℚ V] in
/-- The original Hodge filtration is recovered through the actual graded comparison. -/
theorem relativeHodge_top_bot_transport_step (P Q : Submodule ℚ V)
    (hP : P = ⊤) (hQ : Q = ⊥) (F : DecreasingFiltration ℂ (Carrier V)) (p : ℤ) :
    (relativeHodge P Q F).step p =
      (F.step p).comap ((gradedEquivOfTopBot P Q hP hQ).baseChange ℚ ℂ _ V).toLinearMap := by
  subst P
  subst Q
  exact relativeHodge_top_bot_step F p

omit [FiniteDimensional ℚ V] in
/-- Compatibility of the concentrated graded piece with the original Hodge filtration. -/
theorem concentratedGraded_hodge_step (k : ℤ)
    (F : DecreasingFiltration ℂ (Carrier V)) (p : ℤ) :
    (inducedGradedHodge (IncreasingFiltration.concentrated k) F k).step p =
      (F.step p).comap ((concentratedGradedEquiv k).baseChange ℚ ℂ _ V).toLinearMap :=
  relativeHodge_top_bot_transport_step _ _ _ _ F p

end CodexAIGC.MixedHodge


