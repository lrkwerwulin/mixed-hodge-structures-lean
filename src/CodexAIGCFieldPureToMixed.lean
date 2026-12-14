import CodexAIGCFieldMixedDualHelpers
import CodexAIGCFieldPureSubquotients
import CodexAIGCPureToMixed

/-! A fixed-weight pure structure over an actual real coefficient field gives
the concentrated mixed structure. The graded purity is proved using the
actual full-space quotient and its scalar extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def fieldGradedTopBotEquiv : GradedQuotient (⊤ : Submodule K V) ⊥ ≃ₗ[K] V :=
  ((relativeSubspace (⊤ : Submodule K V) ⊥).quotEquivOfEqBot (by simp)).trans
    Submodule.topEquiv

def fieldRelativeHodge (P Q : Submodule K V)
    (F : DecreasingFiltration ℂ (FieldComplexification.Carrier (K := K) V)) :
    DecreasingFiltration ℂ (FieldComplexification.Carrier (K := K) (GradedQuotient P Q)) :=
  (F.comap (P.subtype.baseChange ℂ) (field_tensorSubspaceEmbedding_injective P)).map
    ((gradedClass P Q).baseChange ℂ)
    (LinearMap.baseChange_surjective ℂ (relativeSubspace P Q).mkQ_surjective)

omit [FiniteDimensional K V] in
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldRelativeHodge_top_bot_step
    (F : DecreasingFiltration ℂ (FieldComplexification.Carrier (K := K) V)) (p : ℤ) :
    (fieldRelativeHodge ⊤ ⊥ F).step p =
      (F.step p).comap (fieldGradedTopBotEquiv.baseChange K ℂ _ V).toLinearMap := by
  have hsquare :
      (fieldGradedTopBotEquiv.baseChange K ℂ _ V).toLinearMap.comp
        ((gradedClass (⊤ : Submodule K V) ⊥).baseChange ℂ) =
      ((⊤ : Submodule K V).subtype.baseChange ℂ) := by
    ext
    rfl
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (fieldGradedTopBotEquiv.baseChange K ℂ _ V).toLinearMap
      ((gradedClass (⊤ : Submodule K V) ⊥).baseChange ℂ y) ∈ F.step p
    rw [← LinearMap.comp_apply, hsquare]
    exact hy
  · intro hx
    obtain ⟨y, rfl⟩ := LinearMap.baseChange_surjective ℂ
      (relativeSubspace (⊤ : Submodule K V) ⊥).mkQ_surjective x
    refine ⟨y, ?_, rfl⟩
    change ((⊤ : Submodule K V).subtype.baseChange ℂ) y ∈ F.step p
    change (fieldGradedTopBotEquiv.baseChange K ℂ _ V).toLinearMap
      ((gradedClass (⊤ : Submodule K V) ⊥).baseChange ℂ y) ∈ F.step p at hx
    rw [← LinearMap.comp_apply, hsquare] at hx
    exact hx

theorem fieldRelativeHodge_pure_top_bot {k : ℤ}
    (H : FieldPureHodgeStructure K V k) :
    IsFieldPure k (fieldRelativeHodge ⊤ ⊥ H.hodge) := by
  intro p
  rw [fieldRelativeHodge_top_bot_step, fieldRelativeHodge_top_bot_step]
  exact (H.transport fieldGradedTopBotEquiv).opposed p

theorem fieldRelativeHodge_pure_of_top_bot {k : ℤ}
    (H : FieldPureHodgeStructure K V k) (P Q : Submodule K V)
    (hP : P = ⊤) (hQ : Q = ⊥) : IsFieldPure k (fieldRelativeHodge P Q H.hodge) := by
  subst P
  subst Q
  exact fieldRelativeHodge_pure_top_bot H

theorem isFieldPure_of_subsingleton {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [Subsingleton U]
    (F : DecreasingFiltration ℂ (FieldComplexification.Carrier (K := K) U)) (n : ℤ) :
    IsFieldPure n F := by
  intro p
  have hP : F.step p = ⊥ := Subsingleton.elim _ _
  have hQ : FieldComplexification.conjSubmodule (F.step (n-p+1)) = ⊤ :=
    Subsingleton.elim _ _
  rw [hP, hQ]
  exact isCompl_bot_top

namespace FieldPureHodgeStructure
variable {k : ℤ}

def toMixed (H : FieldPureHodgeStructure K V k) : FieldMixedHodgeStructure K V where
  weight := IncreasingFiltration.concentrated k
  hodge := H.hodge
  graded_pure := by
    intro n
    apply isRealPure_of_isFieldPure
    by_cases hn : n = k
    · subst n
      change IsFieldPure k (fieldRelativeHodge
        ((IncreasingFiltration.concentrated (K := K) (V := V) k).step k)
        ((IncreasingFiltration.concentrated (K := K) (V := V) k).step (k-1)) H.hodge)
      apply fieldRelativeHodge_pure_of_top_bot H <;>
        simp [IncreasingFiltration.concentrated]
    · have hz : Subsingleton
          ((IncreasingFiltration.concentrated (K := K) (V := V) k).Graded n) := by
        by_cases hlt : n < k
        · change Subsingleton (GradedQuotient
            ((IncreasingFiltration.concentrated (K := K) (V := V) k).step n)
            ((IncreasingFiltration.concentrated (K := K) (V := V) k).step (n-1)))
          simp only [IncreasingFiltration.concentrated_step, hlt, if_true]
          infer_instance
        · have hprev : ¬ n-1 < k := by omega
          change Subsingleton (GradedQuotient
            ((IncreasingFiltration.concentrated (K := K) (V := V) k).step n)
            ((IncreasingFiltration.concentrated (K := K) (V := V) k).step (n-1)))
          simp only [IncreasingFiltration.concentrated_step, hlt, hprev, if_false]
          exact Submodule.Quotient.subsingleton_iff.mpr (by simp [relativeSubspace])
      letI := hz
      exact isFieldPure_of_subsingleton _ n

@[simp] theorem toMixed_hodge_step (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    H.toMixed.hodge.step p = H.hodge.step p := rfl
end FieldPureHodgeStructure

namespace FieldPureHodgeMorphism
variable {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {k : ℤ} {H : FieldPureHodgeStructure K V k} {G : FieldPureHodgeStructure K U k}

def toMixed (f : FieldPureHodgeMorphism H G) : FieldMixedHodgeMorphism H.toMixed G.toMixed where
  linear := f.linear
  weight_preserves := by
    intro n
    change (if n < k then (⊥ : Submodule K V) else ⊤).map f.linear ≤
      if n < k then (⊥ : Submodule K U) else ⊤
    by_cases h : n < k <;> simp [h]
  hodge_preserves := f.preserves

@[simp] theorem toMixed_linear (f : FieldPureHodgeMorphism H G) :
    f.toMixed.linear = f.linear := rfl
end FieldPureHodgeMorphism
end CodexAIGC.MixedHodge
