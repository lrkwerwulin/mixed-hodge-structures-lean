import CodexAIGCFieldPureDecomposition

/-! Actual quotient classes identify a Hodge component with the corresponding
graded Hodge filtration. No dimension equality is a definition field. -/
noncomputable section
namespace CodexAIGC.MixedHodge

section ComplementQuotient
variable {L M : Type*} [Field L] [AddCommGroup M] [Module L M]

def complementGradedMap (P Q A : Submodule L M) (hAP : A ≤ P) :
    A →ₗ[L] GradedQuotient P Q :=
  (gradedClass P Q).comp (A.inclusion hAP)

theorem complementGradedMap_bijective (P Q A : Submodule L M)
    (hAP : A ≤ P) (hs : P = Q ⊔ A) (hd : Disjoint Q A) :
    Function.Bijective (complementGradedMap P Q A hAP) := by
  constructor
  · intro x y hxy
    have hz : gradedClass P Q (A.inclusion hAP (x-y)) = 0 := by
      change gradedClass P Q (A.inclusion hAP x) =
        gradedClass P Q (A.inclusion hAP y) at hxy
      rw [map_sub, map_sub, hxy, sub_self]
    have hQ : (x-y : A).val ∈ Q :=
      (Submodule.Quotient.mk_eq_zero (relativeSubspace P Q)).mp hz
    have hA : (x-y : A).val ∈ A := (x-y).property
    exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ hQ hA))
  · intro z
    obtain ⟨x, rfl⟩ := (relativeSubspace P Q).mkQ_surjective z
    have hx : x.val ∈ Q ⊔ A := by rw [← hs]; exact x.property
    obtain ⟨q, hq, a, ha, hqa⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨a,ha⟩, ?_⟩
    apply (Submodule.Quotient.eq (relativeSubspace P Q)).mpr
    change a-x.val ∈ Q
    have he : a-x.val = -q := by rw [← hqa]; abel
    rw [he]
    exact Q.neg_mem hq

def complementGradedEquiv (P Q A : Submodule L M)
    (hAP : A ≤ P) (hs : P = Q ⊔ A) (hd : Disjoint Q A) :
    A ≃ₗ[L] GradedQuotient P Q :=
  LinearEquiv.ofBijective (complementGradedMap P Q A hAP)
    (complementGradedMap_bijective P Q A hAP hs hd)

end ComplementQuotient

namespace FieldPureHodgeStructure
open FieldComplexification
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℤ}

def componentGradedEquiv (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    H.component p (k-p) ≃ₗ[ℂ]
      GradedQuotient (H.hodge.step p) (H.hodge.step (p+1)) :=
  complementGradedEquiv _ _ _ (H.component_le_step p (k-p))
    (H.step_split p) (H.step_component_disjoint p)

@[simp] theorem componentGradedEquiv_apply (H : FieldPureHodgeStructure K V k)
    (p : ℤ) (x : H.component p (k-p)) :
    H.componentGradedEquiv p x = gradedClass _ _
      ((H.component p (k-p)).inclusion (H.component_le_step p (k-p)) x) := rfl

theorem component_finrank_eq_graded (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    Module.finrank ℂ (H.component p (k-p)) =
      Module.finrank ℂ (GradedQuotient (H.hodge.step p) (H.hodge.step (p+1))) :=
  (H.componentGradedEquiv p).finrank_eq

end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
