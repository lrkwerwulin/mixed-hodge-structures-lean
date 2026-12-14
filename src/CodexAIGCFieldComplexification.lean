import CodexAIGCFieldMixedHodgeStructure
import CodexAIGCCoefficientFlatness

noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
abbrev Carrier (V : Type*) [AddCommGroup V] [Module K V] := ℂ ⊗[K] V
variable {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
abbrev conj : Carrier (K:=K) V ≃ₛₗ[starRingEnd ℂ] Carrier (K:=K) V := CoefficientRealification.conj
@[simp] theorem conj_tmul (z : ℂ) (v : V) : conj (z ⊗ₜ[K] v)=star z ⊗ₜ[K] v :=
  CoefficientRealification.conj_tmul z v
@[simp] theorem conj_conj (x : Carrier (K:=K) V) : conj (conj x)=x :=
  CoefficientRealification.conj_conj x
theorem conj_smul (z : ℂ) (x : Carrier (K:=K) V) : conj (z • x)=star z • conj x :=
  CoefficientRealification.conj.map_smulₛₗ z x
def conjSubmodule (P : Submodule ℂ (Carrier (K:=K) V)) : Submodule ℂ (Carrier (K:=K) V) :=
  P.map conj.toLinearMap

@[simp] theorem mem_conjSubmodule (P : Submodule ℂ (Carrier (K:=K) V)) (x : Carrier (K:=K) V) :
    x ∈ conjSubmodule P ↔ conj x ∈ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨conj x, hx, conj_conj x⟩

@[simp] theorem conjSubmodule_conjSubmodule (P : Submodule ℂ (Carrier (K:=K) V)) :
    conjSubmodule (conjSubmodule P) = P := by
  ext x
  simp

@[simp] theorem conjSubmodule_inf (P Q : Submodule ℂ (Carrier (K:=K) V)) :
    conjSubmodule (P ⊓ Q) = conjSubmodule P ⊓ conjSubmodule Q := by
  ext x
  simp

@[simp] theorem conjSubmodule_sup (P Q : Submodule ℂ (Carrier (K:=K) V)) :
    conjSubmodule (P ⊔ Q) = conjSubmodule P ⊔ conjSubmodule Q :=
  Submodule.map_sup P Q conj.toLinearMap

@[simp] theorem conjSubmodule_bot :
    conjSubmodule (⊥ : Submodule ℂ (Carrier (K:=K) V)) = ⊥ := by
  ext x
  simp

@[simp] theorem conjSubmodule_top :
    conjSubmodule (⊤ : Submodule ℂ (Carrier (K:=K) V)) = ⊤ := by
  ext x
  simp

@[simp] theorem baseChange_conj (f : V →ₗ[K] U) (x : Carrier (K:=K) V) :
    f.baseChange ℂ (conj x) = conj (f.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem conjSubmodule_baseChange (P : Submodule K V) :
    conjSubmodule (P.baseChange ℂ) = P.baseChange ℂ := by
  ext x
  rw [mem_conjSubmodule]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨conj y, by simpa using congrArg conj hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨conj y, baseChange_conj P.subtype y⟩

@[simp] theorem conjSubmodule_iSup {ι : Sort*} (P : ι → Submodule ℂ (Carrier (K:=K) V)) :
    conjSubmodule (⨆ i, P i) = ⨆ i, conjSubmodule (P i) :=
  Submodule.map_iSup conj.toLinearMap P

@[simp] theorem conjSubmodule_map (f : V →ₗ[K] U) (P : Submodule ℂ (Carrier (K:=K) V)) :
    conjSubmodule (P.map (f.baseChange ℂ)) =
      (conjSubmodule P).map (f.baseChange ℂ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := (mem_conjSubmodule _ _).mp hx
    refine ⟨conj y, (mem_conjSubmodule _ _).mpr (by simpa using hy), ?_⟩
    simpa using congrArg conj hxy
  · rintro ⟨y, hy, rfl⟩
    apply (mem_conjSubmodule _ _).mpr
    exact ⟨conj y, (mem_conjSubmodule _ _).mp hy, baseChange_conj f y⟩


omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem baseChange_map (f : V →ₗ[K] U) (P : Submodule K V) :
    (P.map f).baseChange ℂ = (P.baseChange ℂ).map (f.baseChange ℂ) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ[K] v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩

end CodexAIGC.MixedHodge.FieldComplexification

namespace CodexAIGC.MixedHodge.IncreasingFiltration
variable {K V : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V]
def fieldComplexify (W : IncreasingFiltration K V) : IncreasingFiltration ℂ (ℂ ⊗[K] V) where
  step n := (W.step n).baseChange ℂ
  monotone := fun _ _ h => Submodule.baseChange_mono ℂ (W.monotone h)
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := W.bounded
    exact ⟨a,b,by simp [ha],by simp [hb]⟩
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem fieldComplexify_step (W : IncreasingFiltration K V) (n : ℤ) :
    W.fieldComplexify.step n=(W.step n).baseChange ℂ := rfl
@[simp] theorem fieldComplexify_self_conjugation (W : IncreasingFiltration K V) (n : ℤ) :
    FieldComplexification.conjSubmodule (W.fieldComplexify.step n)=W.fieldComplexify.step n :=
  FieldComplexification.conjSubmodule_baseChange _
end CodexAIGC.MixedHodge.IncreasingFiltration