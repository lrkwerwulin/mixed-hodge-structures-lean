import CodexAIGCSl2Representation
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.Module

/-! Lemma 1.21: the actual graded endomorphisms determine a unique
representation of the actual trace-zero matrix Lie algebra. The two
remaining brackets are derived from degree shifts and eigenvalues. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem internalLinear_ext (D : ℤ → Submodule ℝ V) (hD : DirectSum.IsInternal D)
    {f g : V →ₗ[ℝ] V} (h : ∀ k,∀ v : D k,f v=g v) : f=g := by
  have hk : (⨆ k,D k) ≤ (f-g).ker := by
    refine iSup_le fun k => ?_
    intro v hv
    change f v-g v=0
    exact sub_eq_zero.mpr (h k ⟨v,hv⟩)
  apply LinearMap.ext
  intro v
  have hv : v ∈ ⨆ k,D k := by rw [hD.submodule_iSup_eq_top]; trivial
  exact sub_eq_zero.mp (hk hv)

structure LefschetzGrading (D : ℤ → Submodule ℝ V) (L Λ : Module.End ℝ V) : Prop where
  internal : DirectSum.IsInternal D
  degree_two : ∀ k,(D k).map L ≤ D (k+2)
  degree_neg_two : ∀ k,(D k).map Λ ≤ D (k-2)
  weight : ∀ k,∀ v : D k,⁅L,Λ⁆ v=(k:ℝ) • (v:V)

namespace LefschetzGrading
variable {D : ℤ → Submodule ℝ V} {L Λ : Module.End ℝ V}

theorem raising_mem (G : LefschetzGrading D L Λ) (k : ℤ) (v : D k) : L v ∈ D (k+2) :=
  G.degree_two k ⟨v,v.property,rfl⟩

theorem lowering_mem (G : LefschetzGrading D L Λ) (k : ℤ) (v : D k) : Λ v ∈ D (k-2) :=
  G.degree_neg_two k ⟨v,v.property,rfl⟩

def relations (G : LefschetzGrading D L Λ) : BookRelations L Λ ⁅L,Λ⁆ where
  ell_lambda := rfl
  ell_b := by
    apply internalLinear_ext D G.internal
    intro k v
    change L (⁅L,Λ⁆ v)-⁅L,Λ⁆ (L v)=-(2 • L v)
    rw [G.weight,map_smul,G.weight (k+2) ⟨L v,G.raising_mem k v⟩]
    simp only [Int.cast_add,Int.cast_ofNat]
    module
  lambda_b := by
    apply internalLinear_ext D G.internal
    intro k v
    change Λ (⁅L,Λ⁆ v)-⁅L,Λ⁆ (Λ v)=2 • Λ v
    rw [G.weight,map_smul,G.weight (k-2) ⟨Λ v,G.lowering_mem k v⟩]
    simp only [Int.cast_sub,Int.cast_ofNat]
    module

def representation (G : LefschetzGrading D L Λ) : RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ V :=
  G.relations.toLieHom

@[simp] theorem representation_ell (G : LefschetzGrading D L Λ) : G.representation ell=L :=
  G.relations.toLieHom_ell

@[simp] theorem representation_lambda (G : LefschetzGrading D L Λ) : G.representation lambda=Λ :=
  G.relations.toLieHom_lambda

@[simp] theorem representation_b (G : LefschetzGrading D L Λ) : G.representation b=⁅L,Λ⁆ :=
  G.relations.toLieHom_b

theorem representation_weight (G : LefschetzGrading D L Λ) (k : ℤ) (v : D k) :
    G.representation b v=(k:ℝ) • (v:V) := by
  rw [G.representation_b]
  exact G.weight k v

theorem representation_unique (G : LefschetzGrading D L Λ)
    (ρ : RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ V)
    (hL : ρ ell=L) (hΛ : ρ lambda=Λ) (hB : ρ b=⁅L,Λ⁆) : ρ=G.representation :=
  G.relations.toLieHom_unique ρ hL hΛ hB

/-- The complete algebraic assertion of source Lemma 1.21. -/
theorem existsUnique_representation (G : LefschetzGrading D L Λ) :
    ∃! ρ : RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ V,ρ ell=L ∧ ρ lambda=Λ ∧ ρ b=⁅L,Λ⁆ :=
  G.relations.existsUnique_lieHom

end LefschetzGrading
end CodexAIGC.MixedHodge.Sl2Lefschetz
