import CodexAIGCSl2Casimir
import CodexAIGCSl2PrimitiveExistence

/-! Casimir and its invariant blocks for the actual real matrix Lie algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

def bookCasimir : Module.End ℝ V :=
  casimir (LieModule.toEnd ℝ RealSl2 V (-b))
    (LieModule.toEnd ℝ RealSl2 V lambda) (LieModule.toEnd ℝ RealSl2 V ell)

theorem book_casimir_commutes (X : RealSl2) :
    Commute (LieModule.toEnd ℝ RealSl2 V X) (bookCasimir (V := V)) := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  have hef : ⁅ρ lambda,ρ ell⁆=ρ (-b) := by
    simpa only [LieHom.map_lie] using congrArg ρ bookBasis_triple.lie_e_f
  have he : ⁅ρ (-b),ρ lambda⁆=(2:ℝ) • ρ lambda := book_cartan_lowering_relation
  have hf : ⁅ρ (-b),ρ ell⁆=(-2:ℝ) • ρ ell := by
    simpa only [LieHom.map_lie,map_neg,map_smul,neg_smul] using
      congrArg ρ (bookBasis_triple.lie_lie_smul_f (R := ℝ))
  have hH := cartan_casimir_lie (ρ (-b)) (ρ lambda) (ρ ell) he hf
  have hE := raising_casimir_lie (ρ (-b)) (ρ lambda) (ρ ell) hef he
  have hF := lowering_casimir_lie (ρ (-b)) (ρ lambda) (ρ ell) hef hf
  change ⁅ρ lambda,bookCasimir (V := V)⁆=0 at hE
  change ⁅ρ ell,bookCasimir (V := V)⁆=0 at hF
  have hB : ⁅ρ b,bookCasimir (V := V)⁆=0 := by
    change ⁅ρ (-b),bookCasimir (V := V)⁆=0 at hH
    simpa only [map_neg,neg_lie,neg_eq_zero] using hH
  have hX : ⁅ρ X,bookCasimir (V := V)⁆=0 := by
    rw [bookBasis_expansion X]
    simp only [map_add,map_smul,add_lie,smul_lie,hE,hF,hB,smul_zero,add_zero]
  change ρ X * bookCasimir = bookCasimir * ρ X
  exact sub_eq_zero.mp hX

def bookCasimirBlock (c : ℝ) (n : ℕ∞) : LieSubmodule ℝ RealSl2 V where
  toSubmodule := (bookCasimir (V := V)).genEigenspace c n
  lie_mem := by
    intro X v hv
    exact (bookCasimir (V := V)).mapsTo_genEigenspace_of_comm
      (book_casimir_commutes X).symm c n hv

theorem book_casimir_primitive_apply {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) :
    bookCasimir w=((-μ)*(-μ+2)) • w := by
  apply casimir_primitive_apply
  · exact P.primitive
  · exact (P.mathlibWitness bookBasis_triple).lie_h

theorem book_casimir_primitive_nat_apply {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) (m : ℕ) (hm : μ=-(m:ℝ)) :
    bookCasimir w=((m:ℝ)*((m:ℝ)+2)) • w := by
  simpa only [hm,neg_neg] using book_casimir_primitive_apply P

end CodexAIGC.MixedHodge.Sl2Lefschetz
