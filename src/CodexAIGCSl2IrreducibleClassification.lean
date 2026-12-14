import CodexAIGCSl2StringPolynomialClassification
import CodexAIGCSl2PrimitiveExistence

/-! Classification of actual nonzero irreducible real sl2 representations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def primitiveStringAmbientEquiv {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) (m : ℕ) (hm : μ=-(m:ℝ))
    (htop : (P.bookStringSubmodule m hm).toSubmodule=⊤) :
    P.bookStringSubmodule m hm ≃ₗ⁅ℝ,RealSl2⁆ V :=
  { LinearEquiv.ofTop (P.bookStringSubmodule m hm).toSubmodule htop with
    map_lie' := rfl }

theorem book_irreducible_polynomial_classification [Nontrivial V]
    (hirr : ∀ U : LieSubmodule ℝ RealSl2 V,U=⊥ ∨ U=⊤) :
    ∃ m : ℕ,Nonempty (V ≃ₗ⁅ℝ,RealSl2⁆ PolynomialModel.Homogeneous m) := by
  obtain ⟨m,w,P⟩ := book_exists_primitive_integer_weight (V := V)
  have hw : w∈P.bookStringSubmodule m rfl := by
    change w ∈ PrimitiveWeightVector.stringSpace (f := ell) (w := w) m
    have h := PrimitiveWeightVector.stringVector_mem (f := ell) (w := w) m 0
    simpa only [PrimitiveWeightVector.stringVector,Fin.val_zero,pow_zero,Module.End.one_apply] using h
  have hn : P.bookStringSubmodule m rfl≠⊥ := by
    intro h
    rw [h] at hw
    apply P.ne_zero
    simpa only [LieSubmodule.mem_bot] using hw
  have ht := (hirr (P.bookStringSubmodule m rfl)).resolve_left hn
  have htop : (P.bookStringSubmodule m rfl).toSubmodule=⊤ :=
    congrArg LieSubmodule.toSubmodule ht
  exact ⟨m,⟨(primitiveStringAmbientEquiv P m rfl htop).symm.trans
    (P.bookStringPolynomialEquiv m rfl)⟩⟩

end CodexAIGC.MixedHodge.Sl2Lefschetz
