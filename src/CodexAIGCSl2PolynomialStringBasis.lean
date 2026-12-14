import CodexAIGCSl2StringPolynomialClassification

/-! The actual differential-operator polynomial basis given by L^j(x^m).
This basis is used for the polynomial tensor multiplicity decomposition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

def primitiveBasis (m : ℕ) : Module.Basis (Fin (m+1)) ℝ (Homogeneous m) :=
  ((generatorPrimitive m).bookStringBasis m rfl).map (bookPolynomialStringEquiv m).toLinearEquiv

@[simp] theorem primitiveBasis_apply (m : ℕ) (j : Fin (m+1)) :
    primitiveBasis m j = ((raising ell)^j.val) (generator m) := by
  change (((generatorPrimitive m).bookStringBasis m rfl j).val : Homogeneous m) = _
  exact (generatorPrimitive m).bookStringBasis_coe m rfl j

theorem primitiveBasis_raising_succ (m : ℕ) (i : Fin m) :
    ⁅ell, primitiveBasis m ⟨i.val,by omega⟩⁆ =
      primitiveBasis m ⟨i.val+1,by omega⟩ := by
  change (bookPolynomialStringEquiv m)
      ⁅ell, (generatorPrimitive m).bookStringBasis m rfl ⟨i.val,by omega⟩⁆ = _
  rw [(generatorPrimitive m).bookString_raising_succ m rfl i]
  rfl

theorem primitiveBasis_raising_top (m : ℕ) :
    ⁅ell, primitiveBasis m ⟨m,by omega⟩⁆ = 0 := by
  change (bookPolynomialStringEquiv m)
      ⁅ell, (generatorPrimitive m).bookStringBasis m rfl ⟨m,by omega⟩⁆ = 0
  rw [(generatorPrimitive m).bookString_raising_top m rfl, map_zero]

theorem primitiveBasis_lowering_zero (m : ℕ) :
    ⁅lambda, primitiveBasis m 0⁆ = 0 := by
  change (bookPolynomialStringEquiv m)
      ⁅lambda, (generatorPrimitive m).bookStringBasis m rfl 0⁆ = 0
  rw [(generatorPrimitive m).bookString_lowering_zero m rfl, map_zero]

theorem primitiveBasis_lowering_succ (m : ℕ) (i : Fin m) :
    ⁅lambda, primitiveBasis m ⟨i.val+1,by omega⟩⁆ =
      (((i.val+1 : ℕ) : ℝ)*((m-i.val : ℕ) : ℝ)) •
        primitiveBasis m ⟨i.val,by omega⟩ := by
  change (bookPolynomialStringEquiv m)
      ⁅lambda, (generatorPrimitive m).bookStringBasis m rfl ⟨i.val+1,by omega⟩⁆ = _
  rw [(generatorPrimitive m).bookString_lowering_succ m rfl i, map_smul]
  rfl

theorem primitiveBasis_cartan (m : ℕ) (i : Fin (m+1)) :
    ⁅b, primitiveBasis m i⁆ = (-(m:ℝ)+2*(i.val:ℝ)) • primitiveBasis m i := by
  change (bookPolynomialStringEquiv m)
      ⁅b, (generatorPrimitive m).bookStringBasis m rfl i⁆ = _
  rw [(generatorPrimitive m).bookString_cartan m rfl i, map_smul]
  rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
