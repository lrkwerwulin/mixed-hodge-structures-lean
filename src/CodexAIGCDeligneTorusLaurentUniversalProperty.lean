import CodexAIGCDeligneTorusPointEvaluation
import CodexAIGCComplexDeligneTorusBigrading

/-! The actual double Laurent coordinate algebra has its algebra
homomorphisms classified by two units over every commutative complex
algebra, including nonreduced and infinite-dimensional targets. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (T : Type u) [CommRing T] [Algebra ℂ T]

def targetLatticeUnitCharacter (z : Tˣ × Tˣ) : Multiplicative (ℤ × ℤ) →* Tˣ where
  toFun i := z.1 ^ i.toAdd.1 * z.2 ^ i.toAdd.2
  map_one' := by simp
  map_mul' i j := by
    change z.1 ^ (i.toAdd.1+j.toAdd.1) * z.2 ^ (i.toAdd.2+j.toAdd.2) = _
    rw [zpow_add,zpow_add]
    ac_rfl

theorem lattice_generators (i : Multiplicative (ℤ × ℤ)) :
    i = (Multiplicative.ofAdd ((1,0) : ℤ × ℤ)) ^ i.toAdd.1 *
      (Multiplicative.ofAdd ((0,1) : ℤ × ℤ)) ^ i.toAdd.2 := by
  change i.toAdd = i.toAdd.1 • ((1,0) : ℤ × ℤ) + i.toAdd.2 • ((0,1) : ℤ × ℤ)
  apply Prod.ext <;> simp

def latticeUnitCharacterEquiv : (Tˣ × Tˣ) ≃ (Multiplicative (ℤ × ℤ) →* Tˣ) where
  toFun := targetLatticeUnitCharacter T
  invFun F := (F (Multiplicative.ofAdd (1,0)),F (Multiplicative.ofAdd (0,1)))
  left_inv z := by
    apply Prod.ext <;> simp [targetLatticeUnitCharacter]
  right_inv F := by
    apply MonoidHom.ext
    intro i
    change F (Multiplicative.ofAdd (1,0)) ^ i.toAdd.1 *
      F (Multiplicative.ofAdd (0,1)) ^ i.toAdd.2 = F i
    conv_rhs => rw [lattice_generators i]
    rw [map_mul,map_zpow,map_zpow]

def laurentAlgHomUnitsEquiv : (CoordinateAlgebra →ₐ[ℂ] T) ≃ (Tˣ × Tˣ) :=
  (AddMonoidAlgebra.lift ℂ T (ℤ × ℤ)).symm.trans
    ((MonoidHom.toHomUnitsMulEquiv
      (G := Multiplicative (ℤ × ℤ)) (M := T)).toEquiv.trans
        (latticeUnitCharacterEquiv T).symm)

def targetEvaluation (z : Tˣ × Tˣ) : CoordinateAlgebra →ₐ[ℂ] T :=
  AddMonoidAlgebra.lift ℂ T (ℤ × ℤ)
    ((Units.coeHom T).comp (targetLatticeUnitCharacter T z))

@[simp] theorem targetEvaluation_character (z : Tˣ × Tˣ) (i : ℤ × ℤ) :
    targetEvaluation T z (SplitTorus.character ℂ (ℤ × ℤ) i) =
      (z.1 ^ i.1 * z.2 ^ i.2 : Tˣ) := by
  simp [targetEvaluation,SplitTorus.character,AddMonoidAlgebra.lift_single,
    targetLatticeUnitCharacter]

end CodexAIGC.MixedHodge.ComplexDeligneTorus


