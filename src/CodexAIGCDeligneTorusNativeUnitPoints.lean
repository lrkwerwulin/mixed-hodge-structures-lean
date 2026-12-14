import CodexAIGCDeligneTorusCoordinateHomDescent

/-! Canonical descent of native double Laurent points identifies the
two units as (u, conjugate u), over arbitrary commutative real algebras. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (B : Type u) [CommRing B] [Algebra ℝ B]

theorem targetEvaluation_eq_laurentInverse
    (z : (RealComplexification.Carrier B)ˣ × (RealComplexification.Carrier B)ˣ) :
    targetEvaluation (RealComplexification.Carrier B) z =
      (laurentAlgHomUnitsEquiv (RealComplexification.Carrier B)).symm z := rfl

theorem targetConjugationHom_smul (c : ℂ) (x : RealComplexification.Carrier B) :
    targetConjugationHom B (c • x) = (starRingEnd ℂ c) • targetConjugationHom B x := by
  rw [targetConjugationHom_eq_conj,targetConjugationHom_eq_conj]
  exact RealComplexification.conj.map_smulₛₗ c x

theorem targetEvaluation_unitPair_descends (u : (RealComplexification.Carrier B)ˣ) :
    NativeAlgebraDescends B
      (targetEvaluation (RealComplexification.Carrier B) (u,targetUnitConjugation B u)) := by
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | single i c =>
    rw [coordinateConjugation_single]
    simp only [targetEvaluation,AddMonoidAlgebra.lift_single,
      targetLatticeUnitCharacter,MonoidHom.comp_apply,Units.coeHom_apply]
    rw [←targetConjugationHom_eq_conj,targetConjugationHom_smul]
    change (starRingEnd ℂ c) •
      ((u ^ i.2 * targetUnitConjugation B u ^ i.1 : (RealComplexification.Carrier B)ˣ) :
        RealComplexification.Carrier B) = _
    have hunit : targetUnitConjugation B
        (u ^ i.1 * targetUnitConjugation B u ^ i.2) =
        u ^ i.2 * targetUnitConjugation B u ^ i.1 := by
      rw [map_mul,map_zpow,map_zpow,targetUnitConjugation_involutive]
      exact mul_comm ((targetUnitConjugation B u) ^ i.1) (u ^ i.2)
    have hval := congrArg (fun v : (RealComplexification.Carrier B)ˣ =>
      (v : RealComplexification.Carrier B)) hunit
    exact congrArg (fun x => (starRingEnd ℂ c) • x) hval.symm

theorem nativeDescended_pair_conjugation
    (F : CoordinateAlgebra →ₐ[ℂ] RealComplexification.Carrier B)
    (hF : NativeAlgebraDescends B F) :
    (laurentAlgHomUnitsEquiv (RealComplexification.Carrier B) F).2 =
      targetUnitConjugation B
        (laurentAlgHomUnitsEquiv (RealComplexification.Carrier B) F).1 := by
  apply Units.ext
  change F (SplitTorus.character ℂ (ℤ × ℤ) (0,1)) =
    targetConjugationHom B (F (SplitTorus.character ℂ (ℤ × ℤ) (1,0)))
  rw [targetConjugationHom_eq_conj]
  have h := hF (SplitTorus.character ℂ (ℤ × ℤ) (1,0))
  rw [coordinateConjugation_character] at h
  exact h

def nativeDescendedUnitPointEquiv :
    {F : CoordinateAlgebra →ₐ[ℂ] RealComplexification.Carrier B // NativeAlgebraDescends B F} ≃
      (RealComplexification.Carrier B)ˣ where
  toFun F := (laurentAlgHomUnitsEquiv (RealComplexification.Carrier B) F.val).1
  invFun u := ⟨targetEvaluation (RealComplexification.Carrier B)
    (u,targetUnitConjugation B u),targetEvaluation_unitPair_descends B u⟩
  left_inv F := by
    apply Subtype.ext
    apply (laurentAlgHomUnitsEquiv (RealComplexification.Carrier B)).injective
    change laurentAlgHomUnitsEquiv (RealComplexification.Carrier B)
      (targetEvaluation (RealComplexification.Carrier B)
        ((laurentAlgHomUnitsEquiv (RealComplexification.Carrier B) F.val).1,
          targetUnitConjugation B
            (laurentAlgHomUnitsEquiv (RealComplexification.Carrier B) F.val).1)) = _
    rw [targetEvaluation_eq_laurentInverse,Equiv.apply_symm_apply]
    exact Prod.ext rfl (nativeDescended_pair_conjugation B F.val F.property).symm
  right_inv u := by
    change (laurentAlgHomUnitsEquiv (RealComplexification.Carrier B)
      (targetEvaluation (RealComplexification.Carrier B) (u,targetUnitConjugation B u))).1 = u
    rw [targetEvaluation_eq_laurentInverse,Equiv.apply_symm_apply]

def realCoordinateUnitPointEquiv : (realCoordinates →ₐ[ℝ] B) ≃
    (RealComplexification.Carrier B)ˣ :=
  (realCoordinateHomNativeEquiv B).trans (nativeDescendedUnitPointEquiv B)

end CodexAIGC.MixedHodge.ComplexDeligneTorus
