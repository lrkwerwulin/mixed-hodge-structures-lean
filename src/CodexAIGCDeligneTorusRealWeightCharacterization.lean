import CodexAIGCDeligneTorusRealWeightAction

/-! Reverse characterization of original-real weight subspaces by the
literal diagonal torus character. A single positive point 2 separates
all integer weights, using the actual coaction projections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def positiveRealTwo : ℝˣ := Units.mk0 2 (by norm_num)

theorem positiveRealTwo_complex_point : realScalarPoint positiveRealTwo = positiveTwo := by
  apply Units.ext
  rfl

namespace RealComodule
variable (C : RealComodule V)

theorem mem_complexWeight_of_diagonal_two (k : ℤ) (x : RealComplexification.Carrier V)
    (hx : C.toRepresentation.pointAction (positiveTwo,positiveTwo) x =
      (positiveTwo : ℂ)^(-k) • x) : x ∈ C.toRealHodgeStructure.complexWeight k := by
  classical
  let D := C.toRepresentation
  have hz (i : ℤ × ℤ) (hi : i.1+i.2 ≠ -k) : D.projection i x = 0 := by
    have hp := D.projection_pointAction (positiveTwo,positiveTwo) i x
    rw [hx,(D.projection i).map_smul,evaluation_character] at hp
    have hc : (positiveTwo : ℂ)^i.1 * (positiveTwo : ℂ)^i.2 =
        (positiveTwo : ℂ)^(i.1+i.2) :=
      (zpow_add₀ positiveTwo.ne_zero i.1 i.2).symm
    rw [hc] at hp
    have hzero : ((positiveTwo : ℂ)^(i.1+i.2) - (positiveTwo : ℂ)^(-k)) •
        D.projection i x = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hp.symm
    exact (smul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr (fun h => hi (positiveTwo_zpow_injective h)))
  have hmem (i : ℤ × ℤ) : D.projection i x ∈ C.toRealHodgeStructure.complexWeight k := by
    by_cases hi : i.1+i.2 = -k
    · have hcomp : D.projection i x ∈ C.toRealHodgeStructure.component (-i.1,-i.2) := by
        change D.projection i x ∈ D.weightSpace (-(-i.1),-(-i.2))
        simpa only [neg_neg] using D.projection_mem i x
      have hle : C.toRealHodgeStructure.component (-i.1,-i.2) ≤
          C.toRealHodgeStructure.complexWeight k :=
        le_iSup_of_le (-i.1,-i.2)
          (le_iSup_of_le (show -i.1 + -i.2 = k by omega) le_rfl)
      exact hle hcomp
    · rw [hz i hi]
      exact Submodule.zero_mem _
  have hs := D.sum_projection x
  change (D.coefficients x).sum (fun _ y => y) = x at hs
  rw [←hs,Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  exact hmem i

theorem weightPart_iff_realScalarAction (k : ℤ) (v : V) :
    v ∈ C.weightPart k ↔ ∀ r : ℝˣ,
      C.realPointAction (realScalarPoint r) v = (r : ℝ)^(-k) • v := by
  constructor
  · intro hv r
    exact C.weightPart_realScalarAction r k v hv
  · intro h
    change RealComplexification.realEmbedding V v ∈ C.toRealHodgeStructure.complexWeight k
    apply C.mem_complexWeight_of_diagonal_two k
    have he := congrArg (RealComplexification.realEmbedding V) (h positiveRealTwo)
    change RealComplexification.realEmbedding V
      (RealComplexification.descentLinear
        (C.toRepresentation.pointAction (realPointEmbedding (realScalarPoint positiveRealTwo))).toLinearMap v) = _ at he
    rw [RealComplexification.realEmbedding_descentLinear
      (C.toRepresentation.pointAction (realPointEmbedding (realScalarPoint positiveRealTwo))).toLinearMap
      (fun x => C.toDescendedRepresentation.realPointAction_conjugation
        (realScalarPoint positiveRealTwo) x) v] at he
    rw [positiveRealTwo_complex_point] at he
    have ht : realPointEmbedding positiveTwo = (positiveTwo,positiveTwo) := by
      apply Prod.ext
      · rfl
      · apply Units.ext
        simp [realPointEmbedding,positiveTwo]
    rw [ht] at he
    rw [(RealComplexification.realEmbedding V).map_smul] at he
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at he
    change C.toRepresentation.pointAction (positiveTwo,positiveTwo)
      (RealComplexification.realEmbedding V v) =
      Complex.ofReal ((2 : ℝ)^(-k)) • RealComplexification.realEmbedding V v at he
    rw [Complex.ofReal_zpow] at he
    exact he

end RealComodule
end CodexAIGC.MixedHodge.ComplexDeligneTorus
