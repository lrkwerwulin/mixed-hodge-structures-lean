import CodexAIGCDeligneTorusRealHodgeClassification

/-! The diagonal real torus acts with the literal inverse character
r to the power minus k on each actual original-real weight part. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def realScalarPoint : ℝˣ →* ℂˣ := Units.map (algebraMap ℝ ℂ).toMonoidHom

theorem realScalarPoint_character (r : ℝˣ) (p q k : ℤ) (h : p+q=k) :
    (((realPointEmbedding (realScalarPoint r)).1 : ℂ)^(-p) *
      ((realPointEmbedding (realScalarPoint r)).2 : ℂ)^(-q)) =
    ((r : ℝ)^(-k) : ℝ) := by
  change ((r : ℝ) : ℂ)^(-p) * (star ((r : ℝ) : ℂ))^(-q) = _
  rw [Complex.star_def,Complex.conj_ofReal,
    ←zpow_add₀ (show ((r : ℝ) : ℂ) ≠ 0 by exact_mod_cast r.ne_zero)]
  have hexp : -p + -q = -k := by omega
  rw [hexp]
  exact (map_zpow₀ (algebraMap ℝ ℂ) (r : ℝ) (-k)).symm

namespace RealComodule
variable (C : RealComodule V)

theorem complexWeight_realScalarAction (r : ℝˣ) (k : ℤ)
    (x : RealComplexification.Carrier V) (hx : x ∈ C.toRealHodgeStructure.complexWeight k) :
    ((C.realPointAction (realScalarPoint r)).toLinearMap.baseChange ℂ) x =
      (((r : ℝ)^(-k) : ℝ) : ℂ) • x := by
  let f := (C.realPointAction (realScalarPoint r)).toLinearMap.baseChange ℂ
  let g : RealComplexification.Carrier V →ₗ[ℂ] RealComplexification.Carrier V :=
    (((r : ℝ)^(-k) : ℝ) : ℂ) • LinearMap.id
  have hker : C.toRealHodgeStructure.complexWeight k ≤ LinearMap.ker (f-g) := by
    unfold RealHodgeStructure.complexWeight
    apply iSup_le
    intro i
    apply iSup_le
    intro hi y hy
    change f y - g y = 0
    apply sub_eq_zero.mpr
    change ((C.realPointAction (realScalarPoint r)).toLinearMap.baseChange ℂ) y = _
    rw [C.realPointAction_baseChange]
    have he := (C.component_point_eigenspace i.1 i.2 y).mp hy
      (realPointEmbedding (realScalarPoint r))
    rw [realScalarPoint_character r i.1 i.2 k hi] at he
    exact he
  have he := hker hx
  change f x - g x = 0 at he
  exact sub_eq_zero.mp he

theorem weightPart_realScalarAction (r : ℝˣ) (k : ℤ) (v : V)
    (hv : v ∈ C.weightPart k) :
    C.realPointAction (realScalarPoint r) v = (r : ℝ)^(-k) • v := by
  apply RealComplexification.realEmbedding_injective
  change RealComplexification.realEmbedding V
    (RealComplexification.descentLinear
      (C.toRepresentation.pointAction (realPointEmbedding (realScalarPoint r))).toLinearMap v) = _
  rw [RealComplexification.realEmbedding_descentLinear
    (C.toRepresentation.pointAction (realPointEmbedding (realScalarPoint r))).toLinearMap
    (fun x => C.toDescendedRepresentation.realPointAction_conjugation (realScalarPoint r) x) v]
  have hx : RealComplexification.realEmbedding V v ∈ C.toRealHodgeStructure.complexWeight k := hv
  have he := C.complexWeight_realScalarAction r k (RealComplexification.realEmbedding V v) hx
  rw [C.realPointAction_baseChange] at he
  rw [he,(RealComplexification.realEmbedding V).map_smul]
  rfl

end RealComodule
end CodexAIGC.MixedHodge.ComplexDeligneTorus
