import CodexAIGCFieldPolarization
import CodexAIGCFieldMixedDualHelpers
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open FieldComplexification FieldDual
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k : ℤ}
namespace FieldPolarization
omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexified_form_toDual (Q : LinearMap.BilinForm K V)
    (x y : Carrier (K:=K) V) :
    FieldDual.dualComplexificationEquiv ((LinearMap.baseChange ℂ Q) x) y = Q.baseChange ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [FieldDual.dualComplexificationEquiv_tmul_apply,Algebra.smul_def,mul_assoc,mul_comm]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
def dualityTarget (H : FieldPureHodgeStructure K V k) :
    FieldPureHodgeStructure K (Module.Dual K V) k :=
  (H.dual.twistFiltration (-k)).reweight (by omega)
@[simp] theorem dualityTarget_hodge_step (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    (dualityTarget H).hodge.step p = fieldDualAnnihilator (H.hodge.step (k-p+1)) := by
  simp only [dualityTarget,FieldPureHodgeStructure.reweight_hodge_step]
  change fieldDualAnnihilator (H.hodge.step (1-(p + -k))) = _
  congr 2; omega
def dualityMorphism {H : FieldPureHodgeStructure K V k} (P : FieldPolarization H) :
    FieldPureHodgeMorphism H (dualityTarget H) where
  linear := P.form
  preserves := by
    intro p
    rintro y ⟨x,hx,rfl⟩
    rw [dualityTarget_hodge_step]
    apply (mem_fieldDualAnnihilator _ _).mpr
    intro z hz
    rw [complexified_form_toDual]
    have ho : z ∈ (H.hodge.step p).orthogonalBilin (P.form.baseChange ℂ) := by
      rw [P.hodge_orthogonal]; exact hz
    exact ho x hx
end FieldPolarization
namespace FieldPureHodgeMorphism
variable {H : FieldPureHodgeStructure K V k} {J : FieldPureHodgeStructure K U k}
def tateDual (f : FieldPureHodgeMorphism J H) :
    FieldPureHodgeMorphism (FieldPolarization.dualityTarget H) (FieldPolarization.dualityTarget J) where
  linear := f.linear.dualMap
  preserves := by
    intro p
    rw [FieldPolarization.dualityTarget_hodge_step,FieldPolarization.dualityTarget_hodge_step]
    rintro y ⟨x,hx,rfl⟩
    have hx' := (mem_fieldDualAnnihilator _ _).mp hx
    apply (mem_fieldDualAnnihilator _ _).mpr
    intro z hz
    rw [FieldDual.dualComplexificationEquiv_naturality]
    exact hx' _ (f.preserves_step _ hz)
end FieldPureHodgeMorphism
end CodexAIGC.MixedHodge