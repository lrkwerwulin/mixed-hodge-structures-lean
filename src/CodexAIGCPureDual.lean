import CodexAIGCPureTensor
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction

noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

/-- Canonical scalar extension of the actual rational dual. -/
def dualComplexificationEquiv : Carrier (Module.Dual ℚ V) ≃ₗ[ℂ] Module.Dual ℂ (Carrier V) :=
  (TensorProduct.isBaseChange ℚ V ℂ).toDualBaseChange

@[simp] theorem dualComplexificationEquiv_tmul_apply (z w : ℂ) (f : Module.Dual ℚ V) (v : V) :
    dualComplexificationEquiv (z ⊗ₜ[ℚ] f) (w ⊗ₜ[ℚ] v) = z*w*(f v : ℂ) := by
  rw [show w ⊗ₜ[ℚ] v = w • (1 ⊗ₜ[ℚ] v) by rw [TensorProduct.smul_tmul']; simp]
  rw [map_smul]
  have h := (TensorProduct.isBaseChange ℚ V ℂ).toDualBaseChange_tmul z f v
  change dualComplexificationEquiv (z ⊗ₜ[ℚ] f) (1 ⊗ₜ[ℚ] v) = _ at h
  rw [h]
  simp [mul_left_comm, mul_assoc]

/-- The comparison intertwines the two genuine rational conjugations in evaluation. -/
theorem dualComplexificationEquiv_conjugation (a : Carrier (Module.Dual ℚ V)) (x : Carrier V) :
    dualComplexificationEquiv (conj a) x = star (dualComplexificationEquiv a (conj x)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [mul_assoc]
    | add x y hx hy => simp only [map_add, hx, hy, star_add]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, star_add]

/-- Naturality with respect to the actual rational transpose. -/
theorem dualComplexificationEquiv_naturality (f : V →ₗ[ℚ] U)
    (a : Carrier (Module.Dual ℚ U)) (x : Carrier V) :
    dualComplexificationEquiv (f.dualMap.baseChange ℂ a) x =
      dualComplexificationEquiv a (f.baseChange ℂ x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [LinearMap.dualMap_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The actual annihilator pulled back to the rational dual's complexification. -/
def rationalDualAnnihilator (P : Submodule ℂ (Carrier V)) :
    Submodule ℂ (Carrier (Module.Dual ℚ V)) :=
  P.dualAnnihilator.comap dualComplexificationEquiv.toLinearMap

@[simp] theorem mem_rationalDualAnnihilator (P : Submodule ℂ (Carrier V))
    (a : Carrier (Module.Dual ℚ V)) :
    a ∈ rationalDualAnnihilator P ↔ ∀ x ∈ P, dualComplexificationEquiv a x = 0 :=
  Submodule.mem_dualAnnihilator (dualComplexificationEquiv a)

theorem rationalDualAnnihilator_conjugate (P : Submodule ℂ (Carrier V)) :
    conjSubmodule (rationalDualAnnihilator P) = rationalDualAnnihilator (conjSubmodule P) := by
  ext a
  rw [mem_conjSubmodule, mem_rationalDualAnnihilator, mem_rationalDualAnnihilator]
  constructor
  · intro h x hx
    have hh := h (conj x) ((mem_conjSubmodule P x).mp hx)
    rw [dualComplexificationEquiv_conjugation, conj_conj] at hh
    exact star_eq_zero.mp hh
  · intro h x hx
    rw [dualComplexificationEquiv_conjugation]
    have hh := h (conj x) ((mem_conjSubmodule P (conj x)).mpr (by simpa using hx))
    rw [hh, star_zero]

theorem rationalDualAnnihilator_isCompl {P Q : Submodule ℂ (Carrier V)} (h : IsCompl P Q) :
    IsCompl (rationalDualAnnihilator P) (rationalDualAnnihilator Q) := by
  have hd := Subspace.isCompl_dualAnnihilator h
  let o := Submodule.orderIsoMapComap (dualComplexificationEquiv (V := V))
  change IsCompl (o.symm P.dualAnnihilator) (o.symm Q.dualAnnihilator)
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [← o.symm.map_inf, hd.inf_eq_bot, o.symm.map_bot]
  · rw [← o.symm.map_sup, hd.sup_eq_top, o.symm.map_top]

namespace PureHodgeStructure
variable {k : ℤ}

/-- The dual Hodge filtration is the annihilator of the complementary primal index. -/
def dualHodge (H : PureHodgeStructure V k) :
    DecreasingFiltration ℂ (Carrier (Module.Dual ℚ V)) where
  step p := rationalDualAnnihilator (H.hodge.step (1-p))
  antitone := by
    intro p q hpq
    exact Submodule.comap_mono (Submodule.dualAnnihilator_anti (H.hodge.antitone (by omega)))
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := H.hodge.bounded
    refine ⟨1-b,1-a,?_,?_⟩
    · simp [rationalDualAnnihilator, hb]
    · simp [rationalDualAnnihilator, ha, LinearEquiv.ker]

/-- The actual rational dual has weight the negative of the original weight. -/
def dual (H : PureHodgeStructure V k) : PureHodgeStructure (Module.Dual ℚ V) (-k) where
  hodge := H.dualHodge
  opposed := by
    intro p
    change IsCompl (rationalDualAnnihilator (H.hodge.step (1-p)))
      (conjSubmodule (rationalDualAnnihilator (H.hodge.step (1-(-k-p+1)))))
    rw [rationalDualAnnihilator_conjugate]
    have hi : 1-(-k-p+1) = k-(1-p)+1 := by omega
    rw [hi]
    exact rationalDualAnnihilator_isCompl (H.opposed (1-p))

@[simp] theorem dual_hodge_step (H : PureHodgeStructure V k) (p : ℤ) :
    H.dual.hodge.step p = rationalDualAnnihilator (H.hodge.step (1-p)) := rfl

/-- Transport a pure structure across an actual rational linear equivalence. -/
def dualTransport (H : PureHodgeStructure V k) (e : V ≃ₗ[ℚ] U) : PureHodgeStructure U k where
  hodge := H.hodge.map (e.toLinearMap.baseChange ℂ) (e.baseChange ℚ ℂ).surjective
  opposed := by
    intro p
    change IsCompl ((H.hodge.step p).map (e.toLinearMap.baseChange ℂ))
      (conjSubmodule ((H.hodge.step (k-p+1)).map (e.toLinearMap.baseChange ℂ)))
    rw [conjSubmodule_map]
    let o := Submodule.orderIsoMapComap (e.baseChange ℚ ℂ)
    change IsCompl (o (H.hodge.step p)) (o (conjSubmodule (H.hodge.step (k-p+1))))
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [← o.map_inf, (H.opposed p).inf_eq_bot, o.map_bot]
    · rw [← o.map_sup, (H.opposed p).sup_eq_top, o.map_top]

/-- Changing a provably equal weight leaves the actual filtration untouched. -/
def reweight {j : ℤ} (H : PureHodgeStructure V k) (h : k=j) : PureHodgeStructure V j :=
  h ▸ H

@[simp] theorem reweight_hodge_step {j : ℤ} (H : PureHodgeStructure V k) (h : k=j) (p : ℤ) :
    (H.reweight h).hodge.step p = H.hodge.step p := by subst j; rfl

/-- The genuine rational Hom space has pure weight equal to the target weight minus the source weight. -/
def hom {l : ℤ} (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) :
    PureHodgeStructure (V →ₗ[ℚ] U) (l-k) :=
  ((H.dual.tensor G).dualTransport (dualTensorHomEquiv ℚ V U)).reweight (by omega)

/-- The actual domain of the dual pairing, with its proved weight zero. -/
def dualPairingSource (H : PureHodgeStructure V k) :
    PureHodgeStructure (Module.Dual ℚ V ⊗[ℚ] V) 0 :=
  (H.dual.tensor H).reweight (by omega)

end PureHodgeStructure

/-- Scalar extension of rational evaluation agrees with evaluation under the canonical comparisons. -/
theorem complexified_dual_pairing (a : Carrier (Module.Dual ℚ V)) (x : Carrier V) :
    TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
      ((contractLeft ℚ V).baseChange ℂ
        (tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] x))) = dualComplexificationEquiv a x := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm, mul_assoc]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ha, hb]

namespace PureHodgeStructure
variable {k : ℤ}

private theorem pairing_component_zero (H : PureHodgeStructure V k) (r : ℤ) (hr : 0<r) :
    ((H.dual.tensor H).component r (-k+k-r)).map ((contractLeft ℚ V).baseChange ℂ) ≤ ⊥ := by
  rw [tensor_component]
  simp only [Submodule.map_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rintro y ⟨x, ⟨t, ⟨u, rfl⟩, rfl⟩, rfl⟩
  change (contractLeft ℚ V).baseChange ℂ
    (tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u)) = 0
  apply (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).injective
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
      ((contractLeft ℚ V).baseChange ℂ
        (tensorComplexificationEquiv.symm ((a : Carrier (Module.Dual ℚ V)) ⊗ₜ[ℂ] (b : Carrier V)))) = _
    rw [complexified_dual_pairing, map_zero]
    have ha : a.val ∈ rationalDualAnnihilator (H.hodge.step (1-i.1)) :=
      H.dual.component_le_step i.1 (-k-i.1) a.property
    apply (mem_rationalDualAnnihilator _ _).mp ha
    exact H.hodge.antitone (by omega) (H.component_le_step i.2 (k-i.2) b.property)
  | add u v hu hv => simpa only [map_add, map_zero, add_zero] using congrArg₂ (·+·) hu hv

/-- The genuine rational dual pairing is a morphism of pure Hodge structures. -/
def evaluation (H : PureHodgeStructure V k) :
    PureHodgeMorphism H.dualPairingSource (rationalTate 0) where
  linear := contractLeft ℚ V
  preserves := by
    intro p
    change ((H.dualPairingSource.hodge.step p).map ((contractLeft ℚ V).baseChange ℂ)) ≤ _
    rw [show H.dualPairingSource.hodge.step p = (H.dual.tensor H).hodge.step p from
      reweight_hodge_step _ _ _]
    rw [(H.dual.tensor H).step_eq_iSup_components p]
    simp only [Submodule.map_iSup, rationalTate_hodge_step, neg_zero]
    by_cases hp : p ≤ 0
    · simp [hp]
    · rw [if_neg hp]
      refine iSup_le fun r => pairing_component_zero H r.val (by have := r.property; omega)

end PureHodgeStructure
namespace PureHodgeMorphism
variable {k : ℤ} {H : PureHodgeStructure V k} {G : PureHodgeStructure U k}

/-- Rational transposition is a genuine morphism on the constructed pure duals. -/
def dual (f : PureHodgeMorphism H G) : PureHodgeMorphism G.dual H.dual where
  linear := f.linear.dualMap
  preserves := by
    intro p
    rintro y ⟨a, ha, rfl⟩
    change f.linear.dualMap.baseChange ℂ a ∈ rationalDualAnnihilator (H.hodge.step (1-p))
    rw [mem_rationalDualAnnihilator]
    intro x hx
    rw [dualComplexificationEquiv_naturality]
    exact (mem_rationalDualAnnihilator _ _).mp ha (f.linear.baseChange ℂ x)
      (f.preserves (1-p) ⟨x,hx,rfl⟩)

end PureHodgeMorphism
/-- The canonical action of the rational Hom space after scalar extension. -/
def homComplexification : Carrier (V →ₗ[ℚ] U) →ₗ[ℂ] Carrier V →ₗ[ℂ] Carrier U :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.baseChangeHom ℚ ℂ V U))

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
@[simp] theorem homComplexification_tmul (z : ℂ) (f : V →ₗ[ℚ] U) :
    homComplexification (z ⊗ₜ[ℚ] f) = z • f.baseChange ℂ := rfl

/-- Actual rational evaluation, before scalar extension. -/
def rationalHomEvaluation : (V →ₗ[ℚ] U) ⊗[ℚ] V →ₗ[ℚ] U :=
  TensorProduct.lift (LinearMap.id : (V →ₗ[ℚ] U) →ₗ[ℚ] (V →ₗ[ℚ] U))

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
@[simp] theorem rationalHomEvaluation_tmul (f : V →ₗ[ℚ] U) (v : V) :
    rationalHomEvaluation (f ⊗ₜ[ℚ] v) = f v := rfl

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
theorem complexified_hom_evaluation (a : Carrier (V →ₗ[ℚ] U)) (x : Carrier V) :
    rationalHomEvaluation.baseChange ℂ (tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] x)) =
      homComplexification a x := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ha, hb]

omit [FiniteDimensional ℚ U] in
theorem complexified_tensor_to_hom (a : Carrier (Module.Dual ℚ V)) (b : Carrier U) (x : Carrier V) :
    homComplexification ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ
      (tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] b))) x = dualComplexificationEquiv a x • b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul w u =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul t v =>
        simp [dualTensorHomEquiv,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, Algebra.smul_def,
          mul_assoc, mul_comm, mul_left_comm]
      | add x y hx hy => simp only [map_add, hx, hy, add_smul]
    | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, smul_add, hb, hc]
  | add a c ha hc => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, add_smul, ha, hc]

namespace PureHodgeStructure
variable {k l : ℤ}

private theorem tensorHom_hodge_map_le (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (r s : ℤ) (x : Carrier V) (hx : x ∈ H.hodge.step s) :
    ((H.dual.tensor G).hodge.step r).map ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ) ≤
      (G.hodge.step (r+s)).comap
        ((LinearMap.applyₗ x).comp homComplexification) := by
  rw [(H.dual.tensor G).step_eq_iSup_components r]
  simp only [Submodule.map_iSup]
  refine iSup_le fun j => ?_
  rw [tensor_component]
  simp only [Submodule.map_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rintro y ⟨a, ⟨t, ⟨u, rfl⟩, rfl⟩, rfl⟩
  change homComplexification ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ
    (tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u))) x ∈ G.hodge.step (r+s)
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change homComplexification ((dualTensorHomEquiv ℚ V U).toLinearMap.baseChange ℂ
      (tensorComplexificationEquiv.symm ((a : Carrier (Module.Dual ℚ V)) ⊗ₜ[ℂ] (b : Carrier U)))) x ∈ _
    rw [complexified_tensor_to_hom]
    by_cases hs : 0 < i.1+s
    · have ha : a.val ∈ rationalDualAnnihilator (H.hodge.step (1-i.1)) :=
        H.dual.component_le_step i.1 (-k-i.1) a.property
      have hz := (mem_rationalDualAnnihilator _ _).mp ha x (H.hodge.antitone (by omega) hx)
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _
        (G.hodge.antitone (by have := j.property; omega) (G.component_le_step i.2 (l-i.2) b.property))
  | add u v hu hv =>
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ hu hv

/-- A Hom vector in filtration r sends primal filtration s into target filtration r+s. -/
theorem hom_hodge_evaluation (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (r s : ℤ) {a : Carrier (V →ₗ[ℚ] U)} {x : Carrier V}
    (ha : a ∈ (H.hom G).hodge.step r) (hx : x ∈ H.hodge.step s) :
    homComplexification a x ∈ G.hodge.step (r+s) := by
  change a ∈ (((H.dual.tensor G).dualTransport (dualTensorHomEquiv ℚ V U)).reweight _).hodge.step r at ha
  rw [reweight_hodge_step] at ha
  exact tensorHom_hodge_map_le H G r s x hx ha

/-- The actual evaluation domain, with its proved target weight. -/
def homEvaluationSource (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) :
    PureHodgeStructure ((V →ₗ[ℚ] U) ⊗[ℚ] V) l :=
  ((H.hom G).tensor H).reweight (by omega)

/-- Evaluation on the actual rational Hom space is a pure Hodge morphism. -/
def homEvaluation (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) :
    PureHodgeMorphism (H.homEvaluationSource G) G where
  linear := rationalHomEvaluation
  preserves := by
    intro p
    rw [show (H.homEvaluationSource G).hodge.step p = ((H.hom G).tensor H).hodge.step p from
      reweight_hodge_step _ _ _]
    rw [((H.hom G).tensor H).step_eq_iSup_components p]
    simp only [Submodule.map_iSup]
    refine iSup_le fun j => ?_
    rw [tensor_component]
    simp only [Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun hi => ?_
    rintro y ⟨a, ⟨t, ⟨u, rfl⟩, rfl⟩, rfl⟩
    change rationalHomEvaluation.baseChange ℂ
      (tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u)) ∈ G.hodge.step p
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change rationalHomEvaluation.baseChange ℂ
        (tensorComplexificationEquiv.symm ((a : Carrier (V →ₗ[ℚ] U)) ⊗ₜ[ℂ] (b : Carrier V))) ∈ _
      rw [complexified_hom_evaluation]
      exact G.hodge.antitone (by have := j.property; omega)
        (H.hom_hodge_evaluation G i.1 i.2
          ((H.hom G).component_le_step i.1 (l-k-i.1) a.property)
          (H.component_le_step i.2 (k-i.2) b.property))
    | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv

end PureHodgeStructure
end CodexAIGC.MixedHodge









