import CodexAIGCRealHodgeDualHelpers
import Mathlib.LinearAlgebra.Dual.BaseChange

noncomputable section
namespace CodexAIGC.MixedHodge
namespace RealComplexification
open scoped TensorProduct
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
/-- Canonical scalar extension of the actual real dual. -/
def dualComplexificationEquiv : Carrier (Module.Dual ℝ V) ≃ₗ[ℂ] Module.Dual ℂ (Carrier V) :=
  (TensorProduct.isBaseChange ℝ V ℂ).toDualBaseChange

@[simp] theorem dualComplexificationEquiv_tmul_apply (z w : ℂ) (f : Module.Dual ℝ V) (v : V) :
    dualComplexificationEquiv (z ⊗ₜ[ℝ] f) (w ⊗ₜ[ℝ] v) = z*w*(f v : ℂ) := by
  rw [show w ⊗ₜ[ℝ] v = w • (1 ⊗ₜ[ℝ] v) by rw [TensorProduct.smul_tmul']; simp]
  rw [map_smul]
  have h := (TensorProduct.isBaseChange ℝ V ℂ).toDualBaseChange_tmul z f v
  change dualComplexificationEquiv (z ⊗ₜ[ℝ] f) (1 ⊗ₜ[ℝ] v) = _ at h
  rw [h]
  simp [mul_left_comm, mul_assoc]

/-- The comparison intertwines the two genuine real conjugations in evaluation. -/
theorem dualComplexificationEquiv_conjugation (a : Carrier (Module.Dual ℝ V)) (x : Carrier V) :
    dualComplexificationEquiv (conj a) x = star (dualComplexificationEquiv a (conj x)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [mul_assoc]
    | add x y hx hy => simp only [map_add, hx, hy, star_add]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, star_add]

/-- Naturality with respect to the actual real transpose. -/
theorem dualComplexificationEquiv_naturality (f : V →ₗ[ℝ] U)
    (a : Carrier (Module.Dual ℝ U)) (x : Carrier V) :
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

/-- The actual annihilator pulled back to the real dual's complexification. -/
def realDualAnnihilator (P : Submodule ℂ (Carrier V)) :
    Submodule ℂ (Carrier (Module.Dual ℝ V)) :=
  P.dualAnnihilator.comap dualComplexificationEquiv.toLinearMap

@[simp] theorem mem_realDualAnnihilator (P : Submodule ℂ (Carrier V))
    (a : Carrier (Module.Dual ℝ V)) :
    a ∈ realDualAnnihilator P ↔ ∀ x ∈ P, dualComplexificationEquiv a x = 0 :=
  Submodule.mem_dualAnnihilator (dualComplexificationEquiv a)

theorem realDualAnnihilator_conjugate (P : Submodule ℂ (Carrier V)) :
    conjSubmodule (realDualAnnihilator P) = realDualAnnihilator (conjSubmodule P) := by
  ext a
  rw [mem_conjSubmodule, mem_realDualAnnihilator, mem_realDualAnnihilator]
  constructor
  · intro h x hx
    have hh := h (conj x) ((mem_conjSubmodule P x).mp hx)
    rw [dualComplexificationEquiv_conjugation, conj_conj] at hh
    exact star_eq_zero.mp hh
  · intro h x hx
    rw [dualComplexificationEquiv_conjugation]
    have hh := h (conj x) ((mem_conjSubmodule P (conj x)).mpr (by simpa using hx))
    rw [hh, star_zero]


end RealComplexification
namespace RealHodgeStructure
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def dualOthers (H : RealHodgeStructure V) (i : ℤ × ℤ) : Submodule ℂ (Carrier V) :=
  ⨆ j : ℤ × ℤ,⨆ (_ : j≠(-i.1,-i.2)),H.component j

theorem dualOthers_conjugate (H : RealHodgeStructure V) (p q : ℤ) :
    conjSubmodule (H.dualOthers (p,q))=H.dualOthers (q,p) := by
  have hle : ∀ p q : ℤ,conjSubmodule (H.dualOthers (p,q))  ≤  H.dualOthers (q,p) := by
    intro p q
    simp only [dualOthers,conjSubmodule_iSup]
    refine iSup_le fun j => iSup_le fun hj => ?_
    rw [H.conjugate j.1 j.2]
    exact le_iSup_of_le (j.2,j.1) (le_iSup_of_le (by
      intro he
      apply hj
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)) le_rfl)
  apply le_antisymm (hle p q)
  intro x hx
  rw [mem_conjSubmodule]
  apply hle q p
  exact (mem_conjSubmodule _ _).mpr (by simpa using hx)

private theorem negativeDualRows_isInternal (H : RealHodgeStructure V) :
    DirectSum.IsInternal (fun i : ℤ × ℤ => (H.dualOthers i).dualAnnihilator) := by
  have h := InternalFamily.dualRows_isInternal H.component H.internal
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact h.submodule_iSupIndep.comp (f := fun i : ℤ × ℤ => (-i.1,-i.2))
      (by intro i j he; have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
          exact Prod.ext (neg_injective h1) (neg_injective h2))
  · apply top_unique
    rw [← h.submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    simpa [dualOthers,InternalFamily.dualRow] using
      (le_iSup (fun j : ℤ × ℤ => (H.dualOthers j).dualAnnihilator) (-i.1,-i.2))

def dual (H : RealHodgeStructure V) : RealHodgeStructure (Module.Dual ℝ V) where
  component i := realDualAnnihilator (H.dualOthers i)
  internal := by
    apply InternalFamily.comap_isInternal _ H.negativeDualRows_isInternal
      RealComplexification.dualComplexificationEquiv.toLinearMap
      RealComplexification.dualComplexificationEquiv.injective
    rw [LinearMap.range_eq_top_of_surjective _ RealComplexification.dualComplexificationEquiv.surjective]
    simp only [inf_top_eq]
    exact H.negativeDualRows_isInternal.submodule_iSup_eq_top
  conjugate := by
    intro p q
    rw [realDualAnnihilator_conjugate,H.dualOthers_conjugate]

theorem dual_component (H : RealHodgeStructure V) (p q : ℤ) :
    H.dual.component (p,q)=realDualAnnihilator (⨆ j : ℤ × ℤ,⨆ (_ : j≠(-p,-q)),H.component j) := rfl

theorem dual_hodge_step (H : RealHodgeStructure V) (p : ℤ) :
    H.dual.hodge.step p=realDualAnnihilator (H.hodge.step (1-p)) := by
  apply Submodule.map_injective_of_injective RealComplexification.dualComplexificationEquiv.injective
  change (⨆ i : ℤ × ℤ,⨆ (_ : p ≤ i.1),realDualAnnihilator (H.dualOthers i)).map _ = _
  simp only [Submodule.map_iSup,realDualAnnihilator,
    Submodule.map_comap_eq_of_surjective RealComplexification.dualComplexificationEquiv.surjective]
  change _ = (⨆ i : ℤ × ℤ,⨆ (_ : 1-p ≤ i.1),H.component i).dualAnnihilator
  have he := InternalFamily.dualRows_annihilator_subfamily H.component H.internal {i | 1-p ≤ i.1}
  change (⨆ i : ℤ × ℤ,⨆ (_ : 1-p ≤ i.1),H.component i).dualAnnihilator = _ at he
  rw [he]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le (-i.1,-i.2) (le_iSup_of_le (by change ¬ (1-p ≤ -i.1); omega) (by
      simp [dualOthers,InternalFamily.dualRow]))
  · refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le (-i.1,-i.2) (le_iSup_of_le (by change ¬ (1-p ≤ i.1) at hi; omega) (by
      simp [dualOthers,InternalFamily.dualRow]))
end RealHodgeStructure
namespace RealHodgeMorphism
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  {H : RealHodgeStructure V} {G : RealHodgeStructure U}

def dual (f : RealHodgeMorphism H G) : RealHodgeMorphism G.dual H.dual where
  linear := f.linear.dualMap
  preserves := by
    intro i
    rintro y ⟨a,ha,rfl⟩
    change a∈realDualAnnihilator (G.dualOthers i) at ha
    change f.linear.dualMap.baseChange ℂ a∈realDualAnnihilator (H.dualOthers i)
    rw [mem_realDualAnnihilator] at ha ⊢
    intro x hx
    rw [RealComplexification.dualComplexificationEquiv_naturality]
    apply ha
    exact splitFamily_map_le H.component G.component (f.linear.baseChange ℂ) f.preserves
      {j | j≠(-i.1,-i.2)} ⟨x,hx,rfl⟩

@[simp] theorem dual_id (H : RealHodgeStructure V) : (id H).dual=id H.dual := by
  apply linear_ext
  ext a x
  rfl

theorem dual_comp {T : Type*} [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    {J : RealHodgeStructure T} (g : RealHodgeMorphism G J) (f : RealHodgeMorphism H G) :
    (g.comp f).dual=f.dual.comp g.dual := by
  apply linear_ext
  ext a x
  rfl
end RealHodgeMorphism
end CodexAIGC.MixedHodge