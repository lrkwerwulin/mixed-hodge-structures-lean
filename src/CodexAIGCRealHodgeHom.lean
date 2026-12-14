import CodexAIGCRealHodgeDual

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
/-- The canonical action of the real Hom space after scalar extension. -/
def homComplexification : Carrier (V →ₗ[ℝ] U) →ₗ[ℂ] Carrier V →ₗ[ℂ] Carrier U :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (LinearMap.baseChangeHom ℝ ℂ V U))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
@[simp] theorem homComplexification_tmul (z : ℂ) (f : V →ₗ[ℝ] U) :
    homComplexification (z ⊗ₜ[ℝ] f) = z • f.baseChange ℂ := rfl

/-- Actual real evaluation, before scalar extension. -/
def realHomEvaluation : (V →ₗ[ℝ] U) ⊗[ℝ] V →ₗ[ℝ] U :=
  TensorProduct.lift (LinearMap.id : (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] U))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
@[simp] theorem realHomEvaluation_tmul (f : V →ₗ[ℝ] U) (v : V) :
    realHomEvaluation (f ⊗ₜ[ℝ] v) = f v := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
theorem complexified_hom_evaluation (a : Carrier (V →ₗ[ℝ] U)) (x : Carrier V) :
    realHomEvaluation.baseChange ℂ (tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] x)) =
      homComplexification a x := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ha, hb]

omit [FiniteDimensional ℝ U] in
theorem complexified_tensor_to_hom (a : Carrier (Module.Dual ℝ V)) (b : Carrier U) (x : Carrier V) :
    homComplexification ((dualTensorHomEquiv ℝ V U).toLinearMap.baseChange ℂ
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


/-- The canonical complexification of the actual real Hom space is an equivalence. -/
def homComplexificationEquiv : Carrier (V →ₗ[ℝ] U) ≃ₗ[ℂ] Carrier V →ₗ[ℂ] Carrier U :=
  ((TensorProduct.isBaseChange ℝ V ℂ).linearMapLeftRight
    (TensorProduct.isBaseChange ℝ U ℂ)).equiv

omit [FiniteDimensional ℝ U] in
@[simp] theorem homComplexificationEquiv_tmul_apply (z w : ℂ) (f : V →ₗ[ℝ] U) (v : V) :
    homComplexificationEquiv (z ⊗ₜ[ℝ] f) (w ⊗ₜ[ℝ] v) = (z*w) ⊗ₜ[ℝ] f v := by
  rw [show w ⊗ₜ[ℝ] v = w • (1 ⊗ₜ[ℝ] v) by rw [TensorProduct.smul_tmul']; simp]
  simp only [homComplexificationEquiv,IsBaseChange.equiv_tmul,LinearMap.smul_apply,map_smul]
  have h := IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange ℝ V ℂ)
    (TensorProduct.mk ℝ ℂ U 1) f v
  change IsBaseChange.linearMapLeftRightHom (TensorProduct.isBaseChange ℝ V ℂ)
    (TensorProduct.mk ℝ ℂ U 1) f (1 ⊗ₜ[ℝ] v) = 1 ⊗ₜ[ℝ] f v at h
  rw [h]
  simp [TensorProduct.smul_tmul',smul_eq_mul,mul_comm]

omit [FiniteDimensional ℝ U] in
theorem homComplexificationEquiv_apply (a : Carrier (V →ₗ[ℝ] U)) :
    homComplexificationEquiv a = homComplexification a := by
  apply LinearMap.ext
  intro x
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul',smul_eq_mul]
    | add x y hx hy => simp only [map_add,hx,hy]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

omit [FiniteDimensional ℝ U] in
theorem homComplexification_injective : Function.Injective (homComplexification (V := V) (U := U)) := by
  intro a b hab
  apply homComplexificationEquiv.injective
  simpa only [homComplexificationEquiv_apply] using hab

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
/-- Evaluation respects the genuine real conjugations on all three spaces. -/
theorem homComplexification_conjugation (a : Carrier (V →ₗ[ℝ] U)) (x : Carrier V) :
    homComplexification (conj a) (conj x) = conj (homComplexification a x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul',smul_eq_mul,star_mul,mul_comm]
    | add x y hx hy => simp only [map_add,hx,hy]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]


omit [FiniteDimensional ℝ U] in
theorem complexified_tensor_to_hom_equiv (t : Carrier (Module.Dual ℝ V ⊗[ℝ] U)) :
    homComplexificationEquiv (((dualTensorHomEquiv ℝ V U).toLinearMap.baseChange ℂ) t)=
      dualTensorHomEquiv ℂ (Carrier V) (Carrier U)
        ((TensorProduct.congr dualComplexificationEquiv (LinearEquiv.refl ℂ (Carrier U)))
          (tensorComplexificationEquiv t)) := by
  obtain ⟨u,rfl⟩ := tensorComplexificationEquiv.symm.surjective t
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    apply LinearMap.ext
    intro x
    rw [homComplexificationEquiv_apply,complexified_tensor_to_hom]
    simp [dualTensorHomEquiv]
  | add u v hu hv => simp only [map_add,hu,hv]
end RealComplexification
namespace RealHodgeStructure
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

def transport (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) : RealHodgeStructure U where
  component i := (H.component i).map (e.toLinearMap.baseChange ℂ)
  internal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact LinearMap.iSupIndep_map _ (e.baseChange ℝ ℂ).injective H.components_independent
    · rw [← Submodule.map_iSup,H.internal.submodule_iSup_eq_top,Submodule.map_top]
      exact LinearMap.range_eq_top_of_surjective _ (e.baseChange ℝ ℂ).surjective
  conjugate := by intro p q; rw [real_conjSubmodule_map_baseChange,H.conjugate]

theorem transport_hodge_step (H : RealHodgeStructure V) (e : V ≃ₗ[ℝ] U) (p : ℤ) :
    (H.transport e).hodge.step p=(H.hodge.step p).map (e.toLinearMap.baseChange ℂ) := by
  simp only [hodge,step,transport,Submodule.map_iSup]

def hom (H : RealHodgeStructure V) (G : RealHodgeStructure U) : RealHodgeStructure (V →ₗ[ℝ] U) :=
  (H.dual.tensor G).transport (dualTensorHomEquiv ℝ V U)

theorem hom_component (H : RealHodgeStructure V) (G : RealHodgeStructure U) (p q : ℤ) :
    (H.hom G).component (p,q)=((H.dual.tensor G).component (p,q)).map
      ((dualTensorHomEquiv ℝ V U).toLinearMap.baseChange ℂ) := rfl

theorem hom_hodge_evaluation (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (r s : ℤ) {a : Carrier (V →ₗ[ℝ] U)} {x : Carrier V}
    (ha : a∈(H.hom G).hodge.step r) (hx : x∈H.hodge.step s) :
    RealComplexification.homComplexification a x∈G.hodge.step (s+r) := by
  rw [hom,transport_hodge_step,tensor_hodge_step] at ha
  have hle : (⨆ i : ℤ,(tensorSubspace (H.dual.hodge.step i) (G.hodge.step (r-i))).map
      RealComplexification.tensorComplexificationEquiv.symm.toLinearMap).map
        ((dualTensorHomEquiv ℝ V U).toLinearMap.baseChange ℂ)   ≤  
      (G.hodge.step (s+r)).comap ((LinearMap.applyₗ x).comp RealComplexification.homComplexification) := by
    simp only [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro y ⟨b,⟨t,⟨u,rfl⟩,rfl⟩,rfl⟩
    change RealComplexification.homComplexification
      (((dualTensorHomEquiv ℝ V U).toLinearMap.baseChange ℂ)
        (RealComplexification.tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u))) x∈G.hodge.step (s+r)
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.mapIncl,TensorProduct.map_tmul,Submodule.subtype_apply]
      rw [RealComplexification.complexified_tensor_to_hom]
      by_cases hi : 1-i  ≤  s
      · have hz := (mem_realDualAnnihilator _ _).mp
          (show a.val∈realDualAnnihilator (H.hodge.step (1-i)) from (H.dual_hodge_step i) ▸ a.property)
          x (H.hodge.antitone hi hx)
        rw [hz,zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (G.hodge.antitone (by omega) b.property)
    | add u v hu hv => simpa only [map_add,LinearMap.add_apply] using Submodule.add_mem _ hu hv
  exact hle ha

theorem hom_hodge_step_iff (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (r : ℤ) (a : Carrier (V →ₗ[ℝ] U)) :
    a∈(H.hom G).hodge.step r ↔ ∀ s : ℤ,∀ x∈H.hodge.step s,
      RealComplexification.homComplexification a x∈G.hodge.step (s+r) := by
  constructor
  · intro ha s x hx; exact H.hom_hodge_evaluation G r s ha hx
  · intro ha
    let u := (dualTensorHomEquiv ℂ (Carrier V) (Carrier U)).symm
      (RealComplexification.homComplexificationEquiv a)
    have hu : u∈⨆ i : ℤ,tensorSubspace (H.hodge.step (1-i)).dualAnnihilator (G.hodge.step (r-i)) :=
      tensorHom_decreasing_reverse_internal H.component H.internal (fun i => i.1)
        (fun p => H.hodge.step p) (fun p => G.hodge.step p) (fun p => rfl) r
        (RealComplexification.homComplexificationEquiv a) (by
          intro s x hx
          rw [RealComplexification.homComplexificationEquiv_apply]
          exact ha s x hx)
    let e := TensorProduct.congr (RealComplexification.dualComplexificationEquiv (V := V))
      (LinearEquiv.refl ℂ (Carrier U))
    let L := RealComplexification.tensorComplexificationEquiv.symm.toLinearMap.comp e.symm.toLinearMap
    have ht : L u∈(H.dual.tensor G).hodge.step r := by
      rw [tensor_hodge_step]
      have hle : (⨆ i : ℤ,tensorSubspace (H.hodge.step (1-i)).dualAnnihilator
          (G.hodge.step (r-i))).map L  ≤ 
          ⨆ i : ℤ,(tensorSubspace (H.dual.hodge.step i) (G.hodge.step (r-i))).map
            RealComplexification.tensorComplexificationEquiv.symm.toLinearMap := by
        rw [Submodule.map_iSup]
        refine iSup_le fun i => ?_
        apply le_iSup_of_le i
        rw [Submodule.map_comp]
        apply Submodule.map_mono
        change (tensorSubspace (H.hodge.step (1-i)).dualAnnihilator (G.hodge.step (r-i))).map
          (TensorProduct.map RealComplexification.dualComplexificationEquiv.symm.toLinearMap
            (LinearMap.id : Carrier U →ₗ[ℂ] Carrier U))  ≤  _
        apply tensorSubspace_map_le_of_preserves
        · intro x hx
          rw [H.dual_hodge_step]
          change RealComplexification.dualComplexificationEquiv
            (RealComplexification.dualComplexificationEquiv.symm x)∈(H.hodge.step (1-i)).dualAnnihilator
          simpa only [LinearEquiv.apply_symm_apply] using hx
        · intro x hx; exact hx
      exact hle ⟨u,hu,rfl⟩
    rw [hom,transport_hodge_step]
    refine ⟨L u,ht,?_⟩
    apply RealComplexification.homComplexificationEquiv.injective
    rw [RealComplexification.complexified_tensor_to_hom_equiv]
    change dualTensorHomEquiv ℂ (Carrier V) (Carrier U)
      (e (RealComplexification.tensorComplexificationEquiv
        (RealComplexification.tensorComplexificationEquiv.symm (e.symm u)))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact (dualTensorHomEquiv ℂ (Carrier V) (Carrier U)).apply_symm_apply _

private theorem hom_pair_evaluation (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i j k : ℤ × ℤ) {a : Carrier (Module.Dual ℝ V)} {b : Carrier U} {x : Carrier V}
    (ha : a∈H.dual.component i) (hb : b∈G.component j) (hx : x∈H.component k) :
    RealComplexification.dualComplexificationEquiv a x • b∈
      G.component (i.1+j.1+k.1,i.2+j.2+k.2) := by
  by_cases hk : k=(-i.1,-i.2)
  · have hd : (i.1+j.1+k.1,i.2+j.2+k.2)=j := by
      rw [hk]; ext <;> dsimp <;> omega
    rw [hd]
    exact (G.component j).smul_mem _ hb
  · have hz := (mem_realDualAnnihilator _ _).mp ha x
      ((le_iSup_of_le k (le_iSup_of_le hk le_rfl) : H.component k ≤ H.dualOthers i) hx)
    rw [hz,zero_smul]
    exact Submodule.zero_mem _

theorem hom_component_evaluation (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i j : ℤ × ℤ) {a : Carrier (V →ₗ[ℝ] U)} {x : Carrier V}
    (ha : a∈(H.hom G).component i) (hx : x∈H.component j) :
    RealComplexification.homComplexification a x∈G.component (i.1+j.1,i.2+j.2) := by
  have hle : ((H.hom G).component i)  ≤ 
      (G.component (i.1+j.1,i.2+j.2)).comap
        ((LinearMap.applyₗ x).comp RealComplexification.homComplexification) := by
    change (⨆ t : TensorIndex,⨆ (_ : tensorDegree t=i),H.dual.tensorPairComponent G t).map
      ((dualTensorHomEquiv ℝ V U).toLinearMap.baseChange ℂ)  ≤  _
    simp only [Submodule.map_iSup]
    refine iSup_le fun t => iSup_le fun ht => ?_
    rintro y ⟨b,⟨c,⟨u,rfl⟩,rfl⟩,rfl⟩
    change RealComplexification.homComplexification
      (((dualTensorHomEquiv ℝ V U).toLinearMap.baseChange ℂ)
        (RealComplexification.tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u))) x∈
      G.component (i.1+j.1,i.2+j.2)
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.mapIncl,TensorProduct.map_tmul,Submodule.subtype_apply]
      rw [RealComplexification.complexified_tensor_to_hom]
      have hm := H.hom_pair_evaluation G t.1 t.2 j a.property b.property hx
      have h1 : t.1.1+t.2.1=i.1 := congrArg Prod.fst ht
      have h2 : t.1.2+t.2.2=i.2 := congrArg Prod.snd ht
      simpa only [h1,h2] using hm
    | add u v hu hv => simpa only [map_add,LinearMap.add_apply] using Submodule.add_mem _ hu hv
  exact hle ha

def homEvaluation (H : RealHodgeStructure V) (G : RealHodgeStructure U) :
    RealHodgeMorphism ((H.hom G).tensor H) G where
  linear := RealComplexification.realHomEvaluation
  preserves := by
    intro d
    change (⨆ t : TensorIndex,⨆ (_ : tensorDegree t=d),(H.hom G).tensorPairComponent H t).map _  ≤  _
    simp only [Submodule.map_iSup]
    refine iSup_le fun t => iSup_le fun ht => ?_
    rintro y ⟨b,⟨c,⟨u,rfl⟩,rfl⟩,rfl⟩
    change RealComplexification.realHomEvaluation.baseChange ℂ
      (RealComplexification.tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u))∈G.component d
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.mapIncl,TensorProduct.map_tmul,Submodule.subtype_apply]
      rw [RealComplexification.complexified_hom_evaluation]
      have hm := H.hom_component_evaluation G t.1 t.2 a.property b.property
      exact ht ▸ hm
    | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
end RealHodgeStructure
end CodexAIGC.MixedHodge