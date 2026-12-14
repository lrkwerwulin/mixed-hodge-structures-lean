import CodexAIGCRealHodgeHomUniversal

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace RealHodgeStructure
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

def concentratedZero (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    RealHodgeStructure V where
  component i := if i=(0,0) then ⊤ else ⊥
  internal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i=(0,0)
      · subst i
        simp only [ite_true]
        have he : (⨆ j : ℤ × ℤ,⨆ (_ : j≠(0,0)),if j=(0,0) then
            (⊤ : Submodule ℂ (Carrier V)) else ⊥)=⊥ := by
          apply eq_bot_iff.mpr
          refine iSup_le fun j => iSup_le fun hj => ?_
          simp [hj]
        rw [he]; exact disjoint_bot_right
      · simp [hi]
    · apply top_unique
      exact le_iSup_of_le (0,0) (by simp)
  conjugate := by
    intro p q
    by_cases hp : p=0 <;> by_cases hq : q=0 <;> simp [hp,hq]

theorem tensor_component_le (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (d : ℤ × ℤ) (P : Submodule ℂ (Carrier (V ⊗[ℝ] U)))
    (h : ∀ i j : ℤ × ℤ,∀ x∈H.component i,∀ y∈G.component j,
      (i.1+j.1,i.2+j.2)=d →
      RealComplexification.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y)∈P) :
    (H.tensor G).component d  ≤  P := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  rintro x ⟨y,⟨t,rfl⟩,rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b => exact h i.1 i.2 a a.property b b.property hi
  | add a b ha hb => simpa only [map_add] using P.add_mem ha hb

theorem tensor_component_tmul (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i j : ℤ × ℤ) {x : Carrier V} {y : Carrier U}
    (hx : x∈H.component i) (hy : y∈G.component j) :
    RealComplexification.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y)∈
      (H.tensor G).component (i.1+j.1,i.2+j.2) := by
  have hle : H.tensorPairComponent G (i,j)  ≤  (H.tensor G).component (i.1+j.1,i.2+j.2) :=
    le_iSup_of_le (i,j) (le_iSup_of_le rfl le_rfl)
  exact hle ⟨x ⊗ₜ[ℂ] y,⟨⟨x,hx⟩ ⊗ₜ[ℂ] ⟨y,hy⟩,rfl⟩,rfl⟩
end RealHodgeStructure

namespace RealHodgeMorphism
open RealComplexification
variable {V U T : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]

def ofTensor (H : RealHodgeStructure V) (G : RealHodgeStructure U) (J : RealHodgeStructure T)
    (f : V ⊗[ℝ] U →ₗ[ℝ] T)
    (h : ∀ i j : ℤ × ℤ,∀ x∈H.component i,∀ y∈G.component j,
      f.baseChange ℂ (RealComplexification.tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y))∈
        J.component (i.1+j.1,i.2+j.2)) : RealHodgeMorphism (H.tensor G) J where
  linear := f
  preserves := by
    intro d
    apply Submodule.map_le_iff_le_comap.mpr
    apply H.tensor_component_le G d
    intro i j x hx y hy hd
    exact hd ▸ h i j x hx y hy

def equivInverse {H : RealHodgeStructure V} {G : RealHodgeStructure U}
    (e : V ≃ₗ[ℝ] U) (h : ∀ i,(H.component i).map (e.toLinearMap.baseChange ℂ) ≤ G.component i) :
    RealHodgeMorphism G H where
  linear := e.symm.toLinearMap
  preserves := by
    intro i
    have hs := splitFamily_strict_component H.component G.component H.internal G.internal
      (e.toLinearMap.baseChange ℂ) h i
    have he : (H.component i).map (e.toLinearMap.baseChange ℂ)=G.component i := by
      change (H.component i).map (e.toLinearMap.baseChange ℂ)=
        LinearMap.range (e.toLinearMap.baseChange ℂ) ⊓ G.component i at hs
      have hsurj : Function.Surjective (e.toLinearMap.baseChange ℂ) := (e.baseChange ℝ ℂ).surjective
      rw [LinearMap.range_eq_top_of_surjective _ hsurj,top_inf_eq] at hs
      exact hs
    rw [← he,← Submodule.map_comp,← LinearMap.baseChange_comp]
    have hi : e.symm.toLinearMap.comp e.toLinearMap=LinearMap.id := by ext x; simp
    rw [hi,LinearMap.baseChange_id,Submodule.map_id]
end RealHodgeMorphism

namespace RealComplexification
variable {V U T : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

theorem tensor_comm_tmul (x : Carrier V) (y : Carrier U) :
    (TensorProduct.comm ℝ V U).toLinearMap.baseChange ℂ
      (tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y))=
      tensorComplexificationEquiv.symm (y ⊗ₜ[ℂ] x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w u => simp [mul_comm]
    | add a b ha hb => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,ha,hb]
  | add a b ha hb => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,ha,hb]

theorem tensor_assoc_tmul (x : Carrier V) (y : Carrier U) (z : Carrier T) :
    (TensorProduct.assoc ℝ V U T).toLinearMap.baseChange ℂ
      (tensorComplexificationEquiv.symm (tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))=
      tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] tensorComplexificationEquiv.symm (y ⊗ₜ[ℂ] z)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b u =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c t => simp [mul_assoc]
      | add r s hr hs => simp only [TensorProduct.tmul_add,map_add,hr,hs]
    | add r s hr hs => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,hr,hs]
  | add r s hr hs => simp only [TensorProduct.add_tmul,map_add,hr,hs]
end RealComplexification

namespace RealHodgeMorphism
open RealComplexification
variable {V U T : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]

def tensorComm (H : RealHodgeStructure V) (G : RealHodgeStructure U) :
    RealHodgeMorphism (H.tensor G) (G.tensor H) :=
  ofTensor H G (G.tensor H) (TensorProduct.comm ℝ V U).toLinearMap (by
    intro i j x hx y hy
    rw [tensor_comm_tmul]
    simpa only [add_comm] using G.tensor_component_tmul H j i hy hx)

def tensorAssoc (H : RealHodgeStructure V) (G : RealHodgeStructure U) (J : RealHodgeStructure T) :
    RealHodgeMorphism ((H.tensor G).tensor J) (H.tensor (G.tensor J)) :=
  ofTensor (H.tensor G) J (H.tensor (G.tensor J)) (TensorProduct.assoc ℝ V U T).toLinearMap (by
    intro i j x hx z hz
    let l : Carrier (V ⊗[ℝ] U) →ₗ[ℂ] Carrier (V ⊗[ℝ] (U ⊗[ℝ] T)) :=
      ((TensorProduct.assoc ℝ V U T).toLinearMap.baseChange ℂ).comp
        (RealComplexification.tensorComplexificationEquiv.symm.toLinearMap.comp
          ((TensorProduct.mk ℂ (Carrier (V ⊗[ℝ] U)) (Carrier T)).flip z))
    have hh : (H.tensor G).component i  ≤ 
        ((H.tensor (G.tensor J)).component (i.1+j.1,i.2+j.2)).comap l := by
      apply H.tensor_component_le G i
      intro a b u hu v hv hab
      change (TensorProduct.assoc ℝ V U T).toLinearMap.baseChange ℂ
        (RealComplexification.tensorComplexificationEquiv.symm
          (RealComplexification.tensorComplexificationEquiv.symm (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z))∈
          (H.tensor (G.tensor J)).component (i.1+j.1,i.2+j.2)
      rw [tensor_assoc_tmul]
      have hm := H.tensor_component_tmul (G.tensor J) a (b.1+j.1,b.2+j.2) hu
        (G.tensor_component_tmul J b j hv hz)
      have h1 : a.1+b.1=i.1 := congrArg Prod.fst hab
      have h2 : a.2+b.2=i.2 := congrArg Prod.snd hab
      simpa only [← add_assoc,h1,h2] using hm
    exact hh hx)

def tensorAssocInv (H : RealHodgeStructure V) (G : RealHodgeStructure U) (J : RealHodgeStructure T) :
    RealHodgeMorphism (H.tensor (G.tensor J)) ((H.tensor G).tensor J) :=
  equivInverse (TensorProduct.assoc ℝ V U T) (tensorAssoc H G J).preserves
end RealHodgeMorphism
end CodexAIGC.MixedHodge