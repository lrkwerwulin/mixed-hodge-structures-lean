import CodexAIGCMixedHom
import CodexAIGCMixedAbelian

/-! Actual rational Hodge classes W0 ∩ F0 and morphisms from Q(0).
This is the rational class identification used in Chapter 3, before the
integral and derived absolute Hodge cohomology constructions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

def rationalEmbedding (V : Type*) [AddCommGroup V] [Module ℚ V] :
    V →ₗ[ℚ] Carrier V := TensorProduct.mk ℚ ℂ V 1

omit [FiniteDimensional ℚ V] in
@[simp] theorem rationalEmbedding_apply (v : V) : rationalEmbedding V v=(1 : ℂ) ⊗ₜ[ℚ] v := rfl

def MixedHodgeStructure.hodgeClasses (H : MixedHodgeStructure V) : Submodule ℚ V :=
  H.weight.step 0 ⊓ ((H.hodge.step 0).restrictScalars ℚ).comap (rationalEmbedding V)

@[simp] theorem MixedHodgeStructure.mem_hodgeClasses (H : MixedHodgeStructure V) (v : V) :
    v ∈ H.hodgeClasses ↔ v ∈ H.weight.step 0 ∧ (1 : ℂ) ⊗ₜ[ℚ] v ∈ H.hodge.step 0 := Iff.rfl

theorem MixedHodgeStructure.hodgeClass_conjugate (H : MixedHodgeStructure V)
    (v : H.hodgeClasses) : (1 : ℂ) ⊗ₜ[ℚ] v.val ∈ conjSubmodule (H.hodge.step 0) := by
  rw [mem_conjSubmodule]
  simpa using v.property.2

def MixedHodgeStructure.hodgeClassMorphism (H : MixedHodgeStructure V) (v : H.hodgeClasses) :
    MixedHodgeMorphism (rationalTateMixed 0) H where
  linear := LinearMap.toSpanSingleton ℚ V v.val
  weight_preserves := by
    intro n
    change (if n < 0 then (⊥ : Submodule ℚ ℚ) else ⊤).map _ ≤ H.weight.step n
    by_cases hn : n < 0
    · simp [hn]
    · simp only [hn,if_false]
      rintro y ⟨q,hq,rfl⟩
      exact (H.weight.step n).smul_mem q ((H.weight.monotone (by omega)) v.property.1)
  hodge_preserves := by
    intro p
    change (if p ≤ 0 then (⊤ : Submodule ℂ (Carrier ℚ)) else ⊥).map _ ≤ H.hodge.step p
    by_cases hp : p ≤ 0
    · simp only [hp,if_true]
      rintro y ⟨x,hx,rfl⟩
      clear hx
      have hv : (1 : ℂ) ⊗ₜ[ℚ] v.val ∈ H.hodge.step p :=
        H.hodge.antitone hp v.property.2
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa only [map_add] using (H.hodge.step p).add_mem hx hy
      | tmul z q =>
        convert (H.hodge.step p).smul_mem (q • z) hv using 1
        simp [LinearMap.toSpanSingleton_apply,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
    · simp [hp]

def MixedHodgeMorphism.hodgeClass {H : MixedHodgeStructure V}
    (f : MixedHodgeMorphism (rationalTateMixed 0) H) : H.hodgeClasses :=
  ⟨f.linear 1,by
    constructor
    · apply f.weight_preserves 0
      refine ⟨1,?_,rfl⟩
      change 1 ∈ (if (0 : ℤ)<0 then (⊥ : Submodule ℚ ℚ) else ⊤)
      simp
    · have h := f.hodge_preserves 0
      apply h
      refine ⟨(1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ),?_,?_⟩
      · change _ ∈ (if (0 : ℤ)≤0 then (⊤ : Submodule ℂ (Carrier ℚ)) else ⊥)
        simp
      · simp⟩

def MixedHodgeStructure.hodgeClassesEquiv (H : MixedHodgeStructure V) :
    MixedHodgeMorphism (rationalTateMixed 0) H ≃ H.hodgeClasses where
  toFun := MixedHodgeMorphism.hodgeClass
  invFun := H.hodgeClassMorphism
  left_inv f := by
    apply MixedHodgeMorphism.linear_ext
    apply LinearMap.ext
    intro q
    change q • f.linear 1=f.linear q
    simpa using (f.linear.map_smul q (1 : ℚ)).symm
  right_inv v := by
    apply Subtype.ext
    change (1 : ℚ) • v.val=v.val
    simp

def MixedHodgeMorphism.mapHodgeClasses {H : MixedHodgeStructure V} {G : MixedHodgeStructure U}
    (f : MixedHodgeMorphism H G) : H.hodgeClasses →ₗ[ℚ] G.hodgeClasses :=
  (f.linear.comp H.hodgeClasses.subtype).codRestrict G.hodgeClasses (by
    intro v
    constructor
    · exact f.weight_preserves 0 ⟨v.val,v.property.1,rfl⟩
    · apply f.hodge_preserves 0
      exact ⟨(1 : ℂ) ⊗ₜ[ℚ] v.val,v.property.2,by simp⟩)

theorem MixedHodgeMorphism.mapHodgeClasses_hodgeClass {H : MixedHodgeStructure V}
    {G : MixedHodgeStructure U} (f : MixedHodgeMorphism H G)
    (g : MixedHodgeMorphism (rationalTateMixed 0) H) :
    f.mapHodgeClasses g.hodgeClass=(MixedHodgeMorphism.comp f g).hodgeClass := rfl

theorem MixedHodgeStructure.mem_hodgeClasses_hom_iff (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (f : V →ₗ[ℚ] U) :
    f ∈ (H.hom G).hodgeClasses ↔
      (∀ s, (H.weight.step s).map f ≤ G.weight.step s) ∧
      H.hodge.Preserves G.hodge (f.baseChange ℂ) := by
  rw [MixedHodgeStructure.mem_hodgeClasses,H.hom_weight_step_iff G 0,
    H.hom_hodge_step_iff G 0]
  simp only [add_zero,homComplexification_tmul,one_smul]
  constructor
  · rintro ⟨hW,hF⟩
    constructor
    · intro s
      rintro y ⟨x,hx,rfl⟩
      exact hW s x hx
    · intro s
      rintro y ⟨x,hx,rfl⟩
      exact hF s x hx
  · rintro ⟨hW,hF⟩
    exact ⟨fun s x hx => hW s ⟨x,hx,rfl⟩,fun s x hx => hF s ⟨x,hx,rfl⟩⟩

def MixedHodgeStructure.homHodgeClassesEquiv (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) : MixedHodgeMorphism H G ≃ (H.hom G).hodgeClasses where
  toFun f := ⟨f.linear,(H.mem_hodgeClasses_hom_iff G f.linear).mpr
    ⟨f.weight_preserves,f.hodge_preserves⟩⟩
  invFun v := {
    linear := v.val
    weight_preserves := ((H.mem_hodgeClasses_hom_iff G v.val).mp v.property).1
    hodge_preserves := ((H.mem_hodgeClasses_hom_iff G v.val).mp v.property).2 }
  left_inv f := by apply MixedHodgeMorphism.linear_ext; rfl
  right_inv v := by apply Subtype.ext; rfl

end CodexAIGC.MixedHodge
