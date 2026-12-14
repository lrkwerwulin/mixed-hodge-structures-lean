import CodexAIGCMixedTensorFunctor
import CodexAIGCMixedHomFiltrationHelpers

/-! Associativity of actual tensor convolution subspaces. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
section Generic
variable {K M N L : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup L] [Module K L]

theorem tensorSubspace_assoc_le (P : Submodule K M) (Q : Submodule K N)
    (R : Submodule K L) :
    (tensorSubspace (tensorSubspace P Q) R).map
      (TensorProduct.assoc K M N L).toLinearMap ≤ tensorSubspace P (tensorSubspace Q R) := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    obtain ⟨b, hb⟩ := a.property
    have he : (a : M ⊗[K] N) = TensorProduct.mapIncl P Q b := hb.symm
    simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype, he]
    have hl : ∀ b : P ⊗[K] Q,
        (TensorProduct.assoc K M N L) (TensorProduct.mapIncl P Q b ⊗ₜ[K] (c : L)) ∈
          tensorSubspace P (tensorSubspace Q R) := by
      intro b
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        refine ⟨x ⊗ₜ[K] ⟨(y : N) ⊗ₜ[K] (c : L), ⟨y ⊗ₜ[K] c, rfl⟩⟩, ?_⟩
        simp [TensorProduct.mapIncl]
      | add x y hx hy =>
        simpa only [map_add, TensorProduct.add_tmul] using Submodule.add_mem _ hx hy
    exact hl b
  | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy

theorem tensorConvolution_assoc_le (P : ℤ → Submodule K M) (Q : ℤ → Submodule K N)
    (R : ℤ → Submodule K L) (n : ℤ) :
    (⨆ a : ℤ, tensorSubspace (⨆ b : ℤ, tensorSubspace (P b) (Q (a-b))) (R (n-a))).map
      (TensorProduct.assoc K M N L).toLinearMap ≤
      ⨆ b : ℤ, tensorSubspace (P b) (⨆ c : ℤ, tensorSubspace (Q c) (R (n-b-c))) := by
  simp only [tensorSubspace_iSup_left, Submodule.map_iSup]
  refine iSup_le fun a => iSup_le fun b => ?_
  refine (tensorSubspace_assoc_le _ _ _).trans ?_
  apply le_iSup_of_le b
  apply tensorSubspace_mono le_rfl
  have he : n-b-(a-b)=n-a := by omega
  simpa only [he] using le_iSup (fun c : ℤ => tensorSubspace (Q c) (R (n-b-c))) (a-b)
end Generic


section TensorMapImages
variable {K M N M' N' : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
theorem tensorSubspace_map_eq (P : Submodule K M) (Q : Submodule K N)
    (f : M →ₗ[K] M') (g : N →ₗ[K] N') :
    (tensorSubspace P Q).map (TensorProduct.map f g) = tensorSubspace (P.map f) (Q.map g) := by
  unfold tensorSubspace
  rw [← LinearMap.range_comp, ← TensorProduct.map_comp]
  simp only [TensorProduct.range_map, LinearMap.range_comp, Submodule.range_subtype]
end TensorMapImages



section Assembly
open Complexification
variable {V U T : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup T] [Module ℚ T]

def tensorLeftComplexAssembly :
    ((Carrier V ⊗[ℂ] Carrier U) ⊗[ℂ] Carrier T) →ₗ[ℂ] Carrier ((V ⊗[ℚ] U) ⊗[ℚ] T) :=
  tensorComplexificationEquiv.symm.toLinearMap.comp
    (TensorProduct.map tensorComplexificationEquiv.symm.toLinearMap (LinearMap.id : Carrier T →ₗ[ℂ] Carrier T))

def tensorRightComplexAssembly :
    (Carrier V ⊗[ℂ] (Carrier U ⊗[ℂ] Carrier T)) →ₗ[ℂ] Carrier (V ⊗[ℚ] (U ⊗[ℚ] T)) :=
  tensorComplexificationEquiv.symm.toLinearMap.comp
    (TensorProduct.map (LinearMap.id : Carrier V →ₗ[ℂ] Carrier V) tensorComplexificationEquiv.symm.toLinearMap)

theorem tensorComplexification_assoc_naturality :
    ((TensorProduct.assoc ℚ V U T).toLinearMap.baseChange ℂ).comp tensorLeftComplexAssembly =
    tensorRightComplexAssembly.comp (TensorProduct.assoc ℂ (Carrier V) (Carrier U) (Carrier T)).toLinearMap := by
  ext v u t
  simp [tensorLeftComplexAssembly, tensorRightComplexAssembly,
    tensorComplexificationEquiv_symm_tmul]
end Assembly

section HodgeAssembly
open Complexification
variable {V U T : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]

theorem tensorLeft_hodge_assembly (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (J : MixedHodgeStructure T) (p : ℤ) :
    ((H.tensor G).tensor J).hodge.step p =
    (⨆ a : ℤ, tensorSubspace (⨆ b : ℤ, tensorSubspace (H.hodge.step b) (G.hodge.step (a-b)))
      (J.hodge.step (p-a))).map tensorLeftComplexAssembly := by
  simp only [MixedHodgeStructure.tensor_hodge_step, tensorLeftComplexAssembly,
    Submodule.map_comp, Submodule.map_iSup, tensorSubspace_map_eq, Submodule.map_id]

theorem tensorRight_hodge_assembly (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (J : MixedHodgeStructure T) (p : ℤ) :
    (H.tensor (G.tensor J)).hodge.step p =
    (⨆ b : ℤ, tensorSubspace (H.hodge.step b) (⨆ c : ℤ, tensorSubspace (G.hodge.step c)
      (J.hodge.step (p-b-c)))).map tensorRightComplexAssembly := by
  simp only [MixedHodgeStructure.tensor_hodge_step, tensorRightComplexAssembly,
    Submodule.map_comp, Submodule.map_iSup, tensorSubspace_map_eq, Submodule.map_id]

/-- The canonical rational associator preserves the actual mixed tensor filtrations. -/
def MixedHodgeMorphism.tensorAssoc (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (J : MixedHodgeStructure T) : MixedHodgeMorphism ((H.tensor G).tensor J) (H.tensor (G.tensor J)) where
  linear := (TensorProduct.assoc ℚ V U T).toLinearMap
  weight_preserves := by
    intro n
    simp only [MixedHodgeStructure.tensor_weight_step]
    exact tensorConvolution_assoc_le _ _ _ n
  hodge_preserves := by
    intro p
    rw [tensorLeft_hodge_assembly, ← Submodule.map_comp,
      tensorComplexification_assoc_naturality, Submodule.map_comp, tensorRight_hodge_assembly]
    exact Submodule.map_mono (tensorConvolution_assoc_le _ _ _ p)

@[simp] theorem MixedHodgeMorphism.tensorAssoc_tmul (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (J : MixedHodgeStructure T) (v : V) (u : U) (t : T) :
    (tensorAssoc H G J).linear ((v ⊗ₜ[ℚ] u) ⊗ₜ[ℚ] t) = v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] t) := rfl
end HodgeAssembly

section Inverse
variable {V U T : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
namespace MixedHodgeMorphism

/-- The inverse associator, derived from verified tensor symmetries and associativity. -/
def tensorAssocInv (H : MixedHodgeStructure V) (G : MixedHodgeStructure U)
    (J : MixedHodgeStructure T) : MixedHodgeMorphism (H.tensor (G.tensor J)) ((H.tensor G).tensor J) :=
  (tensorComm J (H.tensor G)).comp
    (((id J).tensor (tensorComm G H)).comp
      ((tensorAssoc J G H).comp
        ((tensorComm H (J.tensor G)).comp ((id H).tensor (tensorComm G J)))))

@[simp] theorem tensorAssocInv_linear (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (J : MixedHodgeStructure T) :
    (tensorAssocInv H G J).linear = (TensorProduct.assoc ℚ V U T).symm.toLinearMap := by
  ext v u t
  rfl

@[simp] theorem tensorAssocInv_comp (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (J : MixedHodgeStructure T) :
    (tensorAssocInv H G J).comp (tensorAssoc H G J) = id ((H.tensor G).tensor J) := by
  apply linear_ext
  ext v u t
  rfl

@[simp] theorem tensorAssoc_comp_inv (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (J : MixedHodgeStructure T) :
    (tensorAssoc H G J).comp (tensorAssocInv H G J) = id (H.tensor (G.tensor J)) := by
  apply linear_ext
  ext v u t
  rfl
end MixedHodgeMorphism
end Inverse

section Naturality
variable {V U T V' U' T' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup U'] [Module ℚ U'] [FiniteDimensional ℚ U']
  [AddCommGroup T'] [Module ℚ T'] [FiniteDimensional ℚ T']
  {H : MixedHodgeStructure V} {G : MixedHodgeStructure U} {J : MixedHodgeStructure T}
  {H' : MixedHodgeStructure V'} {G' : MixedHodgeStructure U'} {J' : MixedHodgeStructure T'}

theorem MixedHodgeMorphism.tensorAssoc_naturality (f : MixedHodgeMorphism H H')
    (g : MixedHodgeMorphism G G') (h : MixedHodgeMorphism J J') :
    (tensorAssoc H' G' J').comp ((f.tensor g).tensor h) =
      (f.tensor (g.tensor h)).comp (tensorAssoc H G J) := by
  apply linear_ext
  ext v u t
  rfl
end Naturality

section Pentagon
variable {V U T S : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  [AddCommGroup S] [Module ℚ S] [FiniteDimensional ℚ S]

/-- The canonical mixed tensor associator satisfies the pentagon identity. -/
theorem MixedHodgeMorphism.tensorAssoc_pentagon (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) (J : MixedHodgeStructure T) (L : MixedHodgeStructure S) :
    (tensorAssoc H G (J.tensor L)).comp (tensorAssoc (H.tensor G) J L) =
    ((id H).tensor (tensorAssoc G J L)).comp
      ((tensorAssoc H (G.tensor J) L).comp ((tensorAssoc H G J).tensor (id L))) := by
  apply linear_ext
  ext v u t s
  rfl
end Pentagon
end CodexAIGC.MixedHodge
