import CodexAIGCRealHodgeAbelian
import CodexAIGCPureTensorFiltration

noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
namespace RealComplexification
section Complexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]

/-- The actual complexification of the rational tensor product. -/
def tensorComplexificationEquiv :
    Carrier (V ⊗[ℝ] U) ≃ₗ[ℂ] Carrier V ⊗[ℂ] Carrier U :=
  TensorProduct.AlgebraTensorModule.distribBaseChange ℝ ℂ V U

@[simp] theorem tensorComplexificationEquiv_tmul (z : ℂ) (v : V) (u : U) :
    tensorComplexificationEquiv (z ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] u)) =
      (z ⊗ₜ[ℝ] v) ⊗ₜ[ℂ] (1 ⊗ₜ[ℝ] u) := rfl

@[simp] theorem tensorComplexificationEquiv_symm_tmul (z w : ℂ) (v : V) (u : U) :
    tensorComplexificationEquiv.symm ((z ⊗ₜ[ℝ] v) ⊗ₜ[ℂ] (w ⊗ₜ[ℝ] u)) =
      (z * w) ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] u) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul ℝ ℂ v u z w

/-- The tensor product of the two canonical conjugations is conjugate-semilinear. -/
def tensorConjugation : Carrier V ⊗[ℂ] Carrier U ≃ₛₗ[starRingEnd ℂ]
    Carrier V ⊗[ℂ] Carrier U := TensorProduct.congr conj conj

@[simp] theorem tensorConjugation_tmul (x : Carrier V) (y : Carrier U) :
    tensorConjugation (x ⊗ₜ[ℂ] y) = conj x ⊗ₜ[ℂ] conj y := rfl

/-- The scalar-extension comparison respects the actual rational conjugation. -/
theorem tensorComplexificationEquiv_conjugation (x : Carrier (V ⊗[ℝ] U)) :
    tensorComplexificationEquiv (conj x) = tensorConjugation (tensorComplexificationEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v u => simp
    | add t s ht hs => simp only [TensorProduct.tmul_add, map_add, ht, hs]
  | add x y hx hy => simp only [map_add, hx, hy]

end Complexification


end RealComplexification
namespace RealHodgeStructure
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

abbrev TensorIndex := (ℤ × ℤ) × (ℤ × ℤ)
def tensorDegree (i : TensorIndex) : ℤ × ℤ := (i.1.1+i.2.1,i.1.2+i.2.2)
def tensorPairComponent (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i : TensorIndex) : Submodule ℂ (Carrier (V ⊗[ℝ] U)) :=
  (tensorSubspace (H.component i.1) (G.component i.2)).map
    RealComplexification.tensorComplexificationEquiv.symm.toLinearMap

theorem tensorPairComponents_isInternal (H : RealHodgeStructure V) (G : RealHodgeStructure U) :
    DirectSum.IsInternal (H.tensorPairComponent G) := by
  have h := tensorSubspaces_isInternal H.component G.component H.internal G.internal
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LinearMap.iSupIndep_map RealComplexification.tensorComplexificationEquiv.symm.toLinearMap
      RealComplexification.tensorComplexificationEquiv.symm.injective h.submodule_iSupIndep
  · unfold tensorPairComponent
    rw [← Submodule.map_iSup,h.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top_of_surjective _ RealComplexification.tensorComplexificationEquiv.symm.surjective

private theorem tensorConjugation_mem (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i : TensorIndex) {x : Carrier V ⊗[ℂ] Carrier U}
    (hx : x∈tensorSubspace (H.component i.1) (G.component i.2)) :
    RealComplexification.tensorConjugation x∈tensorSubspace (H.component (i.1.2,i.1.1))
      (G.component (i.2.2,i.2.1)) := by
  obtain ⟨z,rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b =>
    have ha : conj (a : Carrier V)∈H.component (i.1.2,i.1.1) := by
      rw [← H.conjugate i.1.1 i.1.2,mem_conjSubmodule]
      simp
    have hb : conj (b : Carrier U)∈G.component (i.2.2,i.2.1) := by
      rw [← G.conjugate i.2.1 i.2.2,mem_conjSubmodule]
      simp
    exact ⟨(⟨conj a,ha⟩ ⊗ₜ[ℂ] ⟨conj b,hb⟩),rfl⟩
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb

private theorem tensorPairComponent_conj_le (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i : TensorIndex) : conjSubmodule (H.tensorPairComponent G i)  ≤ 
      H.tensorPairComponent G ((i.1.2,i.1.1),(i.2.2,i.2.1)) := by
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨RealComplexification.tensorConjugation z,tensorConjugation_mem H G i hz,?_⟩
  apply RealComplexification.tensorComplexificationEquiv.injective
  simp only [LinearEquiv.coe_coe]
  rw [RealComplexification.tensorComplexificationEquiv.apply_symm_apply,RealComplexification.tensorComplexificationEquiv_conjugation,
    RealComplexification.tensorComplexificationEquiv.apply_symm_apply]

theorem tensorPairComponent_conjugate (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (i : TensorIndex) : conjSubmodule (H.tensorPairComponent G i) =
      H.tensorPairComponent G ((i.1.2,i.1.1),(i.2.2,i.2.1)) := by
  apply le_antisymm (tensorPairComponent_conj_le H G i)
  intro x hx
  rw [mem_conjSubmodule]
  have h := tensorPairComponent_conj_le H G ((i.1.2,i.1.1),(i.2.2,i.2.1))
  apply h
  exact (mem_conjSubmodule _ _).mpr (by simpa using hx)

def tensor (H : RealHodgeStructure V) (G : RealHodgeStructure U) :
    RealHodgeStructure (V ⊗[ℝ] U) where
  component d := ⨆ i : TensorIndex,⨆ (_ : tensorDegree i=d),H.tensorPairComponent G i
  internal := groupedFamily_isInternal (H.tensorPairComponent G) tensorDegree
    (H.tensorPairComponents_isInternal G)
  conjugate := by
    intro p q
    have hle : conjSubmodule (⨆ i : TensorIndex,⨆ (_ : tensorDegree i=(p,q)),H.tensorPairComponent G i)  ≤ 
        ⨆ i : TensorIndex,⨆ (_ : tensorDegree i=(q,p)),H.tensorPairComponent G i := by
      simp only [conjSubmodule_iSup,tensorPairComponent_conjugate]
      refine iSup_le fun i => iSup_le fun hi => ?_
      have hd : tensorDegree ((i.1.2,i.1.1),(i.2.2,i.2.1))=(q,p) := by
        exact congrArg Prod.swap hi
      exact le_iSup_of_le ((i.1.2,i.1.1),(i.2.2,i.2.1)) (le_iSup_of_le hd le_rfl)
    apply le_antisymm hle
    intro x hx
    rw [mem_conjSubmodule]
    simp only [conjSubmodule_iSup,tensorPairComponent_conjugate] at hle
    have hrev : conjSubmodule (⨆ i : TensorIndex,⨆ (_ : tensorDegree i=(q,p)),H.tensorPairComponent G i)  ≤ 
        ⨆ i : TensorIndex,⨆ (_ : tensorDegree i=(p,q)),H.tensorPairComponent G i := by
      simp only [conjSubmodule_iSup,tensorPairComponent_conjugate]
      refine iSup_le fun i => iSup_le fun hi => ?_
      have hd : tensorDegree ((i.1.2,i.1.1),(i.2.2,i.2.1))=(p,q) := congrArg Prod.swap hi
      exact le_iSup_of_le ((i.1.2,i.1.1),(i.2.2,i.2.1)) (le_iSup_of_le hd le_rfl)
    apply hrev
    exact (mem_conjSubmodule _ _).mpr (by simpa using hx)

theorem tensor_component (H : RealHodgeStructure V) (G : RealHodgeStructure U) (p q : ℤ) :
    (H.tensor G).component (p,q)=
      ⨆ i : TensorIndex,⨆ (_ : tensorDegree i=(p,q)),H.tensorPairComponent G i := rfl

theorem tensor_hodge_step (H : RealHodgeStructure V) (G : RealHodgeStructure U) (p : ℤ) :
    (H.tensor G).hodge.step p = ⨆ a : ℤ,
      (tensorSubspace (H.hodge.step a) (G.hodge.step (p-a))).map
        RealComplexification.tensorComplexificationEquiv.symm.toLinearMap := by
  change (⨆ d : ℤ × ℤ,⨆ (_ : p  ≤  d.1),⨆ i : TensorIndex,
    ⨆ (_ : tensorDegree i=d),H.tensorPairComponent G i) = _
  apply le_antisymm
  · refine iSup_le fun d => iSup_le fun hp => iSup_le fun i => iSup_le fun hi => ?_
    have hfirst : i.1.1+i.2.1=d.1 := congrArg Prod.fst hi
    apply le_trans (Submodule.map_mono (tensorSubspace_mono
      (H.component_le_step i.1 le_rfl)
      (G.component_le_step i.2 (show p-i.1.1 ≤ i.2.1 by omega))))
    exact le_iSup (fun a : ℤ => (tensorSubspace (H.hodge.step a) (G.hodge.step (p-a))).map
      RealComplexification.tensorComplexificationEquiv.symm.toLinearMap) i.1.1
  · refine iSup_le fun a => ?_
    change (tensorSubspace (⨆ i : ℤ × ℤ,⨆ (_ : a  ≤  i.1),H.component i)
      (⨆ j : ℤ × ℤ,⨆ (_ : p-a  ≤  j.1),G.component j)).map _  ≤  _
    simp only [tensorSubspace_iSup_left,tensorSubspace_iSup_right,Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun hi => iSup_le fun j => iSup_le fun hj => ?_
    exact le_iSup_of_le (tensorDegree (j,i))
      (le_iSup_of_le (show p  ≤  (tensorDegree (j,i)).1 by dsimp [tensorDegree]; omega)
        (le_iSup_of_le (j,i) (le_iSup_of_le rfl le_rfl)))

end RealHodgeStructure
namespace RealComplexification
variable {V U V' U' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup U'] [Module ℝ U']
theorem tensorComplexification_map (f : V →ₗ[ℝ] V') (g : U →ₗ[ℝ] U')
    (x : Carrier V) (y : Carrier U) :
    (TensorProduct.map f g).baseChange ℂ (tensorComplexificationEquiv.symm (x ⊗ₜ[ℂ] y)) =
      tensorComplexificationEquiv.symm (f.baseChange ℂ x ⊗ₜ[ℂ] g.baseChange ℂ y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w u => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
end RealComplexification

namespace RealHodgeMorphism
open RealComplexification RealHodgeStructure
variable {V U V' U' : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
  [AddCommGroup U'] [Module ℝ U'] [FiniteDimensional ℝ U']
  {H : RealHodgeStructure V} {G : RealHodgeStructure U}
  {H' : RealHodgeStructure V'} {G' : RealHodgeStructure U'}

theorem tensorPair_map_le (f : RealHodgeMorphism H H') (g : RealHodgeMorphism G G')
    (i : TensorIndex) :
    (H.tensorPairComponent G i).map ((TensorProduct.map f.linear g.linear).baseChange ℂ)  ≤ 
      H'.tensorPairComponent G' i := by
  rintro x ⟨y,⟨z,⟨t,rfl⟩,rfl⟩,rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b =>
    have ha := f.preserves i.1 ⟨a,a.property,rfl⟩
    have hb := g.preserves i.2 ⟨b,b.property,rfl⟩
    refine ⟨f.linear.baseChange ℂ a ⊗ₜ[ℂ] g.linear.baseChange ℂ b,⟨⟨_,ha⟩ ⊗ₜ[ℂ] ⟨_,hb⟩,rfl⟩,?_⟩
    exact (RealComplexification.tensorComplexification_map f.linear g.linear a b).symm
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb

def tensor (f : RealHodgeMorphism H H') (g : RealHodgeMorphism G G') :
    RealHodgeMorphism (H.tensor G) (H'.tensor G') where
  linear := TensorProduct.map f.linear g.linear
  preserves := by
    intro d
    change (⨆ i : TensorIndex,⨆ (_ : tensorDegree i=d),H.tensorPairComponent G i).map _  ≤  _
    simp only [Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun hi => ?_
    exact (f.tensorPair_map_le g i).trans (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
end RealHodgeMorphism
end CodexAIGC.MixedHodge