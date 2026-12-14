import CodexAIGCRealHodgeHom

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RealHodgeStructure
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

theorem hom_component_iff (H : RealHodgeStructure V) (G : RealHodgeStructure U)
    (d : ℤ × ℤ) (a : Carrier (V →ₗ[ℝ] U)) :
    a∈(H.hom G).component d ↔ ∀ i : ℤ × ℤ,∀ x∈H.component i,
      RealComplexification.homComplexification a x∈G.component (d.1+i.1,d.2+i.2) := by
  constructor
  · intro ha i x hx; exact H.hom_component_evaluation G d i ha hx
  · intro ha
    classical
    letI : Fintype {i : ℤ × ℤ // H.component i≠⊥} := H.finite_support.fintype
    let B := fun i : {i : ℤ × ℤ // H.component i≠⊥} => H.component i.val
    have hB : DirectSum.IsInternal B := DirectSum.isInternal_ne_bot_iff.mpr H.internal
    let P := fun i : {i : ℤ × ℤ // H.component i≠⊥} =>
      ⨆ j : ℤ × ℤ,⨆ (_ : j≠i.val),H.component j
    have hq : ∀ i,P i ≤ LinearMap.ker (InternalDualRows.projection B hB i) := by
      intro i
      refine iSup_le fun j => iSup_le fun hj => ?_
      intro x hx
      by_cases hz : H.component j=⊥
      · have hx0 : x=0 := by rw [hz] at hx; exact hx
        rw [hx0]
        exact Submodule.zero_mem _
      · exact InternalDualRows.projection_other B hB i ⟨j,hz⟩
          (by intro he; exact hj (congrArg Subtype.val he)) ⟨x,hx⟩
    let u := (dualTensorHomEquiv ℂ (Carrier V) (Carrier U)).symm
      (RealComplexification.homComplexificationEquiv a)
    have hu : u∈⨆ i : {i : ℤ × ℤ // H.component i≠⊥},
        tensorSubspace (P i).dualAnnihilator (G.component (d.1+i.val.1,d.2+i.val.2)) :=
      tensorHom_mem_iSup_of_factors B hB (RealComplexification.homComplexificationEquiv a) P
        (fun i => G.component (d.1+i.val.1,d.2+i.val.2)) hq (by
          intro i x
          rw [RealComplexification.homComplexificationEquiv_apply]
          exact ha i.val x.val x.property)
    let e := TensorProduct.congr (RealComplexification.dualComplexificationEquiv (V := V))
      (LinearEquiv.refl ℂ (Carrier U))
    let L := RealComplexification.tensorComplexificationEquiv.symm.toLinearMap.comp e.symm.toLinearMap
    have ht : L u∈(H.dual.tensor G).component d := by
      have hle : (⨆ i : {i : ℤ × ℤ // H.component i≠⊥},
          tensorSubspace (P i).dualAnnihilator (G.component (d.1+i.val.1,d.2+i.val.2))).map L ≤
          (H.dual.tensor G).component d := by
        rw [Submodule.map_iSup]
        refine iSup_le fun i => ?_
        have hi : tensorDegree ((-i.val.1,-i.val.2),(d.1+i.val.1,d.2+i.val.2))=d := by
          ext <;> dsimp [tensorDegree] <;> omega
        apply le_trans _ (le_iSup_of_le ((-i.val.1,-i.val.2),(d.1+i.val.1,d.2+i.val.2))
          (le_iSup_of_le hi le_rfl))
        rw [Submodule.map_comp]
        apply Submodule.map_mono
        change (tensorSubspace (P i).dualAnnihilator (G.component (d.1+i.val.1,d.2+i.val.2))).map
          (TensorProduct.map RealComplexification.dualComplexificationEquiv.symm.toLinearMap
            (LinearMap.id : Carrier U →ₗ[ℂ] Carrier U)) ≤
          tensorSubspace (H.dual.component (-i.val.1,-i.val.2)) (G.component (d.1+i.val.1,d.2+i.val.2))
        apply tensorSubspace_map_le_of_preserves
        · intro x hx
          change RealComplexification.dualComplexificationEquiv
            (RealComplexification.dualComplexificationEquiv.symm x)∈
            (H.dualOthers (-i.val.1,-i.val.2)).dualAnnihilator
          simpa only [LinearEquiv.apply_symm_apply,dualOthers,neg_neg] using hx
        · intro x hx; exact hx
      exact hle ⟨u,hu,rfl⟩
    refine ⟨L u,ht,?_⟩
    apply RealComplexification.homComplexificationEquiv.injective
    rw [RealComplexification.complexified_tensor_to_hom_equiv]
    change dualTensorHomEquiv ℂ (Carrier V) (Carrier U)
      (e (RealComplexification.tensorComplexificationEquiv
        (RealComplexification.tensorComplexificationEquiv.symm (e.symm u)))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact (dualTensorHomEquiv ℂ (Carrier V) (Carrier U)).apply_symm_apply _
end CodexAIGC.MixedHodge.RealHodgeStructure
namespace CodexAIGC.MixedHodge.RealComplexification
variable {V U V' U' T : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T] [Module ℝ T]

def realHomMap (f : V' →ₗ[ℝ] V) (g : U →ₗ[ℝ] U') :
    (V →ₗ[ℝ] U) →ₗ[ℝ] (V' →ₗ[ℝ] U') where
  toFun a := g.comp (a.comp f)
  map_add' a b := by ext x; simp
  map_smul' z a := by ext x; simp

@[simp] theorem realHomMap_apply (f : V' →ₗ[ℝ] V) (g : U →ₗ[ℝ] U') (a : V →ₗ[ℝ] U) :
    realHomMap f g a=g.comp (a.comp f) := rfl

theorem homComplexification_homMap (f : V' →ₗ[ℝ] V) (g : U →ₗ[ℝ] U')
    (a : Carrier (V →ₗ[ℝ] U)) :
    homComplexification ((realHomMap f g).baseChange ℂ a)=
      (g.baseChange ℂ).comp ((homComplexification a).comp (f.baseChange ℂ)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb,LinearMap.add_comp,LinearMap.comp_add]
  | tmul z a =>
    simp only [LinearMap.baseChange_tmul,homComplexification_tmul,realHomMap_apply,
      LinearMap.baseChange_comp,LinearMap.comp_smul,LinearMap.smul_comp]

def realHomComposition : (U →ₗ[ℝ] T) ⊗[ℝ] (V →ₗ[ℝ] U) →ₗ[ℝ] (V →ₗ[ℝ] T) :=
  TensorProduct.lift {
    toFun g := {
      toFun f := g.comp f
      map_add' f h := by ext x; exact g.map_add _ _
      map_smul' r f := by ext x; exact g.map_smul r _ }
    map_add' g h := by ext f x; rfl
    map_smul' r g := by ext f x; rfl }

@[simp] theorem realHomComposition_tmul (g : U →ₗ[ℝ] T) (f : V →ₗ[ℝ] U) :
    realHomComposition (g ⊗ₜ[ℝ] f)=g.comp f := rfl

theorem complexified_hom_composition (a : Carrier (U →ₗ[ℝ] T)) (b : Carrier (V →ₗ[ℝ] U))
    (x : Carrier V) :
    homComplexification (realHomComposition.baseChange ℂ
      (tensorComplexificationEquiv.symm (a ⊗ₜ[ℂ] b))) x=
        homComplexification a (homComplexification b x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z g =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul w f =>
      simp [LinearMap.baseChange_comp,smul_smul,mul_comm]
    | add b c hb hc => simp only [TensorProduct.tmul_add,map_add,LinearMap.add_apply,hb,hc]
  | add a c ha hc => simp only [TensorProduct.add_tmul,map_add,LinearMap.add_apply,ha,hc]
end CodexAIGC.MixedHodge.RealComplexification

namespace CodexAIGC.MixedHodge.RealHodgeMorphism
open RealComplexification
variable {V U V' U' : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
  [AddCommGroup U'] [Module ℝ U'] [FiniteDimensional ℝ U']
  {H : RealHodgeStructure V} {G : RealHodgeStructure U}
  {H' : RealHodgeStructure V'} {G' : RealHodgeStructure U'}

def homMap (f : RealHodgeMorphism H' H) (g : RealHodgeMorphism G G') :
    RealHodgeMorphism (H.hom G) (H'.hom G') where
  linear := RealComplexification.realHomMap f.linear g.linear
  preserves := by
    intro i
    rintro a ⟨b,hb,rfl⟩
    rw [RealHodgeStructure.hom_component_iff]
    intro j x hx
    rw [homComplexification_homMap]
    exact g.preserves (i.1+j.1,i.2+j.2)
      ⟨RealComplexification.homComplexification b (f.linear.baseChange ℂ x),
        H.hom_component_evaluation G i j hb (f.preserves j ⟨x,hx,rfl⟩),rfl⟩

@[simp] theorem homMap_id (H : RealHodgeStructure V) (G : RealHodgeStructure U) :
    homMap (id H) (id G)=id (H.hom G) := by apply linear_ext; ext a x; rfl

theorem homMap_comp {V'' U'' : Type*}
    [AddCommGroup V''] [Module ℝ V''] [FiniteDimensional ℝ V'']
    [AddCommGroup U''] [Module ℝ U''] [FiniteDimensional ℝ U'']
    {H'' : RealHodgeStructure V''} {G'' : RealHodgeStructure U''}
    (f : RealHodgeMorphism H' H) (f' : RealHodgeMorphism H'' H')
    (g : RealHodgeMorphism G G') (g' : RealHodgeMorphism G' G'') :
    homMap (f.comp f') (g'.comp g)=(homMap f' g').comp (homMap f g) := by
  apply linear_ext
  ext a x
  rfl
end CodexAIGC.MixedHodge.RealHodgeMorphism

namespace CodexAIGC.MixedHodge.RealHodgeStructure
open RealComplexification
variable {V U T : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]

def homComposition (H : RealHodgeStructure V) (G : RealHodgeStructure U) (J : RealHodgeStructure T) :
    RealHodgeMorphism ((G.hom J).tensor (H.hom G)) (H.hom J) where
  linear := RealComplexification.realHomComposition
  preserves := by
    intro d
    change (⨆ i : TensorIndex,⨆ (_ : tensorDegree i=d),(G.hom J).tensorPairComponent (H.hom G) i).map _ ≤ _
    simp only [Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun hi => ?_
    rintro a ⟨b,⟨c,⟨u,rfl⟩,rfl⟩,rfl⟩
    change RealComplexification.realHomComposition.baseChange ℂ
      (RealComplexification.tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u))∈(H.hom J).component d
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.mapIncl,TensorProduct.map_tmul,Submodule.subtype_apply]
      rw [hom_component_iff]
      intro j x hx
      rw [complexified_hom_composition]
      have hm := G.hom_component_evaluation J i.1 (i.2.1+j.1,i.2.2+j.2) a.property
        (H.hom_component_evaluation G i.2 j b.property hx)
      have h1 : i.1.1+i.2.1=d.1 := congrArg Prod.fst hi
      have h2 : i.1.2+i.2.2=d.2 := congrArg Prod.snd hi
      simpa only [← add_assoc,h1,h2] using hm
    | add u v hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
end CodexAIGC.MixedHodge.RealHodgeStructure