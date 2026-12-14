import CodexAIGCKoszulBottomStabilization
import CodexAIGCKoszulTopExteriorExact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ZeroObject

namespace CodexAIGC.KoszulInitialStabilization

open KoszulCohomologyNaturality SymmetricExteriorDifferential
open HomologyCycleClassNormalization
variable {M N : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

def empty (M N : Type) [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] : Term M N 0 0 :=
  SymmetricPower.tprod ℚ (Fin.elim0 : Fin 0 → M) ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ 0 (Fin.elim0 : Fin 0 → N)

def unit (M N : Type) [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] :
    ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (Term M N 0 0) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (empty M N))

theorem unit_isIso (M N : Type) [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] : IsIso (unit M N) := by
  let s : SymmetricPower ℚ (Fin 0) M ≃ₗ[ℚ] ℚ := KoszulTopExteriorExact.degreeZeroEquiv
  let t := exteriorPower.zeroEquiv ℚ N
  let e : Term M N 0 0 ≃ₗ[ℚ] ℚ :=
    (TensorProduct.congr s t).trans (TensorProduct.lid ℚ ℚ)
  have he : e (empty M N) = 1 := by
    change (TensorProduct.lid ℚ ℚ) ((TensorProduct.congr s t)
      (SymmetricPower.tprod ℚ (Fin.elim0 : Fin 0 → M) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ 0 (Fin.elim0 : Fin 0 → N))) = 1
    rw [TensorProduct.congr_tmul, KoszulTopExteriorExact.degreeZeroEquiv_tprod,
      exteriorPower.zeroEquiv_ιMulti]
    simp
  have hu : e.symm (1 : ℚ) = empty M N :=
    (congrArg e.symm he).symm.trans (e.symm_apply_apply _)
  have h : unit M N = (e.symm.toModuleIso).hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • empty M N = e.symm r
    rw [← hu, ← map_smul, smul_eq_mul, mul_one]
  rw [h]
  infer_instance

def shortComplex : ShortComplex (ModuleCat ℚ) :=
  ShortComplex.mk (0 : 0 ⟶ ModuleCat.of ℚ (Term M N 0 0))
    (0 : ModuleCat.of ℚ (Term M N 0 0) ⟶ 0) (by simp)

attribute [local implicit_reducible] shortComplex

def classIso : ModuleCat.of ℚ (Term M N 0 0) ≅ (shortComplex (M := M) (N := N)).homology := by
  let S := shortComplex (M := M) (N := N)
  letI : IsIso S.homologyπ := S.isIso_homologyπ rfl
  exact (S.cyclesIsoX₂ rfl).symm ≪≫ asIso S.homologyπ

def cycle (v : Term M N 0 0) : (shortComplex (M := M) (N := N)).g.hom.ker :=
  ⟨v, by simp [shortComplex]⟩

theorem classIso_apply (v : Term M N 0 0) :
    (classIso (M := M) (N := N)).hom v =
      cycleClass (shortComplex (M := M) (N := N)) (cycle v) := by
  let S := shortComplex (M := M) (N := N)
  change S.homologyπ ((S.cyclesIsoX₂ rfl).inv v) =
    S.homologyπ (S.moduleCatCyclesIso.inv (cycle v))
  congr 1
  apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  exact (ConcreteCategory.congr_hom (S.cyclesIsoX₂ rfl).inv_hom_id v).trans
    (cycles_value S (cycle v)).symm

def transition (f : M →ₗ[ℚ] N) (x : f.ker) :
    shortComplex (M := M) (N := N) ⟶ KoszulBottomStabilization.shortComplex f 0 where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom (TensorProduct.map
    (SymmetricPowerPrepend.map (R := ℚ) 0 x.val) LinearMap.id)
  τ₃ := 0
  comm₁₂ := by simp [shortComplex]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    change (d f 0 0).comp (TensorProduct.map
      (SymmetricPowerPrepend.map (R := ℚ) 0 x.val) LinearMap.id) = 0
    apply SymmetricPowerMap.tensor_ext
    intro v w
    have hz : exteriorPower.ιMulti ℚ 1 (Fin.cons (0 : N) w) = 0 :=
      (exteriorPower.ιMulti ℚ 1).map_coord_zero 0 rfl
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
      SymmetricPowerPrepend.map_tprod, LinearMap.id_apply, d_pure,
      LinearMap.zero_apply]
    change (∑ i : Fin 1, _) = 0
    rw [Fin.sum_univ_one]
    simp only [Fin.cons_zero, LinearMap.mem_ker.mp x.property, hz, TensorProduct.tmul_zero]

def coefficientMap (f : M →ₗ[ℚ] N) (x : f.ker) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) 0 0) ⟶
      ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) 1 0) :=
  ModuleCat.ofHom (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) 0 x)
    (LinearMap.id : (⋀[ℚ]^0 (N ⧸ f.range)) →ₗ[ℚ] _))

theorem cycle_comm (f : M →ₗ[ℚ] N) (x : f.ker) :
    mapCycle (transition f x) (cycle (empty M N)) =
      bottomCycleMap f 0 (coefficientMap f x (empty f.ker (N ⧸ f.range))) := by
  apply Subtype.ext
  change TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) 0 x.val)
      LinearMap.id (empty M N) =
    bottomTermMap f 0 (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) 0 x)
      (LinearMap.id : (⋀[ℚ]^0 (N ⧸ f.range)) →ₗ[ℚ] _)
        (empty f.ker (N ⧸ f.range)))
  simp only [empty, TensorProduct.map_tmul,
    SymmetricPowerPrepend.map_tprod, LinearMap.id_apply, bottomTermMap_pure]
  have hv : (Fin.cons x.val (Fin.elim0 : Fin 0 → M) : Fin 1 → M) =
      fun i => ((Fin.cons x (Fin.elim0 : Fin 0 → f.ker) : Fin 1 → f.ker) i).val := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  exact congrArg (fun v => SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ 0 (Fin.elim0 : Fin 0 → N)) hv

theorem homology_comm (f : M →ₗ[ℚ] N) (x : f.ker) :
    unit M N ≫ (classIso (M := M) (N := N)).hom ≫
        ShortComplex.homologyMap (transition f x) =
      unit f.ker (N ⧸ f.range) ≫ coefficientMap f x ≫
        (KoszulBottomStabilization.classIso f 0).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ShortComplex.homologyMap (transition f x)
      ((classIso (M := M) (N := N)).hom (r • empty M N)) =
    (KoszulBottomStabilization.classIso f 0).hom
      (coefficientMap f x (r • empty f.ker (N ⧸ f.range)))
  simp only [map_smul]
  congr 1
  rw [classIso_apply]
  exact (cycleClass_naturality (transition f x) (cycle (empty M N))).trans
    (congrArg (cycleClass (KoszulBottomStabilization.shortComplex f 0)) (cycle_comm f x))

/-- The initial zero-to-one transition has the same canonical normalized
class formula as all later transitions. Its source is the actual empty
tensor, and the exponent-zero coefficient map is invertible. -/
theorem homology_isIso (f : M →ₗ[ℚ] N) (x : f.ker)
    (e : f.ker ≃ₗ[ℚ] ℚ) (he : e x = 1) :
    IsIso (ShortComplex.homologyMap (transition f x)) := by
  let i := unit M N ≫ (classIso (M := M) (N := N)).hom
  let j := unit f.ker (N ⧸ f.range) ≫ coefficientMap f x ≫
    (KoszulBottomStabilization.classIso f 0).hom
  letI : IsIso (unit M N) := unit_isIso M N
  letI : IsIso (unit f.ker (N ⧸ f.range)) := unit_isIso _ _
  letI : IsIso (coefficientMap f x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (KoszulRankOneTransition.tensor_prepend_bijective e x he 0 _)
  letI : IsIso i := by dsimp [i]; infer_instance
  letI : IsIso j := by dsimp [j]; infer_instance
  have h : ShortComplex.homologyMap (transition f x) = inv i ≫ j := by
    apply (cancel_epi i).mp
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact homology_comm f x
  rw [h]
  infer_instance

end CodexAIGC.KoszulInitialStabilization

#print axioms CodexAIGC.KoszulInitialStabilization.unit_isIso
#print axioms CodexAIGC.KoszulInitialStabilization.homology_comm
#print axioms CodexAIGC.KoszulInitialStabilization.homology_isIso
