import CodexAIGCKoszulInteriorStabilization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open scoped ZeroObject

namespace CodexAIGC.KoszulBottomStabilization

open KoszulCohomologyNaturality SymmetricExteriorDifferential
open HomologyCycleClassNormalization

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

def shortComplex (f : M →ₗ[ℚ] N) (a : ℕ) : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.mk (0 : 0 ⟶ ModuleCat.of ℚ (Term M N (a+1) 0))
    (ModuleCat.ofHom (d f a 0)) (by simp)

attribute [local implicit_reducible] shortComplex

/-- The existing bottom kernel isomorphism, with the actual homology
projection, specifies the degree-zero class map without a linear splitting. -/
def classIso (f : M →ₗ[ℚ] N) (a : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) (a+1) 0) ≅
      (shortComplex f a).homology := by
  let S := shortComplex f a
  letI : IsIso S.homologyπ := S.isIso_homologyπ rfl
  exact bottomClassIso f a ≪≫ S.moduleCatCyclesIso.symm ≪≫ asIso S.homologyπ

def transition (f : M →ₗ[ℚ] N) (x : f.ker) (a : ℕ) :
    shortComplex f a ⟶ shortComplex f (a+1) where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom (TensorProduct.map
    (SymmetricPowerPrepend.map (R := ℚ) (a+1) x.val) LinearMap.id)
  τ₃ := ModuleCat.ofHom (TensorProduct.map
    (SymmetricPowerPrepend.map (R := ℚ) a x.val) LinearMap.id)
  comm₁₂ := by simp [shortComplex]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact SymmetricExteriorTransition.comm f x.val (LinearMap.mem_ker.mp x.property) a 0

def coefficientMap (f : M →ₗ[ℚ] N) (x : f.ker) (a : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) (a+1) 0) ⟶
      ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) (a+2) 0) :=
  ModuleCat.ofHom (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) (a+1) x)
    (LinearMap.id : (⋀[ℚ]^0 (N ⧸ f.range)) →ₗ[ℚ] _))

theorem term_comm (f : M →ₗ[ℚ] N) (x : f.ker) (a : ℕ) :
    (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) (a+1) x.val)
      (LinearMap.id : (⋀[ℚ]^0 N) →ₗ[ℚ] _)).comp (bottomTermMap f a) =
    (bottomTermMap f (a+1)).comp (coefficientMap f x a).hom := by
  change _ = (bottomTermMap f (a+1)).comp
    (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) (a+1) x)
      (LinearMap.id : (⋀[ℚ]^0 (N ⧸ f.range)) →ₗ[ℚ] _))
  apply SymmetricPowerMap.tensor_ext
  intro v w
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
    SymmetricPowerPrepend.map_tprod, LinearMap.id_apply, bottomTermMap_pure]
  have hv : (Fin.cons x.val (fun i => (v i).val) : Fin ((a+1)+1) → M) =
      fun i => ((Fin.cons x v : Fin ((a+1)+1) → f.ker) i).val := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact congrArg (fun y => SymmetricPower.tprod ℚ y ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ 0 (Fin.elim0 : Fin 0 → N)) hv

theorem kernel_comm (f : M →ₗ[ℚ] N) (x : f.ker) (a : ℕ)
    (z : Term f.ker (N ⧸ f.range) (a+1) 0) :
    mapCycle (transition f x a) (bottomCycleMap f a z) =
      bottomCycleMap f (a+1) (coefficientMap f x a z) := by
  apply Subtype.ext
  exact LinearMap.congr_fun (term_comm f x a) z

/-- This statement covers degree zero for positive finite stages; the
initial exponent-zero stage has its own constant-unit normalization. -/
theorem homology_comm (f : M →ₗ[ℚ] N) (x : f.ker) (a : ℕ) :
    (classIso f a).hom ≫ ShortComplex.homologyMap (transition f x a) =
      coefficientMap f x a ≫ (classIso f (a+1)).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ShortComplex.homologyMap (transition f x a)
      (cycleClass (shortComplex f a) (bottomCycleMap f a z)) =
    cycleClass (shortComplex f (a+1))
      (bottomCycleMap f (a+1) (coefficientMap f x a z))
  exact (cycleClass_naturality (transition f x a) (bottomCycleMap f a z)).trans
    (congrArg (cycleClass (shortComplex f (a+1))) (kernel_comm f x a z))

theorem homology_isIso (f : M →ₗ[ℚ] N) (x : f.ker)
    (e : f.ker ≃ₗ[ℚ] ℚ) (he : e x = 1) (a : ℕ) :
    IsIso (ShortComplex.homologyMap (transition f x a)) := by
  let i := classIso f a
  let j := classIso f (a+1)
  let c := coefficientMap f x a
  letI : IsIso c := (ConcreteCategory.isIso_iff_bijective c).mpr
    (KoszulRankOneTransition.tensor_prepend_bijective e x he (a+1) _)
  have h : ShortComplex.homologyMap (transition f x a) = i.inv ≫ c ≫ j.hom := by
    apply (cancel_epi i.hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact homology_comm f x a
  rw [h]
  infer_instance

end CodexAIGC.KoszulBottomStabilization

#print axioms CodexAIGC.KoszulBottomStabilization.classIso
#print axioms CodexAIGC.KoszulBottomStabilization.homology_comm
#print axioms CodexAIGC.KoszulBottomStabilization.homology_isIso
