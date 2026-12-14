import CodexAIGCKoszulInteriorStabilization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open scoped ZeroObject

namespace CodexAIGC.KoszulTopStabilization

open KoszulCohomologyNaturality SymmetricExteriorDifferential
open HomologyCycleClassNormalization

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

def shortComplex (f : M →ₗ[ℚ] N) (q : ℕ) : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.mk (ModuleCat.ofHom (d f 0 q))
    (0 : ModuleCat.of ℚ (Term M N 0 (q+1)) ⟶ 0) (by simp)

attribute [local implicit_reducible] shortComplex

def boundaryIso (f : M →ₗ[ℚ] N) (q : ℕ) :
    (shortComplex f q).homology ≅ ModuleCat.of ℚ (BoundaryQuotient f 0 q) := by
  let S := shortComplex f q
  letI : IsIso S.homologyι := S.isIso_homologyι rfl
  exact asIso S.homologyι ≪≫ S.moduleCatOpcyclesIso

/-- The canonical top coefficient class is the same incoming-boundary
class, regarded as actual homology because the outgoing map is zero. -/
def classIso (f : M →ₗ[ℚ] N) (q : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) 0 (q+1)) ≅
      (shortComplex f q).homology :=
  topClassIso f q ≪≫ (boundaryIso f q).symm

def pureCycle (f : M →ₗ[ℚ] N) (q : ℕ) (v : Fin 0 → f.ker) (w : Fin (q+1) → N) :
    (shortComplex f q).g.hom.ker :=
  ⟨SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) w, by apply LinearMap.mem_ker.mpr; rfl⟩

theorem classIso_pure (f : M →ₗ[ℚ] N) (q : ℕ)
    (v : Fin 0 → f.ker) (w : Fin (q+1) → N) :
    (classIso f q).hom
        (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i))) =
      cycleClass (shortComplex f q) (pureCycle f q v w) := by
  let e := boundaryIso f q
  let z := SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i))
  have hclass : e.hom ((classIso f q).hom z) = classMap f 0 q z := by
    change e.hom (e.inv (classMap f 0 q z)) = _
    exact ConcreteCategory.congr_hom e.inv_hom_id _
  have hc : e.hom (cycleClass (shortComplex f q) (pureCycle f q v w)) =
      (d f 0 q).range.mkQ (pureCycle f q v w).val :=
    cycleClass_boundary (shortComplex f q) (pureCycle f q v w)
  apply ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
  exact hclass.trans ((classMap_generator f 0 q v w).trans hc.symm)

/-- The finite top term has no outgoing differential; its transition to
the next finite stage is nevertheless the actual kernel-unit prepend. -/
def transition (f : M →ₗ[ℚ] N) (x : f.ker) (q : ℕ) :
    shortComplex f q ⟶ KoszulInteriorHomology.shortComplex f 0 q where
  τ₁ := ModuleCat.ofHom (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) 1 x.val) LinearMap.id)
  τ₂ := ModuleCat.ofHom (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) 0 x.val) LinearMap.id)
  τ₃ := 0
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact SymmetricExteriorTransition.comm f x.val (LinearMap.mem_ker.mp x.property) 0 q
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact SymmetricExteriorTransition.boundary f x.val (LinearMap.mem_ker.mp x.property) (q+1)

def coefficientMap (f : M →ₗ[ℚ] N) (x : f.ker) (q : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) 0 (q+1)) ⟶
      ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) 1 (q+1)) :=
  ModuleCat.ofHom (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) 0 x)
    (LinearMap.id : (⋀[ℚ]^(q+1) (N ⧸ f.range)) →ₗ[ℚ] _))

theorem coefficientMap_pure (f : M →ₗ[ℚ] N) (x : f.ker) (q : ℕ)
    (v : Fin 0 → f.ker) (w : Fin (q+1) → N ⧸ f.range) :
    coefficientMap f x q (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w) =
      SymmetricPower.tprod ℚ (Fin.cons x v) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w := by
  change TensorProduct.map _ _ _ = _
  rw [TensorProduct.map_tmul, SymmetricPowerPrepend.map_tprod, LinearMap.id_apply]

theorem transition_pureCycle (f : M →ₗ[ℚ] N) (x : f.ker) (q : ℕ)
    (v : Fin 0 → f.ker) (w : Fin (q+1) → N) :
    mapCycle (transition f x q) (pureCycle f q v w) =
      KoszulInteriorClassCycle.pureCycle f 0 q (Fin.cons x v) w := by
  apply Subtype.ext
  change TensorProduct.map _ _
    (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
      exteriorPower.ιMulti ℚ (q+1) w) = _
  rw [TensorProduct.map_tmul, SymmetricPowerPrepend.map_tprod, LinearMap.id_apply]
  have hv : (Fin.cons x.val (fun i => (v i).val) : Fin 1 → M) =
      fun i => ((Fin.cons x v : Fin 1 → f.ker) i).val := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  exact congrArg (fun y => SymmetricPower.tprod ℚ y ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) w) hv

theorem homology_comm (f : M →ₗ[ℚ] N) (x : f.ker) (q : ℕ) :
    (classIso f q).hom ≫ ShortComplex.homologyMap (transition f x q) =
      coefficientMap f x q ≫ (interiorClassIso f 0 q).hom := by
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro v y
  choose w hw using fun i => f.range.mkQ_surjective (y i)
  have hy : y = fun i => f.range.mkQ (w i) := (funext hw).symm
  rw [hy]
  let z := SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i))
  change ShortComplex.homologyMap (transition f x q) ((classIso f q).hom z) =
    (interiorClassIso f 0 q).hom (coefficientMap f x q z)
  have hS := classIso_pure f q v w
  have hT := KoszulInteriorClassCycle.interiorClassIso_pure f 0 q (Fin.cons x v) w
  have hC := coefficientMap_pure f x q v (fun i => f.range.mkQ (w i))
  exact (congrArg (ShortComplex.homologyMap (transition f x q)) hS).trans
    ((cycleClass_naturality (transition f x q) (pureCycle f q v w)).trans
      ((congrArg (cycleClass (KoszulInteriorHomology.shortComplex f 0 q))
        (transition_pureCycle f x q v w)).trans
        (hT.symm.trans (congrArg (interiorClassIso f 0 q).hom hC.symm))))

theorem homology_isIso (f : M →ₗ[ℚ] N) (x : f.ker)
    (e : f.ker ≃ₗ[ℚ] ℚ) (he : e x = 1) (q : ℕ) :
    IsIso (ShortComplex.homologyMap (transition f x q)) := by
  let i := classIso f q
  let j := interiorClassIso f 0 q
  let c := coefficientMap f x q
  letI : IsIso c := (ConcreteCategory.isIso_iff_bijective c).mpr
    (KoszulRankOneTransition.tensor_prepend_bijective e x he 0 _)
  have h : ShortComplex.homologyMap (transition f x q) = i.inv ≫ c ≫ j.hom := by
    apply (cancel_epi i.hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact homology_comm f x q
  rw [h]
  infer_instance

end CodexAIGC.KoszulTopStabilization

#print axioms CodexAIGC.KoszulTopStabilization.classIso_pure
#print axioms CodexAIGC.KoszulTopStabilization.homology_comm
#print axioms CodexAIGC.KoszulTopStabilization.homology_isIso
