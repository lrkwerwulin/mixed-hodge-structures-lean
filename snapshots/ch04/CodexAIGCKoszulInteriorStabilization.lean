import CodexAIGCKoszulInteriorClassCycle
import CodexAIGCKoszulRankOneTransition

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace CodexAIGC.KoszulInteriorStabilization

open KoszulCohomologyNaturality KoszulInteriorClassCycle
open HomologyCycleClassNormalization

universe u
variable {M N : Type u} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

/-- The actual unit-prepending map of the adjacent linear Koszul maps. -/
def transition (f : M →ₗ[ℚ] N) (x : f.ker) (a q : ℕ) :
    KoszulInteriorHomology.shortComplex f a q ⟶
      KoszulInteriorHomology.shortComplex f (a+1) q where
  τ₁ := ModuleCat.ofHom (TensorProduct.map
    (SymmetricPowerPrepend.map (R := ℚ) (a+2) x.val) LinearMap.id)
  τ₂ := ModuleCat.ofHom (TensorProduct.map
    (SymmetricPowerPrepend.map (R := ℚ) (a+1) x.val) LinearMap.id)
  τ₃ := ModuleCat.ofHom (TensorProduct.map
    (SymmetricPowerPrepend.map (R := ℚ) a x.val) LinearMap.id)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact SymmetricExteriorTransition.comm f x.val (LinearMap.mem_ker.mp x.property) (a+1) q
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact SymmetricExteriorTransition.comm f x.val (LinearMap.mem_ker.mp x.property) a (q+1)

def coefficientMap (f : M →ₗ[ℚ] N) (x : f.ker) (a q : ℕ) :
    ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) (a+1) (q+1)) ⟶
      ModuleCat.of ℚ (Term f.ker (N ⧸ f.range) (a+2) (q+1)) :=
  ModuleCat.ofHom (TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) (a+1) x)
    (LinearMap.id : (⋀[ℚ]^(q+1) (N ⧸ f.range)) →ₗ[ℚ] _))

theorem coefficientMap_pure (f : M →ₗ[ℚ] N) (x : f.ker) (a q : ℕ)
    (v : Fin (a+1) → f.ker) (w : Fin (q+1) → N ⧸ f.range) :
    coefficientMap f x a q (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w) =
      SymmetricPower.tprod ℚ (Fin.cons x v) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ (q+1) w := by
  change TensorProduct.map _ _ _ = _
  rw [TensorProduct.map_tmul, SymmetricPowerPrepend.map_tprod, LinearMap.id_apply]

theorem transition_pureCycle (f : M →ₗ[ℚ] N) (x : f.ker) (a q : ℕ)
    (v : Fin (a+1) → f.ker) (w : Fin (q+1) → N) :
    mapCycle (transition f x a q) (pureCycle f a q v w) =
      pureCycle f (a+1) q (Fin.cons x v) w := by
  apply Subtype.ext
  change TensorProduct.map _ _
    (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
      exteriorPower.ιMulti ℚ (q+1) w) = _
  rw [TensorProduct.map_tmul, SymmetricPowerPrepend.map_tprod, LinearMap.id_apply]
  have hv : (Fin.cons x.val (fun i => (v i).val) : Fin ((a+1)+1) → M) =
      fun i => ((Fin.cons x v : Fin ((a+1)+1) → f.ker) i).val := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact congrArg (fun y => SymmetricPower.tprod ℚ y ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) w) hv

/-- The actual induced homology map acts on canonical classes by the
specified kernel-unit prepend. -/
theorem homology_comm (f : M →ₗ[ℚ] N) (x : f.ker) (a q : ℕ) :
    (interiorClassIso f a q).hom ≫ ShortComplex.homologyMap (transition f x a q) =
      coefficientMap f x a q ≫ (interiorClassIso f (a+1) q).hom := by
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro v y
  choose w hw using fun i => f.range.mkQ_surjective (y i)
  have hy : y = fun i => f.range.mkQ (w i) := (funext hw).symm
  rw [hy]
  let z := SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i))
  change ShortComplex.homologyMap (transition f x a q) ((interiorClassIso f a q).hom z) =
    (interiorClassIso f (a+1) q).hom (coefficientMap f x a q z)
  have hS := interiorClassIso_pure f a q v w
  have hT := interiorClassIso_pure f (a+1) q (Fin.cons x v) w
  have hC := coefficientMap_pure f x a q v (fun i => f.range.mkQ (w i))
  exact (congrArg (ShortComplex.homologyMap (transition f x a q)) hS).trans
    ((cycleClass_naturality (transition f x a q) (pureCycle f a q v w)).trans
      ((congrArg (cycleClass (KoszulInteriorHomology.shortComplex f (a+1) q))
        (transition_pureCycle f x a q v w)).trans
        (hT.symm.trans (congrArg (interiorClassIso f (a+1) q).hom hC.symm))))

/-- A normalized rank-one kernel makes this actual homology map invertible. -/
theorem homology_isIso (f : M →ₗ[ℚ] N) (x : f.ker)
    (e : f.ker ≃ₗ[ℚ] ℚ) (he : e x = 1) (a q : ℕ) :
    IsIso (ShortComplex.homologyMap (transition f x a q)) := by
  let i := interiorClassIso f a q
  let j := interiorClassIso f (a+1) q
  let c := coefficientMap f x a q
  letI : IsIso c := (ConcreteCategory.isIso_iff_bijective c).mpr
    (KoszulRankOneTransition.tensor_prepend_bijective e x he (a+1) _)
  have h : ShortComplex.homologyMap (transition f x a q) = i.inv ≫ c ≫ j.hom := by
    apply (cancel_epi i.hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact homology_comm f x a q
  rw [h]
  infer_instance

end CodexAIGC.KoszulInteriorStabilization

#print axioms CodexAIGC.KoszulInteriorStabilization.transition
#print axioms CodexAIGC.KoszulInteriorStabilization.homology_comm
#print axioms CodexAIGC.KoszulInteriorStabilization.homology_isIso
