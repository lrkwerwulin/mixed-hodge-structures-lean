import CodexAIGCKoszulRankOne
import CodexAIGCKoszulPresheafTermUnit
import CodexAIGCKoszulGlobalExponential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct BigOperators

namespace CodexAIGC.KoszulRankOne

open KoszulCohomologyNaturality MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable {T : TopCat.{0}}

abbrev basePresheaf (T : TopCat.{0}) :=
  (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of ℚ ℚ)

private def component (N : ModuleCat ℚ) (a q : ℕ) :
    tensorObj ((SymmetricPowerStalk.power a).obj (ModuleCat.of ℚ ℚ))
      ((ExteriorPowerStalk.power q).obj N) ≅ (ExteriorPowerStalk.power q).obj N :=
  ((TensorProduct.congr (symmetricEquiv (R := ℚ) a) (LinearEquiv.refl ℚ _)).trans
    (TensorProduct.lid ℚ _)).toModuleIso

private theorem component_pure (N : ModuleCat ℚ) (a q : ℕ)
    (v : Fin a → ℚ) (w : Fin q → N) :
    (component N a q).hom (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w) =
      (∏ i, v i) • exteriorPower.ιMulti ℚ q w := by
  change (TensorProduct.lid ℚ _) ((TensorProduct.congr (symmetricEquiv (R := ℚ) a)
    (LinearEquiv.refl ℚ _)) (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w)) = _
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, symmetricEquiv_pure, LinearEquiv.refl_apply]

set_option maxHeartbeats 700000 in
def presheafIso (Q : T.Presheaf (ModuleCat ℚ)) (a q : ℕ) :
    presheafTerm (basePresheaf T) Q a q ≅ Q ⋙ ExteriorPowerStalk.power q := by
  refine NatIso.ofComponents (fun U => component (Q.obj U) a q) ?_
  intro U V j
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro v w
  change Fin a → ℚ at v
  let z : Term ℚ (Q.obj U) a q := SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w
  let e := exteriorPower.map q (Q.map j).hom
  have hr : ((presheafTerm (basePresheaf T) Q a q).map j).hom z =
      SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q (fun i => Q.map j (w i)) := by
    rw [presheafTerm_map]
    change TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) e z = _
    rw [SymmetricPowerMap.map_id]
    change TensorProduct.map LinearMap.id e (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact congrArg (fun z => SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] z)
      (exteriorPower.map_apply_ιMulti (Q.map j).hom w)
  change (component (Q.obj V) a q).hom (((presheafTerm (basePresheaf T) Q a q).map j).hom z) =
    e ((component (Q.obj U) a q).hom z)
  rw [hr]
  calc
    _ = (∏ i, v i) • exteriorPower.ιMulti ℚ q (fun i => Q.map j (w i)) :=
      component_pure (Q.obj V) a q v (fun i => Q.map j (w i))
    _ = e ((∏ i, v i) • exteriorPower.ιMulti ℚ q w) := by
      rw [map_smul e]
      exact congrArg (fun z => (∏ i, v i) • z) (exteriorPower.map_apply_ιMulti (Q.map j).hom w).symm
    _ = e ((component (Q.obj U) a q).hom z) :=
      congrArg e (component_pure (Q.obj U) a q v w).symm

private def tensorIsoOf {P Q P' Q' : T.Presheaf (ModuleCat ℚ)} (e : P ≅ P') (f : Q ≅ Q') (a q : ℕ) :
    presheafTerm P Q a q ≅ presheafTerm P' Q' a q := by
  refine NatIso.ofComponents (fun U => tensorIso
    ((SymmetricPowerStalk.power a).mapIso (e.app U))
    ((ExteriorPowerStalk.power q).mapIso (f.app U))) ?_
  intro U V j
  exact (presheafTermMap e.hom f.hom a q).naturality j

set_option maxHeartbeats 700000 in
/-- Under the constant rank-one coefficient, the chapter's symmetric-exterior
tensor sheaf reduces to the sheafified exterior power of the second input. -/
def sheafIso (B : ModuleSheaf ℚ T) (a q : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj
      (presheafTerm (constantSheaf ℚ T).obj B.obj a q) ≅
    (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj
      (B.obj ⋙ ExteriorPowerStalk.power q) := by
  let J := Opens.grothendieckTopology T
  let F := presheafToSheaf J (ModuleCat ℚ)
  let H := sheafToPresheaf J (ModuleCat ℚ)
  let e := H.mapIso (asIso ((sheafificationAdjunction J (ModuleCat ℚ)).counit.app B))
  exact F.mapIso (tensorIsoOf (Iso.refl _) e.symm a q) ≪≫
    (presheafTermUnitIso (basePresheaf T) B.obj a q).symm ≪≫
    F.mapIso (presheafIso B.obj a q)

#print axioms presheafIso
#print axioms sheafIso

end CodexAIGC.KoszulRankOne

