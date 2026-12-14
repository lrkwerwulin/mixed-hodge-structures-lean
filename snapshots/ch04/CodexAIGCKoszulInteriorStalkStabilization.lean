import CodexAIGCKoszulInteriorStabilization
import CodexAIGCKoszulStalkTransition
import Mathlib.Topology.Sheaves.Abelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace CodexAIGC.KoszulInteriorStalkStabilization

open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev point (x : X.space) :=
  TopCat.Sheaf.forget (ModuleCat ℚ) X.space ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x

private theorem point_additive (x : X.space) : (point (X := X) x).Additive := by
  dsimp only [point]
  infer_instance

attribute [local instance] point_additive

private abbrev complex (p : ℕ) (x : X.space) :=
  ((point (X := X) x).mapHomologicalComplex (.up ℕ)).obj (koszulModel D p).complex

/-- The actual chosen finite-stage transition, on an adjacent stalk complex. -/
def transition (p q : ℕ) (x : X.space) :
    (complex D p x).sc' q (q+1) (q+2) ⟶
      (complex D (p+1) x).sc' q (q+1) (q+2) := by
  let t := ((point (X := X) x).mapHomologicalComplex (.up ℕ)).map
    (Classical.choose (exists_koszulTransitionNat D p))
  exact {
    τ₁ := t.f q
    τ₂ := t.f (q+1)
    τ₃ := t.f (q+2)
    comm₁₂ := t.comm q (q+1)
    comm₂₃ := t.comm (q+1) (q+2) }

/-- Canonical term identifications give an isomorphism of the actual
stalk short complex with the linear Koszul short complex. -/
def linearIso (p a q : ℕ) (hp : p = q+a+2) (x : X.space) :
    (complex D p x).sc' q (q+1) (q+2) ≅
      KoszulInteriorHomology.shortComplex (KoszulRationalExponential.stalk D x).hom a q := by
  let e₀ := KoszulStalkDifferential.termStalk D p q (a+2) (by omega) (by omega) x
  let e₁ := KoszulStalkDifferential.termStalk D p (q+1) (a+1) (by omega) (by omega) x
  let e₂ := KoszulStalkDifferential.termStalk D p (q+2) a (by omega) (by omega) x
  exact ShortComplex.isoMk e₀ e₁ e₂
    (KoszulStalkDifferential.differential D p q (a+1) (by omega) x).symm
    (KoszulStalkDifferential.differential D p (q+1) a (by omega) x).symm

/-- The actual chosen stalk transition is the specified kernel-one
prepend under the canonical short-complex identifications. -/
private theorem component (p r n : ℕ) (hr : r ≤ p) (hn : p-r = n) (x : X.space) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D p)).f r).hom ≫
          (KoszulStalkDifferential.termStalk D (p+1) r (n+1) (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D p r n hr hn x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) n (KoszulKernelOneStalk.one D x).val)
            LinearMap.id) := by
  subst n
  exact KoszulStalkTransition.transition D p r hr x

theorem transition_comm (p a q : ℕ) (hp : p = q+a+2) (x : X.space) :
    transition D p q x ≫ (linearIso D (p+1) (a+1) q (by omega) x).hom =
      (linearIso D p a q hp x).hom ≫
        KoszulInteriorStabilization.transition (KoszulRationalExponential.stalk D x).hom
          (KoszulKernelOneStalk.one D x) a q := by
  apply ShortComplex.hom_ext
  · change (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D p)).f q).hom ≫
          (KoszulStalkDifferential.termStalk D (p+1) q ((a+2)+1) (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D p q (a+2) (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) (a+2) (KoszulKernelOneStalk.one D x).val) LinearMap.id)
    exact component D p q (a+2) (by omega) (by omega) x
  · change (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D p)).f (q+1)).hom ≫
          (KoszulStalkDifferential.termStalk D (p+1) (q+1) ((a+1)+1) (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D p (q+1) (a+1) (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) (a+1) (KoszulKernelOneStalk.one D x).val) LinearMap.id)
    exact component D p (q+1) (a+1) (by omega) (by omega) x
  · change (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D p)).f (q+2)).hom ≫
          (KoszulStalkDifferential.termStalk D (p+1) (q+2) (a+1) (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D p (q+2) a (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) a (KoszulKernelOneStalk.one D x).val) LinearMap.id)
    exact component D p (q+2) a (by omega) (by omega) x

/-- In every positive interior degree, the actual finite-stage stalk
transition induces an invertible homology map. The exponent-zero top
case and degree-zero case are separate from this statement. -/
theorem homology_isIso (p a q : ℕ) (hp : p = q+a+2) (x : X.space) :
    IsIso (ShortComplex.homologyMap (transition D p q x)) := by
  let e := linearIso D p a q hp x
  let e' := linearIso D (p+1) (a+1) q (by omega) x
  let t := KoszulInteriorStabilization.transition (KoszulRationalExponential.stalk D x).hom
    (KoszulKernelOneStalk.one D x) a q
  obtain ⟨basis, hb⟩ := KoszulKernelOneStalk.exists_normalized_basis D x
  letI : IsIso (ShortComplex.homologyMap t) :=
    KoszulInteriorStabilization.homology_isIso _ _ basis hb a q
  have h : transition D p q x = e.hom ≫ t ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact transition_comm D p a q hp x
  rw [h, ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp]
  infer_instance

end CodexAIGC.KoszulInteriorStalkStabilization

#print axioms CodexAIGC.KoszulInteriorStalkStabilization.linearIso
#print axioms CodexAIGC.KoszulInteriorStalkStabilization.transition_comm
#print axioms CodexAIGC.KoszulInteriorStalkStabilization.homology_isIso
