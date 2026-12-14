import CodexAIGCAdjacentHomologyMap
import CodexAIGCKoszulBottomStabilization
import CodexAIGCKoszulInteriorStalkStabilization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ZeroObject

namespace CodexAIGC.KoszulBottomStalkStabilization

open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev point (x : X.space) :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℚ) X.space ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x

private theorem point_additive (x : X.space) : (point (X := X) x).Additive := by
  dsimp only [point]
  infer_instance

attribute [local instance] point_additive

private abbrev complex (p : ℕ) (x : X.space) :=
  ((point (X := X) x).mapHomologicalComplex (.up ℕ)).obj (koszulModel D p).complex

private abbrev actual (p : ℕ) (x : X.space) :=
  (complex D p x).sc' 0 0 1

/-- At the first natural degree the incoming arrow is zero, although its
source is a repeated term. The comparison uses that arrow, rather than
identifying its source object with zero. -/
def linearMap (a : ℕ) (x : X.space) :
    actual D (a+1) x ⟶
      KoszulBottomStabilization.shortComplex (KoszulRationalExponential.stalk D x).hom a where
  τ₁ := 0
  τ₂ := (KoszulStalkDifferential.termStalk D (a+1) 0 (a+1) (by omega) (by omega) x).hom
  τ₃ := (KoszulStalkDifferential.termStalk D (a+1) 1 a (by omega) (by omega) x).hom
  comm₁₂ := by
    change 0 ≫ _ = (complex D (a+1) x).d 0 0 ≫ _
    simp
  comm₂₃ := (KoszulStalkDifferential.differential D (a+1) 0 a (by omega) x).symm

theorem linearMap_homology_isIso (a : ℕ) (x : X.space) :
    IsIso (ShortComplex.homologyMap (linearMap D a x)) := by
  let α := linearMap D a x
  letI : IsIso α.τ₂ := by dsimp [α, linearMap]; infer_instance
  letI : IsIso α.τ₃ := by dsimp [α, linearMap]; infer_instance
  letI : Epi α.τ₁ := epi_of_target_iso_zero _ (Iso.refl _)
  exact ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi
    (inferInstance : IsIso (ShortComplex.cyclesMap α)) inferInstance

def transition (p : ℕ) (x : X.space) : actual D p x ⟶ actual D (p+1) x :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat ℚ) (.up ℕ) 0 0 1).map
    (((point (X := X) x).mapHomologicalComplex (.up ℕ)).map
      (Classical.choose (exists_koszulTransitionNat D p)))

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

theorem transition_comm (a : ℕ) (x : X.space) :
    transition D (a+1) x ≫ linearMap D (a+1) x =
      linearMap D a x ≫
        KoszulBottomStabilization.transition (KoszulRationalExponential.stalk D x).hom
          (KoszulKernelOneStalk.one D x) a := by
  apply ShortComplex.hom_ext
  · exact (isZero_zero (ModuleCat ℚ)).eq_of_tgt _ _
  · change (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D (a+1))).f 0).hom ≫
          (KoszulStalkDifferential.termStalk D (a+1+1) 0 (a+1+1) (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D (a+1) 0 (a+1) (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) (a+1) (KoszulKernelOneStalk.one D x).val)
            LinearMap.id)
    exact component D (a+1) 0 (a+1) (by omega) (by omega) x
  · change (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D (a+1))).f 1).hom ≫
          (KoszulStalkDifferential.termStalk D (a+1+1) 1 (a+1) (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D (a+1) 1 a (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) a (KoszulKernelOneStalk.one D x).val)
            LinearMap.id)
    exact component D (a+1) 1 a (by omega) (by omega) x

/-- Degree zero of every positive finite stage stabilizes under the
chosen transition, after applying the actual stalk functor. -/
theorem homology_isIso (a : ℕ) (x : X.space) :
    IsIso (ShortComplex.homologyMap (transition D (a+1) x)) := by
  let α := linearMap D a x
  let β := linearMap D (a+1) x
  let t := KoszulBottomStabilization.transition (KoszulRationalExponential.stalk D x).hom
    (KoszulKernelOneStalk.one D x) a
  letI : IsIso (ShortComplex.homologyMap α) := linearMap_homology_isIso D a x
  letI : IsIso (ShortComplex.homologyMap β) := linearMap_homology_isIso D (a+1) x
  obtain ⟨basis, hb⟩ := KoszulKernelOneStalk.exists_normalized_basis D x
  letI : IsIso (ShortComplex.homologyMap t) :=
    KoszulBottomStabilization.homology_isIso _ _ basis hb a
  have h : ShortComplex.homologyMap (transition D (a+1) x) =
      ShortComplex.homologyMap α ≫ ShortComplex.homologyMap t ≫
        inv (ShortComplex.homologyMap β) := by
    apply (cancel_mono (ShortComplex.homologyMap β)).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    simpa only [ShortComplex.homologyMap_comp] using
      congrArg (fun f => ShortComplex.homologyMap f) (transition_comm D a x)
  rw [h]
  infer_instance

end CodexAIGC.KoszulBottomStalkStabilization

#print axioms CodexAIGC.KoszulBottomStalkStabilization.linearMap_homology_isIso
#print axioms CodexAIGC.KoszulBottomStalkStabilization.transition_comm
#print axioms CodexAIGC.KoszulBottomStalkStabilization.homology_isIso
