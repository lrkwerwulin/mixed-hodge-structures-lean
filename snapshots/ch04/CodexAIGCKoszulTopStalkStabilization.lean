import CodexAIGCKoszulInteriorStalkStabilization
import CodexAIGCKoszulTopStabilization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped ZeroObject

namespace CodexAIGC.KoszulTopStalkStabilization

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

private theorem aboveTerm (q : ℕ) (x : X.space) :
    IsZero ((complex D (q+1) x).X (q+2)) :=
  (point (X := X) x).map_isZero ((koszulModel D (q+1)).above (q+2) (by omega))

/-- The actual finite top stalk complex has the same incoming map as
the linear top complex and a genuinely zero outgoing term. -/
def linearIso (q : ℕ) (x : X.space) :
    (complex D (q+1) x).sc' q (q+1) (q+2) ≅
      KoszulTopStabilization.shortComplex (KoszulRationalExponential.stalk D x).hom q := by
  let S := (complex D (q+1) x).sc' q (q+1) (q+2)
  let e₀ := KoszulStalkDifferential.termStalk D (q+1) q 1 (by omega) (by omega) x
  let e₁ := KoszulStalkDifferential.termStalk D (q+1) (q+1) 0 (by omega) (by omega) x
  let e₂ : S.X₃ ≅ 0 := (aboveTerm D q x).isoZero
  have hg : S.g = 0 := (aboveTerm D q x).eq_of_tgt _ _
  refine ShortComplex.isoMk e₀ e₁ e₂
    (KoszulStalkDifferential.differential D (q+1) q 0 (by omega) x).symm ?_
  change e₁.hom ≫ 0 = S.g ≫ e₂.hom
  rw [hg]
  simp

/-- The chosen finite-stage transition in its highest cohomological
degree is the normalized exponent-zero-to-one map, including its zero
third source term. -/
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

theorem transition_comm (q : ℕ) (x : X.space) :
    KoszulInteriorStalkStabilization.transition D (q+1) q x ≫
        (KoszulInteriorStalkStabilization.linearIso D (q+1+1) 0 q (by omega) x).hom =
      (linearIso D q x).hom ≫
        KoszulTopStabilization.transition (KoszulRationalExponential.stalk D x).hom
          (KoszulKernelOneStalk.one D x) q := by
  apply ShortComplex.hom_ext
  · change (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D (q+1))).f q).hom ≫
          (KoszulStalkDifferential.termStalk D (q+1+1) q 2 (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D (q+1) q 1 (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) 1 (KoszulKernelOneStalk.one D x).val) LinearMap.id)
    exact component D (q+1) q 1 (by omega) (by omega) x
  · change (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D (q+1))).f (q+1)).hom ≫
          (KoszulStalkDifferential.termStalk D (q+1+1) (q+1) 1 (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D (q+1) (q+1) 0 (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) 0 (KoszulKernelOneStalk.one D x).val) LinearMap.id)
    exact component D (q+1) (q+1) 0 (by omega) (by omega) x
  · exact (aboveTerm D q x).eq_of_src _ _

/-- The actual transition induces an invertible map in the positive
highest degree of each finite stage. -/
theorem homology_isIso (q : ℕ) (x : X.space) :
    IsIso (ShortComplex.homologyMap
      (KoszulInteriorStalkStabilization.transition D (q+1) q x)) := by
  let e := linearIso D q x
  let e' := KoszulInteriorStalkStabilization.linearIso D (q+1+1) 0 q (by omega) x
  let t := KoszulTopStabilization.transition (KoszulRationalExponential.stalk D x).hom
    (KoszulKernelOneStalk.one D x) q
  obtain ⟨basis, hb⟩ := KoszulKernelOneStalk.exists_normalized_basis D x
  letI : IsIso (ShortComplex.homologyMap t) :=
    KoszulTopStabilization.homology_isIso _ _ basis hb q
  have h : KoszulInteriorStalkStabilization.transition D (q+1) q x =
      e.hom ≫ t ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact transition_comm D q x
  rw [h, ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp]
  infer_instance

end CodexAIGC.KoszulTopStalkStabilization

#print axioms CodexAIGC.KoszulTopStalkStabilization.linearIso
#print axioms CodexAIGC.KoszulTopStalkStabilization.transition_comm
#print axioms CodexAIGC.KoszulTopStalkStabilization.homology_isIso
