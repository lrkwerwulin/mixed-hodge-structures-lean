import CodexAIGCKoszulKernelOneStalk
import CodexAIGCKoszulStalkDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulStalkTransition

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem prepend_eq {A : Type} {a : ℕ} (x : A) (v : Fin a → A) :
    prependFunction x v = Fin.cons x v := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [prependFunction]

private theorem one_germ (x : X.space) (U : Opens X.space) (hx : x ∈ U) :
    (koszulHolomorphicRational X).germ U x hx (1 : HolomorphicFunction X U) =
      (KoszulKernelOneStalk.one D x).val :=
  (koszulHolomorphicRational X).germ_res_apply (homOfLE le_top) x hx
    (1 : HolomorphicFunction X ⊤)

private def sectionMap (p q : ℕ) (hq : q ≤ p) :
    koszulTermPresheaf D (p-q) q ⟶ ((koszulModel D p).complex.X q).obj :=
  koszulTermUnit D (p-q) q ≫
    (KoszulStalkDifferential.term D p q (p-q) hq rfl).inv.hom

private theorem sectionMap_pure (p q : ℕ) (hq : q ≤ p) (U : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (sectionMap D p q hq).app (op U) (koszulPureTensor D (p-q) q U f y) =
      (koszulModel D p).toKoszulTerms.pure q hq U f y := by
  simp only [sectionMap, KoszulStalkDifferential.term, eqToIso_refl, Iso.trans_refl]
  rfl

private theorem transition_pure (p q : ℕ) (hq : q ≤ p) (x : X.space)
    (U : Opens X.space) (hx : x ∈ U)
    (f : Fin (p-q) → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (KoszulStalkDifferential.termStalk D (p+1) q ((p-q)+1) (by omega) (by omega) x).hom
        (TopCat.Presheaf.germ ((koszulModel D (p+1)).complex.X q).obj U x hx
          (((Classical.choose (exists_koszulTransitionNat D p)).f q).hom.app (op U)
            ((koszulModel D p).toKoszulTerms.pure q hq U f y))) =
      TensorProduct.map (SymmetricPowerPrepend.map (R := ℚ) (p-q) (KoszulKernelOneStalk.one D x).val)
        LinearMap.id
        ((KoszulStalkDifferential.termStalk D p q (p-q) hq rfl x).hom
          (TopCat.Presheaf.germ ((koszulModel D p).complex.X q).obj U x hx
            ((koszulModel D p).toKoszulTerms.pure q hq U f y))) := by
  rw [(Classical.choose_spec (exists_koszulTransitionNat D p)).1 q hq U f y]
  rw [KoszulStalkDifferential.termStalk_pure, KoszulStalkDifferential.termStalk_pure]
  simp only [Fin.cast_cast, Fin.cast_eq_self, TensorProduct.map_tmul,
    SymmetricPowerPrepend.map_tprod, LinearMap.id_apply, prepend_eq]
  have hv : (fun i : Fin ((p-q)+1) => (koszulHolomorphicRational X).germ U x hx
      ((Fin.cons (1 : HolomorphicFunction X U) f :
        Fin ((p-q)+1) → HolomorphicFunction X U) i)) =
      (Fin.cons (KoszulKernelOneStalk.one D x).val
        (fun i => (koszulHolomorphicRational X).germ U x hx (f i)) :
          Fin ((p-q)+1) → ↑((koszulHolomorphicRational X).stalk x)) := by
    funext i
    exact Fin.cases (one_germ D x U hx) (fun _ => rfl) i
  exact congrArg (fun v => SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
    exteriorPower.ιMulti ℚ q (fun i => (koszulDivisorialRational D).germ U x hx (y i))) hv

set_option maxHeartbeats 600000 in
/-- The chosen transition of the actual finite Koszul complexes becomes
the same unit-prepending tensor map under the canonical stalk term maps. -/
theorem transition (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
        ((Classical.choose (exists_koszulTransitionNat D p)).f q).hom ≫
          (KoszulStalkDifferential.termStalk D (p+1) q ((p-q)+1)
            (by omega) (by omega) x).hom =
      (KoszulStalkDifferential.termStalk D p q (p-q) hq rfl x).hom ≫
        ModuleCat.ofHom (TensorProduct.map
          (SymmetricPowerPrepend.map (R := ℚ) (p-q) (KoszulKernelOneStalk.one D x).val)
            LinearMap.id) := by
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let P := koszulTermPresheaf D (p-q) q
  let s := sectionMap D p q hq
  let u := koszulTermUnit D (p-q) q
  let e := KoszulStalkDifferential.term D p q (p-q) hq rfl
  haveI : IsIso (F.map u) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) P
  haveI : IsIso (F.map s) := by
    change IsIso (F.map (u ≫ e.inv.hom))
    rw [F.map_comp]
    change IsIso (F.map u ≫ F.map
      ((sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).map e.inv))
    infer_instance
  apply (cancel_epi (F.map s)).1
  apply P.stalk_hom_ext
  intro U hx
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro f y
  let z := koszulPureTensor D (p-q) q U f y
  let t := Classical.choose (exists_koszulTransitionNat D p)
  let target := KoszulStalkDifferential.termStalk D (p+1) q ((p-q)+1)
    (by omega) (by omega) x
  let source := KoszulStalkDifferential.termStalk D p q (p-q) hq rfl x
  let T := TensorProduct.map
    (SymmetricPowerPrepend.map (R := ℚ) (p-q) (KoszulKernelOneStalk.one D x).val)
      (LinearMap.id : (⋀[ℚ]^q ((koszulDivisorialRational D).stalk x)) →ₗ[ℚ] _)
  change target.hom (F.map (t.f q).hom (F.map s (P.germ U x hx z))) =
    T (source.hom (F.map s (P.germ U x hx z)))
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rw [show s.app (op U) z = (koszulModel D p).toKoszulTerms.pure q hq U f y from
    sectionMap_pure D p q hq U f y]
  exact transition_pure D p q hq x U hx f y

end CodexAIGC.KoszulStalkTransition

#print axioms CodexAIGC.KoszulStalkTransition.transition
