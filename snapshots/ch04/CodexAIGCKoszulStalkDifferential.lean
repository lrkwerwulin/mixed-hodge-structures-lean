import CodexAIGCKoszulExponentialRaw

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulStalkDifferential

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold}

def term (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) :
    (koszulModel D p).complex.X q ≅ koszulTermSheaf D a q :=
  (koszulModel D p).termIso q hq ≪≫ eqToIso (congrArg (fun k => koszulTermSheaf D k q) ha)

def termStalk (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) (x : X.space) :
    TopCat.Presheaf.stalk ((koszulModel D p).complex.X q).obj x ≅
      tensorObj ((SymmetricPowerStalk.power a).obj ((koszulHolomorphicRational X).stalk x))
        ((ExteriorPowerStalk.power q).obj ((koszulDivisorialRational D).stalk x)) :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).mapIso
      ((sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).mapIso
        (term D p q a hq ha)) ≪≫
    koszulTermStalkIso D a q x

private def sectionMap (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) :
    koszulTermPresheaf D a q ⟶ ((koszulModel D p).complex.X q).obj :=
  koszulTermUnit D a q ≫ (term D p q a hq ha).inv.hom

private theorem sectionMap_pure (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) (U : Opens X.space)
    (f : Fin a → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (sectionMap D p q a hq ha).app (op U) (koszulPureTensor D a q U f y) =
      (koszulModel D p).toKoszulTerms.pure q hq U (fun i => f (Fin.cast ha i)) y := by
  subst a
  simp only [sectionMap, term, eqToIso_refl, Iso.trans_refl, Fin.cast_eq_self]
  rfl

private theorem term_section (D : SimpleNormalCrossingDivisor X) (p q : ℕ)
    (hq : q ≤ p) (U : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    ((koszulModel D p).termIso q hq).hom.hom.app (op U)
      ((koszulModel D p).toKoszulTerms.pure q hq U f y) =
      (koszulTermUnit D (p-q) q).app (op U) (koszulPureTensor D (p-q) q U f y) := by
  let e := (koszulModel D p).termIso q hq
  let z := (koszulTermUnit D (p-q) q).app (op U) (koszulPureTensor D (p-q) q U f y)
  have h := congrArg (fun t => t.hom.app (op U)) e.inv_hom_id
  exact ConcreteCategory.congr_hom h z

theorem termStalk_pure (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) (x : X.space) (U : Opens X.space) (hx : x ∈ U)
    (f : Fin (p-q) → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (termStalk D p q a hq ha x).hom
      (TopCat.Presheaf.germ ((koszulModel D p).complex.X q).obj U x hx
        ((koszulModel D p).toKoszulTerms.pure q hq U f y)) =
      SymmetricPower.tprod ℚ (fun i => (koszulHolomorphicRational X).germ U x hx
        (f (Fin.cast ha.symm i))) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ q (fun i => (koszulDivisorialRational D).germ U x hx (y i)) := by
  subst a
  change (koszulTermStalkIso D (p-q) q x).hom
    ((TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
      (term D p q (p-q) hq rfl).hom.hom
        (TopCat.Presheaf.germ ((koszulModel D p).complex.X q).obj U x hx
          ((koszulModel D p).toKoszulTerms.pure q hq U f y))) = _
  simp only [term, eqToIso_refl, Iso.trans_refl, Fin.cast_eq_self]
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, term_section]
  exact koszulTermStalkIso_hom_germ D (p-q) q x U hx f y

private theorem prepend_eq {A : Type} {q : ℕ} (x : A) (y : Fin q → A) :
    prependFunction x y = Fin.cons x y := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [prependFunction]

private theorem omit_cast {A : Type} {n m a : ℕ}
    (h : n = a+1) (k : m = a) (f : Fin (a+1) → A) (i : Fin n) (j : Fin a) :
    omitFactor (n := n) (by omega) (fun l => f (Fin.cast h l)) i
      (Fin.cast (by omega : m = n-1) (Fin.cast k.symm j)) =
      f ((Fin.cast h i).succAbove j) := by
  subst n
  subst m
  simp [omitFactor]

set_option maxHeartbeats 450000 in
private theorem differential_pure (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hp : p = q+a+1) (x : X.space) (U : Opens X.space) (hx : x ∈ U)
    (f : Fin (a+1) → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (termStalk D p (q+1) a (by omega) (by omega) x).hom
      (TopCat.Presheaf.germ ((koszulModel D p).complex.X (q+1)).obj U x hx
        (((koszulModel D p).complex.d q (q+1)).hom.app (op U)
          ((sectionMap D p q (a+1) (by omega) (by omega)).app (op U)
            (koszulPureTensor D (a+1) q U f y)))) =
      SymmetricExteriorDifferential.d (KoszulRationalExponential.stalk D x).hom a q
        (SymmetricPower.tprod ℚ (fun i => (koszulHolomorphicRational X).germ U x hx (f i)) ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ q (fun i => (koszulDivisorialRational D).germ U x hx (y i))) := by
  let K := koszulModel D p
  let h : p-q = a+1 := by omega
  let k : p-(q+1) = a := by omega
  let v : Fin (p-q) → HolomorphicFunction X U := fun i => f (Fin.cast h i)
  rw [sectionMap_pure]
  change (termStalk D p (q+1) a (by omega) k x).hom
      (TopCat.Presheaf.germ (K.complex.X (q+1)).obj U x hx
        ((K.complex.d q (q+1)).hom.app (op U) (K.toKoszulTerms.pure q (by omega) U v y))) = _
  rw [K.differential_formula q (by omega)]
  simp only [map_sum, SymmetricExteriorDifferential.d_pure]
  let F := fun i => (koszulHolomorphicRational X).germ U x hx (f i)
  let Y := fun i => (koszulDivisorialRational D).germ U x hx (y i)
  let L (i : Fin (a+1)) :=
    SymmetricPower.tprod ℚ (fun j => F (i.succAbove j)) ⊗ₜ[ℚ]
      exteriorPower.ιMulti ℚ (q+1) (Fin.cons ((KoszulRationalExponential.stalk D x) (F i)) Y)
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans ((finCongr h).sum_comp L)
  let v' (j : Fin (p-(q+1))) := omitFactor (n := p-q) (by omega) v i
    (Fin.cast (by omega : p-(q+1) = (p-q)-1) j)
  let y' := prependFunction (exponentialRationalRaw D U (v i)) y
  refine (termStalk_pure D p (q+1) a (by omega) k x U hx v' y').trans ?_
  have hv : (fun j : Fin a => (koszulHolomorphicRational X).germ U x hx (v' (Fin.cast k.symm j))) =
      (fun j : Fin a => F ((Fin.cast h i).succAbove j)) := by
    funext j
    change (koszulHolomorphicRational X).germ U x hx
      (omitFactor (n := p-q) (by omega) v i
        (Fin.cast (by omega : p-(q+1) = (p-q)-1) (Fin.cast k.symm j))) =
      (koszulHolomorphicRational X).germ U x hx (f ((Fin.cast h i).succAbove j))
    rw [show v = (fun t => f (Fin.cast h t)) from rfl, omit_cast h k]
  have hy : (fun j : Fin (q+1) => (koszulDivisorialRational D).germ U x hx (y' j)) =
      Fin.cons ((KoszulRationalExponential.stalk D x) (F (Fin.cast h i))) Y := by
    funext j
    dsimp only [y']
    rw [prepend_eq]
    refine Fin.cases ?_ (fun _ => rfl) j
    exact (KoszulRationalExponential.stalk_germ D x U hx (f (Fin.cast h i))).symm
  rw [hv, hy]
  rfl

set_option maxHeartbeats 500000 in
/-- The original Koszul differential on stalks is the symmetric/exterior differential
of the actual rational exponential. -/
theorem differential (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hp : p = q+a+1) (x : X.space) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x).map
      ((koszulModel D p).complex.d q (q+1)).hom ≫
        (termStalk D p (q+1) a (by omega) (by omega) x).hom =
      (termStalk D p q (a+1) (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (SymmetricExteriorDifferential.d
          (KoszulRationalExponential.stalk D x).hom a q) := by
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let P := koszulTermPresheaf D (a+1) q
  let s := sectionMap D p q (a+1) (by omega) (by omega)
  let u := koszulTermUnit D (a+1) q
  let e := term D p q (a+1) (by omega) (by omega)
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
  intro v y
  let z := koszulPureTensor D (a+1) q U v y
  let K := koszulModel D p
  let d := K.complex.d q (q+1)
  let target := termStalk D p (q+1) a (by omega) (by omega) x
  let source := termStalk D p q (a+1) (by omega) (by omega) x
  let d' := SymmetricExteriorDifferential.d (KoszulRationalExponential.stalk D x).hom a q
  change target.hom (F.map d.hom (F.map s (P.germ U x hx z))) =
    d' (source.hom (F.map s (P.germ U x hx z)))
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply]
  refine (differential_pure D p q a hp x U hx v y).trans ?_
  rw [show s.app (op U) z = K.toKoszulTerms.pure q (by omega) U
      (fun i => v (Fin.cast (by omega : p-q = a+1) i)) y from
    sectionMap_pure D p q (a+1) (by omega) (by omega) U v y]
  rw [termStalk_pure]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  rfl

end CodexAIGC.KoszulStalkDifferential

#print axioms CodexAIGC.KoszulStalkDifferential.differential
