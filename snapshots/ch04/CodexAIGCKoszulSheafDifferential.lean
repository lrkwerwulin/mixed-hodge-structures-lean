import CodexAIGCKoszulIntegerStalk
import CodexAIGCKoszulPresheafTermIso
import CodexAIGCKoszulSheafHomologyIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.KoszulSheafDifferential

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open KoszulCohomologyNaturality

variable {X : AnalyticManifold}

abbrev sheafify (X : AnalyticManifold) := SheafifiedLocalExactness.sheafify ℚ X.space

abbrev adj (X : AnalyticManifold) :=
  sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℚ)

def term (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) :
    (koszulModel D p).complex.X q ≅
      (sheafify X).obj (presheafTerm (koszulHolomorphicRational X) (koszulDivisorialRational D) a q) :=
  KoszulStalkDifferential.term D p q a hq ha ≪≫ sheafTermIso D a q

def integerTerm (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) :
    (koszulComplex D p).X (q : ℤ) ≅
      (sheafify X).obj (presheafTerm (koszulHolomorphicRational X) (koszulDivisorialRational D) a q) :=
  (koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl ≪≫ term D p q a hq ha

private theorem section_pure (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) (U : Opens X.space)
    (f : Fin a → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (koszulTermUnit D a q ≫ (KoszulStalkDifferential.term D p q a hq ha).inv.hom).app (op U)
        (koszulPureTensor D a q U f y) =
      (koszulModel D p).toKoszulTerms.pure q hq U (fun i => f (Fin.cast ha i)) y := by
  subst a
  simp only [KoszulStalkDifferential.term, eqToIso_refl, Iso.trans_refl, Fin.cast_eq_self]
  rfl

private theorem term_pure (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) (U : Opens X.space)
    (f : Fin (p-q) → HolomorphicFunction X U) (y : Fin q → DivisorialGroupRationalRaw D U) :
    (term D p q a hq ha).hom.hom.app (op U) ((koszulModel D p).toKoszulTerms.pure q hq U f y) =
      ((adj X).unit.app (presheafTerm (koszulHolomorphicRational X) (koszulDivisorialRational D) a q)).app
        (op U) (SymmetricPower.tprod ℚ (fun i => f (Fin.cast ha.symm i)) ⊗ₜ[ℚ]
          exteriorPower.ιMulti ℚ q y) := by
  subst a
  let e := (koszulModel D p).termIso q hq
  let P := koszulTermPresheaf D (p-q) q
  let t := rawTermIso D (p-q) q
  let z := koszulPureTensor D (p-q) q U f y
  have h := congrArg (fun k => k.hom.app (op U)) e.inv_hom_id
  have h₁ : e.hom.hom.app (op U) ((koszulModel D p).toKoszulTerms.pure q hq U f y) =
      (koszulTermUnit D (p-q) q).app (op U) z :=
    ConcreteCategory.congr_hom h _
  simp only [Fin.cast_eq_self]
  change ((sheafify X).map t.hom).hom.app (op U)
    (e.hom.hom.app (op U) ((koszulModel D p).toKoszulTerms.pure q hq U f y)) = _
  rw [h₁]
  let Q := presheafTerm (koszulHolomorphicRational X) (koszulDivisorialRational D) (p-q) q
  have h₂ : t.hom ≫ (adj X).unit.app Q = (adj X).unit.app P ≫
      ((sheafify X).map t.hom).hom := (adj X).unit.naturality t.hom
  exact (ConcreteCategory.congr_hom
    (congrArg (fun k : P ⟶ ((sheafify X).obj Q).obj => k.app (op U)) h₂) z).symm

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

set_option maxHeartbeats 950000 in
theorem differential (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hp : p = q+a+1) :
    (koszulModel D p).complex.d q (q+1) ≫ (term D p (q+1) a (by omega) (by omega)).hom =
      (term D p q (a+1) (by omega) (by omega)).hom ≫
        (sheafify X).map (presheafDifferential (KoszulRationalExponential.raw D) a q) := by
  let K := koszulModel D p
  let h : p-q = a+1 := by omega
  let k : p-(q+1) = a := by omega
  let e := KoszulStalkDifferential.term D p q (a+1) (by omega) h
  let e' := term D p (q+1) a (by omega) k
  let P := koszulTermPresheaf D (a+1) q
  let R := rawTermIso D (a+1) q
  let Q := presheafTerm (koszulHolomorphicRational X) (koszulDivisorialRational D) a (q+1)
  let δ := presheafDifferential (KoszulRationalExponential.raw D) a q
  let u := koszulTermUnit D (a+1) q
  apply (cancel_epi e.inv).mp
  change e.inv ≫ (K.complex.d q (q+1) ≫ e'.hom) =
    e.inv ≫ (e.hom ≫ (sheafify X).map R.hom) ≫ (sheafify X).map δ
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  apply ((adj X).homEquiv P _).injective
  change (u ≫ e.inv.hom ≫ (K.complex.d q (q+1)).hom ≫ e'.hom.hom) =
    u ≫ ((sheafify X).map (R.hom ≫ δ)).hom
  rw [show u ≫ ((sheafify X).map (R.hom ≫ δ)).hom =
      (R.hom ≫ δ) ≫ (adj X).unit.app _ from ((adj X).unit.naturality (R.hom ≫ δ)).symm]
  apply NatTrans.ext
  funext V
  let U := V.unop
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro f y
  change e'.hom.hom.app (op U) ((K.complex.d q (q+1)).hom.app (op U)
    ((u ≫ e.inv.hom).app (op U) (koszulPureTensor D (a+1) q U f y))) =
    ((adj X).unit.app Q).app (op U)
      (SymmetricExteriorDifferential.d (exponentialRationalRaw D U) a q
        (SymmetricPower.tprod ℚ f ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q y))
  rw [section_pure D p q (a+1) (by omega) h U f y,
    K.differential_formula q (by omega)]
  simp only [map_sum, SymmetricExteriorDifferential.d_pure]
  let L (i : Fin (a+1)) := ((adj X).unit.app Q).app (op U)
    (SymmetricPower.tprod ℚ (fun j => f (i.succAbove j)) ⊗ₜ[ℚ]
      exteriorPower.ιMulti ℚ (q+1) (Fin.cons (exponentialRationalRaw D U (f i)) y))
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans ((finCongr h).sum_comp L)
  rw [term_pure]
  simp only [prepend_eq]
  congr 3
  funext j
  exact omit_cast h k f i j

set_option maxHeartbeats 500000 in
theorem integerDifferential (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hp : p = q+a+1) :
    (koszulComplex D p).d (q : ℤ) ((q+1 : ℕ) : ℤ) ≫
      (integerTerm D p (q+1) a (by omega) (by omega)).hom =
    (integerTerm D p q (a+1) (by omega) (by omega)).hom ≫
      (sheafify X).map (presheafDifferential (KoszulRationalExponential.raw D) a q) := by
  let K := (koszulModel D p).complex
  let E := ComplexShape.embeddingUpNat
  let e₀ := K.extendXIso E (show E.f q = (q : ℤ) from rfl)
  let e₁ := K.extendXIso E (show E.f (q+1) = ((q+1 : ℕ) : ℤ) from rfl)
  have hd : (koszulComplex D p).d (q : ℤ) ((q+1 : ℕ) : ℤ) =
      e₀.hom ≫ K.d q (q+1) ≫ e₁.inv := K.extend_d_eq E rfl rfl
  rw [hd]
  change (e₀.hom ≫ K.d q (q+1) ≫ e₁.inv) ≫ e₁.hom ≫
      (term D p (q+1) a (by omega) (by omega)).hom =
    (e₀.hom ≫ (term D p q (a+1) (by omega) (by omega)).hom) ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun t => e₀.hom ≫ t) (differential D p q a hp)

#print axioms integerDifferential

end CodexAIGC.KoszulSheafDifferential

