import CodexAIGCKoszulStalkDifferential
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulIntegerStalk
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves KoszulStalkDifferential
variable {X : AnalyticManifold}

abbrev stalk (x : X.space) :=
  TopCat.Sheaf.forget (ModuleCat ℚ) X.space ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x

def integerTermStalk (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hq : q ≤ p) (ha : p-q = a) (x : X.space) :
    (stalk (X := X) x).obj ((koszulComplex D p).X (q : ℤ)) ≅
      tensorObj ((SymmetricPowerStalk.power a).obj ((koszulHolomorphicRational X).stalk x))
        ((ExteriorPowerStalk.power q).obj ((koszulDivisorialRational D).stalk x)) :=
  (stalk (X := X) x).mapIso
    ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl) ≪≫
      termStalk D p q a hq ha x

set_option maxHeartbeats 350000 in
theorem integerDifferential (D : SimpleNormalCrossingDivisor X) (p q a : ℕ)
    (hp : p = q+a+1) (x : X.space) :
    (stalk (X := X) x).map ((koszulComplex D p).d (q : ℤ) ((q+1 : ℕ) : ℤ)) ≫
        (integerTermStalk D p (q+1) a (by omega) (by omega) x).hom =
      (integerTermStalk D p q (a+1) (by omega) (by omega) x).hom ≫
        ModuleCat.ofHom (SymmetricExteriorDifferential.d
          (KoszulRationalExponential.stalk D x).hom a q) := by
  let G := stalk (X := X) x
  let K := (koszulModel D p).complex
  let E := ComplexShape.embeddingUpNat
  let e₀ := G.mapIso (K.extendXIso E (show E.f q = (q : ℤ) from rfl))
  let e₁ := G.mapIso (K.extendXIso E (show E.f (q+1) = ((q+1 : ℕ) : ℤ) from rfl))
  have hd : (koszulComplex D p).d (q : ℤ) ((q+1 : ℕ) : ℤ) =
      (K.extendXIso E (show E.f q = (q : ℤ) from rfl)).hom ≫ K.d q (q+1) ≫
        (K.extendXIso E (show E.f (q+1) = ((q+1 : ℕ) : ℤ) from rfl)).inv :=
    K.extend_d_eq E rfl rfl
  rw [hd, G.map_comp, G.map_comp]
  change (e₀.hom ≫ G.map (K.d q (q+1)) ≫ e₁.inv) ≫
      e₁.hom ≫ (termStalk D p (q+1) a (by omega) (by omega) x).hom =
    (e₀.hom ≫ (termStalk D p q (a+1) (by omega) (by omega) x).hom) ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun t => e₀.hom ≫ t) (differential D p q a hp x)

end CodexAIGC.KoszulIntegerStalk

#print axioms CodexAIGC.KoszulIntegerStalk.integerDifferential
