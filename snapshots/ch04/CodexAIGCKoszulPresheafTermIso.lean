import CodexAIGCKoszulPresheafClass
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

/-- The original sectionwise Koszul term has the symmetric-exterior
presheaf restrictions associated with the original rational exponential. -/
def rawTermIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    koszulTermPresheaf D a q ≅
      presheafTerm (koszulHolomorphicRational X) (koszulDivisorialRational D) a q := by
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro U V j
  simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  apply ModuleCat.hom_ext
  apply SymmetricPowerMap.tensor_ext
  intro f y
  have h := (Classical.choose_spec (exists_koszulRawRestriction D a q (leOfHom j.unop))).1 f y
  change _ = (SymmetricPowerStalk.power a).map ((koszulHolomorphicRational X).map j)
    (SymmetricPower.tprod ℚ f) ⊗ₜ[ℚ]
      (ExteriorPowerStalk.power q).map ((koszulDivisorialRational D).map j)
        (exteriorPower.ιMulti ℚ q y)
  exact h.trans (congrArg₂ (fun v w => v ⊗ₜ[ℚ] w)
    (SymmetricPowerMap.map_tprod ((koszulHolomorphicRational X).map j).hom f).symm
    (exteriorPower.map_apply_ιMulti ((koszulDivisorialRational D).map j).hom y).symm)

/-- The comparison with the chapter's actual term is the sheafification
of the comparison on sections. -/
def sheafTermIso {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    koszulTermSheaf D a q ≅
      (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).obj
        (presheafTerm (koszulHolomorphicRational X) (koszulDivisorialRational D) a q) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)).mapIso (rawTermIso D a q)

#print axioms rawTermIso
#print axioms sheafTermIso

end CodexAIGC.KoszulCohomologyNaturality

