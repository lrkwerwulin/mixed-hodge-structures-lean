import CodexAIGCClosedPushforwardStalkwise
import CodexAIGCNativeFlatSheafExtension
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf TopologicalSpace Topology Opposite

namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open NativeModuleSheaves

variable {R S : Type} [CommRing R] [CommRing S] {A X : TopCat}

private theorem sections_empty_isZero {T : TopCat} (F : TopCat.Sheaf (ModuleCat R) T) :
    IsZero (F.obj.obj (op ⊥)) :=
  (isZero_zero (ModuleCat R)).of_iso
    ((isZero_zero (ModuleCat R)).isoIsTerminal (TopCat.Sheaf.isTerminalOfEqEmpty F rfl)).symm

set_option maxHeartbeats 450000 in
/-- Scalar extension of module sheaves commutes with direct image by a closed embedding. -/
def closedPushforwardExtension (f : R →+* S) (i : A ⟶ X) (hi : IsClosedEmbedding i.hom)
    (F : ModuleSheaf R A) :
    (extend X f).obj ((TopCat.Sheaf.pushforward (ModuleCat R) i).obj F) ≅
      (TopCat.Sheaf.pushforward (ModuleCat S) i).obj ((extend A f).obj F) := by
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology A
  let P : A.Presheaf (ModuleCat S) := F.obj ⋙ ModuleCat.extendScalars f
  let Q : ModuleSheaf S A := (extend A f).obj F
  let η : P ⟶ Q.obj := toSheafify K P
  let G := TopCat.Presheaf.pushforward (ModuleCat S) i
  let H := (TopCat.Sheaf.pushforward (ModuleCat S) i).obj Q
  let adj := sheafificationAdjunction J (ModuleCat S)
  let m := (adj.homEquiv (G.obj P) H).symm (G.map η)
  have hcomp : toSheafify J (G.obj P) ≫ m.hom = G.map η := by
    have e := (adj.homEquiv_unit (G.obj P) H m).symm.trans ((adj.homEquiv (G.obj P) H).apply_symm_apply (G.map η))
    rw [← sheafificationAdjunction_unit_app]
    exact e
  haveI (x : X) : IsIso ((stalkFunctor (ModuleCat S) x).map m.hom) := by
    let E := stalkFunctor (ModuleCat S) x
    haveI : IsIso (E.map (toSheafify J (G.obj P))) :=
      stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat S) (G.obj P)
    haveI : IsIso (E.map (G.map η)) :=
      ClosedPushforwardStalkwise.stalkwise_iso i hi η
        ((ModuleCat.extendScalars f).map_isZero (sections_empty_isZero F))
        (sections_empty_isZero Q)
        (fun a => stalkFunctor_map_unit_toSheafify_isIso a (ModuleCat S) P) x
    have e : E.map (toSheafify J (G.obj P)) ≫ E.map m.hom = E.map (G.map η) := by
      rw [← Functor.map_comp, hcomp]
    haveI : IsIso (E.map (toSheafify J (G.obj P)) ≫ E.map m.hom) := e ▸ ‹_›
    exact IsIso.of_isIso_comp_left (E.map (toSheafify J (G.obj P))) (E.map m.hom)
  letI : IsIso m := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso m
  exact asIso m

end CodexAIGC.MixedHodge.NativeSheafCoefficients

#print axioms CodexAIGC.MixedHodge.NativeSheafCoefficients.closedPushforwardExtension