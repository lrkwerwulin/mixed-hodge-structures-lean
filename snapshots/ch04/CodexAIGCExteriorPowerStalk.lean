import CodexAIGCSymmetricPowerStalk
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ExteriorPowerStalk

variable {R : Type} [CommRing R] {T : TopCat.{0}}

def power (n : ℕ) : ModuleCat R ⥤ ModuleCat R where
  obj A := ModuleCat.of R (⋀[R]^n A)
  map f := ModuleCat.ofHom (exteriorPower.map n f.hom)
  map_id _ := ModuleCat.hom_ext (exteriorPower.map_id (n := n))
  map_comp f g := ModuleCat.hom_ext (exteriorPower.map_comp f.hom g.hom)

variable (P : T.Presheaf (ModuleCat R)) (x : T) (n : ℕ)

private abbrev Q : T.Presheaf (ModuleCat R) := P ⋙ power n

private def sectionWedge (V : Opens T) :
    MultilinearMap R (fun _ : Fin n => P.obj (op V)) ((Q P n).obj (op V)) :=
  (exteriorPower.ιMulti R n).toMultilinearMap

private theorem restriction {U V : Opens T} (f : U ⟶ V) (v : Fin n → P.obj (op V)) :
    (Q P n).map f.op (sectionWedge P n V v) =
      sectionWedge P n U (fun i => P.map f.op (v i)) :=
  exteriorPower.map_apply_ιMulti (P.map f.op).hom v

private def germWedge : (P.stalk x) [⋀^Fin n]→ₗ[R] (Q P n).stalk x where
  __ := FiniteMultilinearStalk.lift P (Q P n) x (sectionWedge P n) (restriction P n)
  map_eq_zero_of_eq' v i j hv hij := by
    obtain ⟨⟨U, hxU, a, ha⟩⟩ := FiniteMultilinearStalk.exists_representative P x v
    have heq := (ha i).trans (hv.trans (ha j).symm)
    obtain ⟨V, hxV, f, g, hfg⟩ := P.germ_eq x hxU hxU (a i) (a j) heq
    have hgf : g = f := Subsingleton.elim _ _
    rw [hgf] at hfg
    let b (k : Fin n) := P.map f.op (a k)
    have hb : v = fun k => P.germ V x hxV (b k) := by
      funext k
      exact ((P.germ_res_apply f x hxV (a k)).trans (ha k)).symm
    rw [hb]
    calc
      _ = (Q P n).germ V x hxV (exteriorPower.ιMulti R n b) :=
        FiniteMultilinearStalk.lift_germ P (Q P n) x (sectionWedge P n) (restriction P n) V hxV b
      _ = 0 := by
        rw [(exteriorPower.ιMulti R n).map_eq_zero_of_eq b hfg hij]
        exact map_zero ((Q P n).germ V x hxV).hom

private def fromStalk : (power n).obj (P.stalk x) ⟶ (Q P n).stalk x :=
  ModuleCat.ofHom (exteriorPower.alternatingMapLinearEquiv (germWedge P x n))

private theorem fromStalk_wedge (U : Opens T) (hx : x ∈ U) (v : Fin n → P.obj (op U)) :
    fromStalk P x n (exteriorPower.ιMulti R n (fun i => P.germ U x hx (v i))) =
      (Q P n).germ U x hx (exteriorPower.ιMulti R n v) := by
  change exteriorPower.alternatingMapLinearEquiv (germWedge P x n)
    (exteriorPower.ιMulti R n (fun i => P.germ U x hx (v i))) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact FiniteMultilinearStalk.lift_germ P (Q P n) x (sectionWedge P n) (restriction P n) U hx v

private theorem comparison_wedge (U : Opens T) (hx : x ∈ U) (v : Fin n → P.obj (op U)) :
    SymmetricPowerStalk.comparison (power n) P x ((Q P n).germ U x hx (exteriorPower.ιMulti R n v)) =
      exteriorPower.ιMulti R n (fun i => P.germ U x hx (v i)) := by
  rw [SymmetricPowerStalk.comparison_germ]
  exact exteriorPower.map_apply_ιMulti (P.germ U x hx).hom v

/-- The exterior-power comparison of Stacks 01CH over a fixed coefficient ring. -/
def iso : (Q P n).stalk x ≅ (power n).obj (P.stalk x) where
  hom := SymmetricPowerStalk.comparison (power n) P x
  inv := fromStalk P x n
  hom_inv_id := by
    apply colimit.hom_ext
    intro V
    let U := V.unop.val
    let hx := V.unop.property
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    ext v
    change fromStalk P x n (SymmetricPowerStalk.comparison (power n) P x
      ((Q P n).germ U x hx (exteriorPower.ιMulti R n v))) =
        (Q P n).germ U x hx (exteriorPower.ιMulti R n v)
    rw [comparison_wedge, fromStalk_wedge]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    ext v
    obtain ⟨⟨U, hx, a, ha⟩⟩ := FiniteMultilinearStalk.exists_representative P x v
    rw [show v = fun i => P.germ U x hx (a i) from funext fun i => (ha i).symm]
    change SymmetricPowerStalk.comparison (power n) P x (fromStalk P x n
      (exteriorPower.ιMulti R n (fun i => P.germ U x hx (a i)))) =
        exteriorPower.ιMulti R n (fun i => P.germ U x hx (a i))
    rw [fromStalk_wedge, comparison_wedge]

@[simp]
theorem iso_hom_germ_wedge (U : Opens T) (hx : x ∈ U) (v : Fin n → P.obj (op U)) :
    (iso P x n).hom (TopCat.Presheaf.germ (P ⋙ power n) U x hx (exteriorPower.ιMulti R n v)) =
      exteriorPower.ιMulti R n (fun i => P.germ U x hx (v i)) :=
  comparison_wedge P x n U hx v

end CodexAIGC.ExteriorPowerStalk

#print axioms CodexAIGC.ExteriorPowerStalk.iso_hom_germ_wedge
