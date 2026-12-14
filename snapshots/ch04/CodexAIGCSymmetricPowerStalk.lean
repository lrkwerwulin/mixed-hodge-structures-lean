import CodexAIGCFiniteMultilinearStalk
import CodexAIGCSymmetricPowerMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace CodexAIGC.SymmetricPowerStalk

variable {R : Type} [CommRing R] {T : TopCat.{0}}

def power (n : ℕ) : ModuleCat R ⥤ ModuleCat R where
  obj A := ModuleCat.of R (SymmetricPower R (Fin n) A)
  map f := ModuleCat.ofHom (SymmetricPowerMap.map f.hom)
  map_id _ := ModuleCat.hom_ext SymmetricPowerMap.map_id
  map_comp f g := ModuleCat.hom_ext (SymmetricPowerMap.map_comp f.hom g.hom)

def comparison (F : ModuleCat R ⥤ ModuleCat R) (P : T.Presheaf (ModuleCat R)) (x : T) :
    TopCat.Presheaf.stalk (P ⋙ F) x ⟶ F.obj (P.stalk x) :=
  colimit.desc _ (F.mapCocone (colimit.cocone ((OpenNhds.inclusion x).op ⋙ P)))

@[simp]
theorem comparison_germ (F : ModuleCat R ⥤ ModuleCat R) (P : T.Presheaf (ModuleCat R))
    (x : T) (U : Opens T) (hx : x ∈ U) (a : F.obj (P.obj (op U))) :
    comparison F P x (TopCat.Presheaf.germ (P ⋙ F) U x hx a) = F.map (P.germ U x hx) a := by
  let c := F.mapCocone (colimit.cocone ((OpenNhds.inclusion x).op ⋙ P))
  exact ConcreteCategory.congr_hom (colimit.ι_desc c (op ⟨U,hx⟩)) a

private def desc {ι : Type} {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (f : MultilinearMap R (fun _ : ι => M) N)
    (hf : ∀ (σ : Equiv.Perm ι) (v : ι → M), f v = f (v ∘ σ)) :
    SymmetricPower R ι M →ₗ[R] N where
  __ := AddCon.lift _ (PiTensorProduct.lift f).toAddMonoidHom (by
    intro a b h
    induction h with
    | of _ _ h =>
      cases h with
      | perm σ v =>
        change (PiTensorProduct.lift f) (PiTensorProduct.tprod R v) =
          (PiTensorProduct.lift f) (PiTensorProduct.tprod R (v ∘ σ))
        simpa only [PiTensorProduct.lift.tprod] using hf σ v
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add _ _ ih₁ ih₂ => exact (AddCon.ker (PiTensorProduct.lift f).toAddMonoidHom).add ih₁ ih₂)
  map_smul' r a := by
    refine AddCon.induction_on a ?_
    intro b
    exact (PiTensorProduct.lift f).map_smul r b

private theorem desc_tprod {ι : Type} {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : MultilinearMap R (fun _ : ι => M) N)
    (hf : ∀ (σ : Equiv.Perm ι) (v : ι → M), f v = f (v ∘ σ))
    (v : ι → M) : desc f hf (SymmetricPower.tprod R v) = f v :=
  PiTensorProduct.lift.tprod v

variable (P : T.Presheaf (ModuleCat R)) (x : T) (n : ℕ)

private abbrev Q : T.Presheaf (ModuleCat R) := P ⋙ power n

private def operation (V : Opens T) :
    MultilinearMap R (fun _ : Fin n => P.obj (op V)) ((Q P n).obj (op V)) :=
  SymmetricPower.tprod R

private theorem restriction {U V : Opens T} (j : U ⟶ V) (v : Fin n → P.obj (op V)) :
    (Q P n).map j.op (operation P n V v) =
      operation P n U (fun i => P.map j.op (v i)) :=
  SymmetricPowerMap.map_tprod (P.map j.op).hom v

private abbrev germTprod :=
  FiniteMultilinearStalk.lift P (Q P n) x (operation P n) (restriction P n)

private theorem germTprod_perm :
    ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → P.stalk x),
      germTprod P x n v = germTprod P x n (v ∘ σ) := by
  intro σ v
  obtain ⟨a⟩ := FiniteMultilinearStalk.exists_representative P x v
  have hv : v = fun i => P.germ a.U x a.mem (a.sections i) :=
    funext (fun i => (a.germ_eq i).symm)
  rw [hv]
  change germTprod P x n (fun i => P.germ a.U x a.mem (a.sections i)) =
    germTprod P x n (fun i => P.germ a.U x a.mem (a.sections (σ i)))
  simp only [germTprod, FiniteMultilinearStalk.lift_germ, operation]
  exact congrArg (fun t => (Q P n).germ a.U x a.mem t)
    (SymmetricPower.tprod_equiv (R := R) σ a.sections).symm

private def fromStalk :
    (power n).obj (P.stalk x) ⟶ (Q P n).stalk x :=
  ModuleCat.ofHom (desc (germTprod P x n) (germTprod_perm P x n))

private theorem fromStalk_tprod_germs (U : Opens T) (hx : x ∈ U) (v : Fin n → P.obj (op U)) :
    fromStalk P x n (SymmetricPower.tprod R (fun i => P.germ U x hx (v i))) =
      (Q P n).germ U x hx (SymmetricPower.tprod R v) := by
  exact (desc_tprod (germTprod P x n) (germTprod_perm P x n)
    (fun i => P.germ U x hx (v i))).trans
    (FiniteMultilinearStalk.lift_germ P (Q P n) x (operation P n) (restriction P n) U hx v)

private theorem comparison_tprod (U : Opens T) (hx : x ∈ U) (v : Fin n → P.obj (op U)) :
    comparison (power n) P x ((Q P n).germ U x hx (SymmetricPower.tprod R v)) =
      SymmetricPower.tprod R (fun i => P.germ U x hx (v i)) := by
  rw [comparison_germ]
  exact SymmetricPowerMap.map_tprod (P.germ U x hx).hom v

/-- Stacks 01CH for the chapter's native symmetric-power quotient over a fixed ring. -/
def iso :
    (Q P n).stalk x ≅ (power n).obj (P.stalk x) where
  hom := comparison (power n) P x
  inv := fromStalk P x n
  hom_inv_id := by
    apply colimit.hom_ext
    intro V
    let U := V.unop.val
    let hx := V.unop.property
    apply ModuleCat.hom_ext
    apply SymmetricPowerMap.linearMap_ext
    intro v
    change fromStalk P x n (comparison (power n) P x
      ((Q P n).germ U x hx (SymmetricPower.tprod R v))) =
        (Q P n).germ U x hx (SymmetricPower.tprod R v)
    rw [comparison_tprod,fromStalk_tprod_germs]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply SymmetricPowerMap.linearMap_ext
    intro v
    obtain ⟨a⟩ := FiniteMultilinearStalk.exists_representative P x v
    have hv : v = fun i => P.germ a.U x a.mem (a.sections i) :=
      funext (fun i => (a.germ_eq i).symm)
    rw [hv]
    change comparison (power n) P x (fromStalk P x n
      (SymmetricPower.tprod R (fun i => P.germ a.U x a.mem (a.sections i)))) =
        SymmetricPower.tprod R (fun i => P.germ a.U x a.mem (a.sections i))
    rw [fromStalk_tprod_germs,comparison_tprod]

@[simp]
theorem iso_hom_germ_tprod (U : Opens T) (hx : x ∈ U) (v : Fin n → P.obj (op U)) :
    (iso P x n).hom (TopCat.Presheaf.germ (P ⋙ power n) U x hx (SymmetricPower.tprod R v)) =
      SymmetricPower.tprod R (fun i => P.germ U x hx (v i)) :=
  comparison_tprod P x n U hx v

end CodexAIGC.SymmetricPowerStalk

#print axioms CodexAIGC.SymmetricPowerStalk.iso_hom_germ_tprod
