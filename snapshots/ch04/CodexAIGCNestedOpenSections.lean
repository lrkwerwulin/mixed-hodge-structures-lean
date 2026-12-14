import CodexAIGCNestedOpenRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.NestedOpenSections
open MixedHodge
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

theorem presheaf_map_to_top (B : TopCat.Presheaf (ModuleCat R) S)
    {U W : Opens S} (eU : U=⊤) (eW : W=⊤) (m : U ⟶ W) :
    B.map m.op ≫ eqToHom (congrArg (fun Z : Opens S => B.obj (op Z)) eU) =
      eqToHom (congrArg (fun Z : Opens S => B.obj (op Z)) eW) := by
  subst U
  subst W
  have hm : m = 𝟙 (⊤ : Opens S) := Subsingleton.elim _ _
  rw [hm]
  simp

theorem unit_square (A : ModuleSheaf R S) :
    A.obj.map (homOfLE h).op ≫ OpenSectionsComparison.unit R V A =
      OpenSectionsComparison.unit R O A ≫ (NestedOpenRestriction.map R h A).hom.app (op ⊤) := by
  let B := (TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A
  let j := V.inclusion'
  let i := O.inclusion'
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) j).unit.app A
  let a := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i).unit.app A
  let g := NestedOpenRestriction.map R h A
  let U := (Opens.map i).obj O
  let J := (Opens.map j).obj O
  let W := (Opens.map j).obj V
  have eU : U=⊤ := Opens.inclusion'_map_eq_top O
  have eW : W=⊤ := Opens.inclusion'_map_eq_top V
  have eJ : J=⊤ := by
    ext x
    change (x.val ∈ O) ↔ True
    exact iff_true_intro (h x.property)
  have nη := η.hom.naturality (homOfLE h).op
  change A.obj.map (homOfLE h).op ≫ η.hom.app (op V) =
    η.hom.app (op O) ≫ B.obj.map ((Opens.map j).map (homOfLE h)).op at nη
  have ht := presheaf_map_to_top R B.obj eW eJ ((Opens.map j).map (homOfLE h))
  have hleft : A.obj.map (homOfLE h).op ≫ OpenSectionsComparison.unit R V A =
      η.hom.app (op O) ≫ eqToHom (congrArg (fun Z : Opens (TopCat.of V) => B.obj.obj (op Z)) eJ) := by
    dsimp only [OpenSectionsComparison.unit]
    change A.obj.map (homOfLE h).op ≫ (η.hom.app (op V) ≫
      eqToHom (congrArg (fun Z : Opens (TopCat.of V) => B.obj.obj (op Z)) eW)) = _
    rw [← Category.assoc,nη,Category.assoc,ht]
  have hg := NatTrans.congr_app (congrArg (fun t => t.hom) (NestedOpenRestriction.unit_map R h A)) (op O)
  change a.hom.app (op O) ≫ g.hom.app (op U) = η.hom.app (op O) at hg
  have ng := eqToHom_naturality (fun Z : Opens (TopCat.of O) => g.hom.app (op Z)) eU
  have hright : OpenSectionsComparison.unit R O A ≫ g.hom.app (op ⊤) =
      η.hom.app (op O) ≫ eqToHom (congrArg (fun Z : Opens (TopCat.of V) => B.obj.obj (op Z)) eJ) := by
    dsimp only [OpenSectionsComparison.unit]
    rw [Category.assoc,← ng,← Category.assoc]
    change (a.hom.app (op O) ≫ g.hom.app (op U)) ≫ _ = _
    rw [hg]
  exact hleft.trans hright.symm

theorem global_formula (A : ModuleSheaf R S) :
    (nativeGlobalSections R (TopCat.of O)).map (NestedOpenRestriction.map R h A) ≫
      (globalPushforwardIso R (openInclusion h)
        ((TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A)).hom ≫
      (OpenSectionsComparison.iso R V).hom.app A =
      (OpenSectionsComparison.iso R O).hom.app A ≫ A.obj.map (homOfLE h).op := by
  let B := (TopCat.Sheaf.pullback (ModuleCat R) V.inclusion').obj A
  let C := (TopCat.Sheaf.pullback (ModuleCat R) O.inclusion').obj A
  let g := NestedOpenRestriction.map R h A
  let eO := globalSectionsWholeIso (TopCat.of O) R
  let eV := globalSectionsWholeIso (TopCat.of V) R
  let uO := OpenSectionsComparison.unit R O A
  let uV := OpenSectionsComparison.unit R V A
  have hs := unit_square R h A
  have hg : g.hom.app (op ⊤) ≫ inv uV = inv uO ≫ A.obj.map (homOfLE h).op := by
    apply (cancel_epi uO).mp
    rw [← Category.assoc,← hs,Category.assoc,IsIso.hom_inv_id,Category.comp_id,IsIso.hom_inv_id_assoc]
  calc
   _ = ((nativeGlobalSections R (TopCat.of O)).map g ≫ eO.hom.app _) ≫ inv uV := by
     rw [OpenSectionsComparison.iso_hom_app]
     change (nativeGlobalSections R (TopCat.of O)).map g ≫
       (eO.hom.app _ ≫ eV.inv.app B) ≫ (eV.hom.app B ≫ inv uV) = _
     simp only [Category.assoc,Iso.inv_hom_id_app_assoc]
   _ = (eO.hom.app C ≫ g.hom.app (op ⊤)) ≫ inv uV := by
     exact congrArg (fun m => m ≫ inv uV) (eO.hom.naturality g)
   _ = _ := by
     rw [Category.assoc,hg,← Category.assoc,OpenSectionsComparison.iso_hom_app]

end CodexAIGC.NestedOpenSections
