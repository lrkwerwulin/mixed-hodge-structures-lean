import CodexAIGCPresheafCokernelStalkRepresentatives
import CodexAIGCSheafifiedLocalExactness
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.SheafificationStalkComplexUnit

open PresheafCokernelStalkRepresentatives

variable {R : Type} [CommRing R] {T : TopCat.{0}} {J : Type} {shape : ComplexShape J}

local instance : HasZeroMorphisms (P (R := R) (T := T)) :=
  inferInstanceAs (HasZeroMorphisms ((Opens T)ᵒᵖ ⥤ ModuleCat.{0} R))

local instance : Preadditive (P (R := R) (T := T)) :=
  inferInstanceAs (Preadditive ((Opens T)ᵒᵖ ⥤ ModuleCat.{0} R))

local instance : Abelian (P (R := R) (T := T)) :=
  inferInstanceAs (Abelian ((Opens T)ᵒᵖ ⥤ ModuleCat.{0} R))

abbrev sheafified (Q : HomologicalComplex (P (R := R) (T := T)) shape) :=
  ((SheafifiedLocalExactness.sheafify R T).mapHomologicalComplex shape).obj Q

abbrev underlying (Q : HomologicalComplex (P (R := R) (T := T)) shape) :=
  ((sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat.{0} R)).mapHomologicalComplex
    shape).obj (sheafified Q)

/-- The actual adjunction unit, assembled degreewise into a complex map. -/
def unitMap (Q : HomologicalComplex (P (R := R) (T := T)) shape) : Q ⟶ underlying Q where
  f n := toSheafify (Opens.grothendieckTopology T) (Q.X n)
  comm' i j _ := (toSheafify_naturality (Opens.grothendieckTopology T) (Q.d i j)).symm

def underlyingMap {Q Q' : HomologicalComplex (P (R := R) (T := T)) shape} (f : Q ⟶ Q') :
    underlying Q ⟶ underlying Q' :=
  ((sheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat.{0} R)).mapHomologicalComplex
    shape).map (((SheafifiedLocalExactness.sheafify R T).mapHomologicalComplex shape).map f)

theorem unitMap_naturality {Q Q' : HomologicalComplex (P (R := R) (T := T)) shape}
    (f : Q ⟶ Q') : f ≫ unitMap Q' = unitMap Q ≫ underlyingMap f := by
  apply HomologicalComplex.hom_ext
  intro n
  exact toSheafify_naturality (Opens.grothendieckTopology T) (f.f n)

def stalkUnit (Q : HomologicalComplex (P (R := R) (T := T)) shape) (x : T) :
    stalkComplex Q x ⟶ stalkComplex (underlying Q) x :=
  ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).mapHomologicalComplex shape).map
    (unitMap Q)

theorem stalkUnit_isIso (Q : HomologicalComplex (P (R := R) (T := T)) shape) (x : T) :
    IsIso (stalkUnit Q x) := by
  letI : ∀ n, IsIso ((stalkUnit Q x).f n) := fun n =>
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} R) (Q.X n)
  exact HomologicalComplex.Hom.isIso_of_components (stalkUnit Q x)

/-- The complex isomorphism is the actual unit on stalks, so its action
on every representative retains the original sheafification unit. -/
def iso (Q : HomologicalComplex (P (R := R) (T := T)) shape) (x : T) :
    stalkComplex Q x ≅ stalkComplex (underlying Q) x := by
  letI := stalkUnit_isIso Q x
  exact asIso (stalkUnit Q x)

theorem iso_hom_naturality {Q Q' : HomologicalComplex (P (R := R) (T := T)) shape}
    (f : Q ⟶ Q') (x : T) :
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).mapHomologicalComplex shape).map f ≫
        (iso Q' x).hom =
      (iso Q x).hom ≫
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).mapHomologicalComplex shape).map
          (underlyingMap f) := by
  let H := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).mapHomologicalComplex shape
  change H.map f ≫ H.map (unitMap Q') = H.map (unitMap Q) ≫ H.map (underlyingMap f)
  rw [← H.map_comp, unitMap_naturality, H.map_comp]

theorem iso_hom_germ (Q : HomologicalComplex (P (R := R) (T := T)) shape) (x : T)
    (n : J) (U : Opens T) (hx : x ∈ U) (a : (Q.X n).obj (op U)) :
    ((iso Q x).hom.f n) (TopCat.Presheaf.germ (Q.X n) U x hx a) =
      TopCat.Presheaf.germ ((underlying Q).X n) U x hx
        ((toSheafify (Opens.grothendieckTopology T) (Q.X n)).app (op U) a) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    (toSheafify (Opens.grothendieckTopology T) (Q.X n)) a

end CodexAIGC.SheafificationStalkComplexUnit

#print axioms CodexAIGC.SheafificationStalkComplexUnit.stalkUnit_isIso
#print axioms CodexAIGC.SheafificationStalkComplexUnit.iso_hom_germ
#print axioms CodexAIGC.SheafificationStalkComplexUnit.unitMap_naturality
#print axioms CodexAIGC.SheafificationStalkComplexUnit.iso_hom_naturality
