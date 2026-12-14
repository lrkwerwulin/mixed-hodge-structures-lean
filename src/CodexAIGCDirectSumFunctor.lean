import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.DirectSum.Module

/-! The concrete algebraic direct sum is naturally the categorical coproduct.
Its exactness is obtained from mathlib's proved AB4 theorem for modules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.DirectSumFunctor
open CategoryTheory CategoryTheory.Limits
open scoped DirectSum
variable {R : Type u} [Ring R] {I : Type u} [DecidableEq I]

def sumFunctor : (Discrete I ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R where
  obj F := ModuleCat.of R (⨁ i : I, F.obj (Discrete.mk i))
  map f := ModuleCat.ofHom (DirectSum.lmap (fun i => (f.app (Discrete.mk i)).hom))
  map_id F := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp [DirectSum.lmap_lof]

def inclusion (F : Discrete I ⥤ ModuleCat.{u} R) (i : I) :
    F.obj (Discrete.mk i) ⟶ sumFunctor.obj F :=
  ModuleCat.ofHom (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i)

theorem inclusion_naturality {F G : Discrete I ⥤ ModuleCat.{u} R}
    (f : F ⟶ G) (i : I) :
    inclusion F i ≫ sumFunctor.map f = f.app (Discrete.mk i) ≫ inclusion G i := by
  apply ModuleCat.hom_ext
  ext x
  exact DirectSum.lmap_lof (fun j => (f.app (Discrete.mk j)).hom) i x

def sumCocone (F : Discrete I ⥤ ModuleCat.{u} R) : Cocone F where
  pt := sumFunctor.obj F
  ι := Discrete.natTrans (fun i => inclusion F i.as)

def sumIsColimit (F : Discrete I ⥤ ModuleCat.{u} R) : IsColimit (sumCocone F) where
  desc s := ModuleCat.ofHom (DirectSum.toModule R I _
    (fun i => (s.ι.app (Discrete.mk i)).hom))
  fac s i := by
    apply ModuleCat.hom_ext
    ext x
    change DirectSum.toModule R I s.pt (fun j => (s.ι.app (Discrete.mk j)).hom)
      (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i.as x) = _
    simp only [DirectSum.toModule_lof]
  uniq s m h := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    ext x
    have hi := congrArg (fun f => f.hom x) (h (Discrete.mk i))
    change m.hom (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i x) =
      (s.ι.app (Discrete.mk i)).hom x at hi
    change m.hom (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i x) =
      DirectSum.toModule R I s.pt (fun j => (s.ι.app (Discrete.mk j)).hom)
        (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i x)
    rw [DirectSum.toModule_lof]
    exact hi

def sumColimitIso (F : Discrete I ⥤ ModuleCat.{u} R) :
    sumFunctor.obj F ≅ colimit F :=
  (sumIsColimit F).coconePointUniqueUpToIso (colimit.isColimit F)

@[reassoc (attr := simp)] theorem inclusion_sumColimitIso_hom
    (F : Discrete I ⥤ ModuleCat.{u} R) (i : I) :
    inclusion F i ≫ (sumColimitIso F).hom = colimit.ι F (Discrete.mk i) :=
  (sumIsColimit F).comp_coconePointUniqueUpToIso_hom _ (Discrete.mk i)

def sumFunctorColimitIso :
    (sumFunctor : (Discrete I ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) ≅ colim :=
  NatIso.ofComponents sumColimitIso (by
    intro F G f
    apply (sumIsColimit F).hom_ext
    intro i
    change inclusion F i.as ≫ sumFunctor.map f ≫ (sumColimitIso G).hom =
      inclusion F i.as ≫ (sumColimitIso F).hom ≫ colim.map f
    rw [← Category.assoc, inclusion_naturality, Category.assoc,
      inclusion_sumColimitIso_hom, ← Category.assoc, inclusion_sumColimitIso_hom]
    exact (colimit.ι_map f (Discrete.mk i.as)).symm)

instance sumFunctorAdditive :
    (sumFunctor : (Discrete I ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).Additive where
  map_add {F G} {f g} := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change DirectSum.lmap (fun j => ((f+g).app (Discrete.mk j)).hom)
      (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i x) =
      DirectSum.lmap (fun j => (f.app (Discrete.mk j)).hom)
        (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i x) +
      DirectSum.lmap (fun j => (g.app (Discrete.mk j)).hom)
        (DirectSum.lof R I (fun j => F.obj (Discrete.mk j)) i x)
    simp only [DirectSum.lmap_lof]
    change DirectSum.lof R I (fun j => G.obj (Discrete.mk j)) i
      (((f.app (Discrete.mk i)).hom + (g.app (Discrete.mk i)).hom) x) = _
    rw [LinearMap.add_apply, map_add]

instance sumFunctorPreservesHomology :
    (sumFunctor : (Discrete I ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).PreservesHomology := by
  letI : PreservesFiniteLimits
      (sumFunctor : (Discrete I ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
    preservesFiniteLimits_of_natIso (sumFunctorColimitIso (R := R) (I := I)).symm
  letI : PreservesFiniteColimits
      (sumFunctor : (Discrete I ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
    preservesFiniteColimits_of_natIso (sumFunctorColimitIso (R := R) (I := I)).symm
  infer_instance

end CodexAIGC.MixedHodge.DirectSumFunctor
