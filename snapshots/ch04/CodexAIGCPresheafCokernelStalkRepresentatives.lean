import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.PresheafCokernelStalkRepresentatives

variable {R : Type} [CommRing R] {T : TopCat.{0}} {J : Type} {shape : ComplexShape J}

abbrev P := TopCat.Presheaf (ModuleCat.{0} R) T

local instance : HasZeroMorphisms (P (R := R) (T := T)) :=
  inferInstanceAs (HasZeroMorphisms ((Opens T)ᵒᵖ ⥤ ModuleCat.{0} R))

local instance : Preadditive (P (R := R) (T := T)) :=
  inferInstanceAs (Preadditive ((Opens T)ᵒᵖ ⥤ ModuleCat.{0} R))

local instance : Abelian (P (R := R) (T := T)) :=
  inferInstanceAs (Abelian ((Opens T)ᵒᵖ ⥤ ModuleCat.{0} R))

/-- The evaluated cokernel projection has exactly the actual evaluated
lower range, for the original complex shape. -/
theorem section_mem_range {A B : HomologicalComplex (P (R := R) (T := T)) shape}
    (i : A ⟶ B) (n : J) (U : Opens T) (a : (B.X n).obj (op U))
    (h : ((cokernel.π i).f n).app (op U) a = 0) :
    ∃ c : (A.X n).obj (op U), (i.f n).app (op U) c = a := by
  let F := HomologicalComplex.eval (P (R := R) (T := T)) shape n
  let E := (evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)
  letI : E.Additive :=
    inferInstanceAs (((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)).Additive)
  letI : PreservesFiniteLimits E :=
    inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)))
  letI : PreservesFiniteColimits E :=
    inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)))
  let S := ShortComplex.cokernelSequence i
  have hF : (S.map F).Exact := (ShortComplex.cokernelSequence_exact i).map F
  have hS : ((S.map F).map E).Exact := hF.map E
  exact (ShortComplex.moduleCat_exact_iff ((S.map F).map E)).1 hS a h

def stalkComplex (Q : HomologicalComplex (P (R := R) (T := T)) shape) (x : T) :
    HomologicalComplex (ModuleCat.{0} R) shape :=
  ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).mapHomologicalComplex shape).obj Q

/-- A cycle of the actual cokernel stalk complex has a representative in
the original upper presheaf whose derivative lies in the lower presheaf
on an actual neighborhood. -/
theorem exists_cycle_rep {A B : HomologicalComplex (P (R := R) (T := T)) shape}
    (i : A ⟶ B) (n nextIndex : J) (x : T)
    (z : ((stalkComplex (cokernel i) x).d n nextIndex).hom.ker) :
    ∃ (U : Opens T) (hx : x ∈ U) (a : (B.X n).obj (op U)),
      (∃ c : (A.X nextIndex).obj (op U),
        (i.f nextIndex).app (op U) c = (B.d n nextIndex).app (op U) a) ∧
      ((cokernel i).X n).germ U x hx (((cokernel.π i).f n).app (op U) a) = z.val := by
  let Q := cokernel i
  let r := cokernel.π i
  obtain ⟨U,hxU,q,hq⟩ := (Q.X n).exists_germ_eq z.val
  let E := (evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)
  let F := HomologicalComplex.eval (P (R := R) (T := T)) shape n
  letI : Epi r := by dsimp only [r]; infer_instance
  letI : Epi (F.map r) := F.map_epi r
  letI : Epi ((r.f n).app (op U)) := E.map_epi (F.map r)
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective ((r.f n).app (op U))).1
    (by infer_instance) q
  have hz : (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map
      (Q.d n nextIndex) z.val = 0 := LinearMap.mem_ker.mp z.property
  have hc : (Q.X nextIndex).germ U x hxU ((Q.d n nextIndex).app (op U) q) = 0 :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (Q.d n nextIndex) q).symm.trans
      ((congrArg ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map
        (Q.d n nextIndex)) hq).trans hz)
  have h0 : (Q.X nextIndex).germ U x hxU (0 : (Q.X nextIndex).obj (op U)) = 0 := map_zero _
  obtain ⟨W,hxW,j,k,hW⟩ := (Q.X nextIndex).germ_eq x hxU hxU _ _ (hc.trans h0.symm)
  have hW0 : (Q.X nextIndex).map j.op ((Q.d n nextIndex).app (op U) q) = 0 :=
    hW.trans (map_zero _)
  let aW := (B.X n).map j.op a
  have hr : (r.f n).app (op W) aW = (Q.X n).map j.op q :=
    (ConcreteCategory.congr_hom ((r.f n).naturality j.op) a).trans
      (congrArg ((Q.X n).map j.op) ha)
  have hd : (Q.d n nextIndex).app (op W) ((r.f n).app (op W) aW) = 0 := by
    rw [hr]
    exact (ConcreteCategory.congr_hom ((Q.d n nextIndex).naturality j.op) q).trans hW0
  have hcomm := ConcreteCategory.congr_hom (NatTrans.congr_app (r.comm n nextIndex) (op W)) aW
  have hproj : (r.f nextIndex).app (op W) ((B.d n nextIndex).app (op W) aW) = 0 :=
    hcomm.symm.trans hd
  refine ⟨W,hxW,aW,section_mem_range i nextIndex W _ hproj,?_⟩
  rw [hr]
  exact ((Q.X n).germ_res_apply j x hxW q).trans hq

/-- A representative is zero in the actual cokernel stalk exactly when
its restriction is an actual lower-presheaf section on a neighborhood. -/
theorem germ_zero_iff_local_range {A B : HomologicalComplex (P (R := R) (T := T)) shape}
    (i : A ⟶ B) (n : J) (U : Opens T) (x : T) (hx : x ∈ U)
    (a : (B.X n).obj (op U)) :
    ((cokernel i).X n).germ U x hx (((cokernel.π i).f n).app (op U) a) = 0 ↔
      ∃ (W : Opens T) (_ : x ∈ W) (hWU : W ≤ U) (c : (A.X n).obj (op W)),
        (i.f n).app (op W) c = (B.X n).map (homOfLE hWU).op a := by
  let Q := cokernel i
  let r := cokernel.π i
  constructor
  · intro h
    have h0 : (Q.X n).germ U x hx (0 : (Q.X n).obj (op U)) = 0 := map_zero _
    obtain ⟨W,hxW,j,k,hW⟩ := (Q.X n).germ_eq x hx hx _ _ (h.trans h0.symm)
    have hproj : (r.f n).app (op W) ((B.X n).map j.op a) = 0 :=
      (ConcreteCategory.congr_hom ((r.f n).naturality j.op) a).trans
        (hW.trans (map_zero _))
    obtain ⟨c,hc⟩ := section_mem_range i n W _ hproj
    exact ⟨W,hxW,j.le,c,hc⟩
  · rintro ⟨W,hxW,hWU,c,hc⟩
    let j := homOfLE hWU
    have hzero : (r.f n).app (op W) ((i.f n).app (op W) c) = 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun f => f.f n) (cokernel.condition i)) (op W)) c
    have hres : (Q.X n).map j.op ((r.f n).app (op U) a) = 0 := by
      have hnat : (r.f n).app (op W) ((B.X n).map j.op a) =
          (Q.X n).map j.op ((r.f n).app (op U) a) :=
        ConcreteCategory.congr_hom ((r.f n).naturality j.op) a
      exact hnat.symm.trans ((congrArg ((r.f n).app (op W)) hc).symm.trans hzero)
    have h := (Q.X n).germ_res_apply j x hxW ((r.f n).app (op U) a)
    rw [hres, map_zero] at h
    exact h.symm

end CodexAIGC.PresheafCokernelStalkRepresentatives

#print axioms CodexAIGC.PresheafCokernelStalkRepresentatives.exists_cycle_rep
#print axioms CodexAIGC.PresheafCokernelStalkRepresentatives.germ_zero_iff_local_range
#print axioms CodexAIGC.PresheafCokernelStalkRepresentatives.section_mem_range
