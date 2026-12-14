import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.ConstantSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace CodexAIGC.ModuleEtaleSpace

private theorem isIso_constant_germ {S : TopCat.{0}} (M : ModuleCat.{0} ℚ) (y : S) :
    IsIso (TopCat.Presheaf.Γgerm ((Functor.const (Opens S)ᵒᵖ).obj M) y) := by
  let P : TopCat.Presheaf (ModuleCat ℚ) S := (Functor.const (Opens S)ᵒᵖ).obj M
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    have h : P.germ ⊤ y (by simp) a = P.germ ⊤ y (by simp) b := hab
    obtain ⟨W, hy, i, j, he⟩ := P.germ_eq y (by simp) (by simp) a b h
    exact he
  · intro v
    obtain ⟨U, hy, a, ha⟩ := P.exists_germ_eq v
    use a
    exact (P.germ_res_apply (homOfLE le_top) y hy a).symm.trans ha

/-- A constant restriction produces a family of sections on the original
open set whose parameters identify with the stalk at any point in it. -/
theorem exists_section_chart {X : TopCat.{0}} (A : X.Sheaf (ModuleCat.{0} ℚ))
    (U : Opens X) (M : ModuleCat.{0} ℚ)
    (e : (TopCat.Sheaf.pullback (ModuleCat ℚ) U.inclusion').obj A ≅
      (constantSheaf (Opens.grothendieckTopology U) (ModuleCat ℚ)).obj M) :
    ∃ u : M ⟶ A.obj.obj (op U), ∀ (x : X) (hx : x ∈ U),
      IsIso (u ≫ TopCat.Presheaf.germ A.obj U x hx) := by
  let S := (Opens.toTopCat X).obj U
  let C := ModuleCat ℚ
  let P : PresheafedSpace C := ⟨X, A.obj⟩
  let hU := U.isOpenEmbedding
  let B := (hU.sheafPullback C).obj A
  let G := (constantSheaf (Opens.grothendieckTopology S) C).obj M
  let q : G ≅ B := e.symm ≪≫ (hU.sheafPullbackIso C).app A
  let F : TopCat.Presheaf C S := (Functor.const (Opens S)ᵒᵖ).obj M
  let η : F ⟶ G.obj := (sheafificationAdjunction (Opens.grothendieckTopology S) C).unit.app F
  let V := hU.functor.obj (⊤ : Opens S)
  have hV : V = U := Opens.isOpenEmbedding_obj_top U
  let v : M ⟶ A.obj.obj (op V) := η.app (op ⊤) ≫ q.hom.hom.app (op ⊤)
  refine ⟨v ≫ A.obj.map (eqToHom hV.symm).op, ?_⟩
  intro x hx
  let y : S := ⟨x, hx⟩
  let hy : y ∈ (⊤ : Opens S) := by simp
  have hxV : x ∈ V := hV.symm ▸ hx
  have hres : A.obj.map (eqToHom hV.symm).op ≫ TopCat.Presheaf.germ A.obj U x hx =
      TopCat.Presheaf.germ A.obj V x hxV := by
    exact TopCat.Presheaf.germ_res A.obj (eqToHom hV.symm) x hx
  let E := P.restrictStalkIso hU y
  have hrest : TopCat.Presheaf.germ B.obj ⊤ y hy ≫ E.hom =
      TopCat.Presheaf.germ A.obj V x hxV :=
    P.restrictStalkIso_hom_eq_germ hU ⊤ y hy
  let H := TopCat.Presheaf.stalkFunctor C y
  letI : IsIso (H.map η) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y C F
  haveI : IsIso (H.map q.hom.hom) := by
    change IsIso (H.map ((TopCat.Sheaf.forget C S).map q.hom))
    infer_instance
  letI : IsIso (F.germ ⊤ y hy) := isIso_constant_germ M y
  rw [Category.assoc, hres, ← hrest]
  change IsIso ((η.app (op ⊤) ≫ q.hom.hom.app (op ⊤)) ≫
    TopCat.Presheaf.germ B.obj ⊤ y hy ≫ E.hom)
  simp only [Category.assoc]
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    ← TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  change IsIso (F.germ ⊤ y hy ≫ H.map η ≫ H.map q.hom.hom ≫ E.hom)
  infer_instance

#print axioms exists_section_chart

end CodexAIGC.ModuleEtaleSpace
