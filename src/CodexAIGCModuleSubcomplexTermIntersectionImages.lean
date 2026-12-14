import CodexAIGCModuleSubcomplexTermQuotientDictionary
import CodexAIGCExactFunctorSubobjectIntersectionImage
import Mathlib.Algebra.Category.ModuleCat.Images

/-! Prepared, unverified: actual module subcomplex term ranges preserve
categorical intersections and categorical images, via actual degree evaluation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory CategoryTheory.Limits HomologicalComplex ExactFunctorFiltrations
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}

lemma termRange_inf (P Q : Subobject C) (i : ℤ) :
    termRange (P ⊓ Q) i = termRange P i ⊓ termRange Q i := by
  apply le_antisymm
  · exact le_inf (termRange_mono inf_le_left i) (termRange_mono inf_le_right i)
  · rintro x ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    let E := HomologicalComplex.eval (ModuleCat K) (.up ℤ) i
    let hp := E.map_isPullback (Subobject.inf_isPullback P Q)
    let a : ModuleCat.of K K ⟶ (P : CochainComplex (ModuleCat K) ℤ).X i :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton K _ y)
    let b : ModuleCat.of K K ⟶ (Q : CochainComplex (ModuleCat K) ℤ).X i :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton K _ z)
    have hab : a ≫ P.arrow.f i = b ≫ Q.arrow.f i := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      dsimp only [a, b, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
      simp only [LinearMap.toSpanSingleton_apply, map_smul]
      rw [hy,hz]
    let l := hp.lift a b hab
    refine ⟨l.hom 1, ?_⟩
    have hf := hp.lift_fst a b hab
    have hc := congrArg (fun t : ModuleCat.of K K ⟶
      (P : CochainComplex (ModuleCat K) ℤ).X i => t.hom 1) hf
    have hi := congrArg (fun t : ((P ⊓ Q : Subobject C) : CochainComplex (ModuleCat K) ℤ) ⟶ C =>
      (t.f i).hom (l.hom 1)) (Subobject.ofLE_arrow (inf_le_left : P ⊓ Q ≤ P))
    change (P.arrow.f i).hom (((Subobject.ofLE (P ⊓ Q) P inf_le_left).f i).hom (l.hom 1)) =
      ((P ⊓ Q).arrow.f i).hom (l.hom 1) at hi
    rw [← hi]
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply, E, a,
      HomologicalComplex.eval_map, ModuleCat.hom_ofHom] at hc
    have hc' : ((Subobject.ofLE (P ⊓ Q) P inf_le_left).f i).hom (l.hom 1) = y := by
      simp only [LinearMap.toSpanSingleton_apply, one_smul] at hc
      convert hc using 1; rfl
    exact (congrArg (P.arrow.f i).hom hc').trans hy


lemma termRange_image {D : CochainComplex (ModuleCat.{0} K) ℤ}
    (f : C ⟶ D) (i : ℤ) :
    termRange (imageSubobject f) i = LinearMap.range (f.f i).hom := by
  let E := HomologicalComplex.eval (ModuleCat K) (.up ℤ) i
  let e : (imageSubobject f : CochainComplex (ModuleCat K) ℤ).X i ≅
      ModuleCat.of K (LinearMap.range (f.f i).hom) :=
    E.mapIso (imageSubobjectIso f) ≪≫ (PreservesImage.iso E f).symm ≪≫
      ModuleCat.imageIsoRange (f.f i)
  have he : e.hom ≫ ModuleCat.ofHom (LinearMap.range (f.f i).hom).subtype =
      (imageSubobject f).arrow.f i := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    simp only [Category.assoc]
    rw [ModuleCat.imageIsoRange_hom_subtype]
    have hi := PreservesImage.inv_comp_image_ι_map E f
    have ht := congrArg (fun t => E.map (imageSubobjectIso f).hom ≫ t) hi
    exact ht.trans (by rw [← E.map_comp, imageSubobject_arrow]; rfl)
  have hr := congrArg (fun t => LinearMap.range t.hom) he
  rw [ModuleCat.hom_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance),
    Submodule.map_top] at hr
  change (LinearMap.range (f.f i).hom).subtype.range = _ at hr
  rw [Submodule.range_subtype] at hr
  exact hr.symm

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations