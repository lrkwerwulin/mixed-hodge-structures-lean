import CodexAIGCRealModuleSheafification
import CodexAIGCNativeGodementResolutionExactness
import CodexAIGCNativeGodementSectionsComputation
import CodexAIGCNativeObjectAcyclicDimensionShift
import CodexAIGCNativeGlobalSectionsScalarComparison
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Actual arbitrary-CommRing flasque acyclicity, by module-valued Zorn lifting,
flasque Godement quotients and the original native Godement computation.
The section lifting argument follows Mathlib.Topology.Sheaves.Flasque
(Brian Nugent, Apache 2.0). No acyclicity conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopCat TopologicalSpace Opposite CategoryTheory TopCat.Presheaf TopCat.Sheaf CategoryTheory.Limits
open HomologicalComplex
open scoped AlgebraicGeometry
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.RingFlasque
open NativeModuleSheaves NativeGodement
section
variable (R : Type) [CommRing R]
variable {X : TopCat.{0}} {U : Opens X}

lemma modulePresheaf_sections_exact_of_exact
    {S : ShortComplex (TopCat.Presheaf (ModuleCat.{0} R) X)}
    (hS : S.Exact) (s : S.X₂.obj (op U)) (h : S.g.app (op U) s = 0) :
    ∃ t : S.X₁.obj (op U), S.f.app (op U) t = s := by
  let F := (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} R)).obj (op U)
  letI : F.Additive := by dsimp [F]; infer_instance
  have he : (S.map F).Exact :=
    (((Functor.exact_tfae F).out 1 3 rfl rfl).mpr
      ⟨inferInstance, inferInstance⟩) S hS
  exact ((S.map F).moduleCat_exact_iff).mp he s h

lemma moduleSheaf_sections_exact_of_left_exact
    {S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} R) X)}
    (hS : S.Exact) (hf : Mono S.f) (s : S.X₂.obj.obj (op U))
    (h : S.g.hom.app (op U) s = 0) :
    ∃ t : S.X₁.obj.obj (op U), S.f.hom.app (op U) t = s := by
  exact modulePresheaf_sections_exact_of_exact R
    ((((Functor.preservesFiniteLimits_tfae (TopCat.Sheaf.forget ..)).out 1 3 rfl rfl).mpr
      inferInstance S ⟨hS, hf⟩).left) s h

lemma modulePresheaf_restrict_sum {V : Opens X}
    {F : TopCat.Presheaf (ModuleCat.{0} R) X} (h : V ≤ U)
    (s t : F.obj (op U)) : (s + t) |_ V = s |_ V + t |_ V := by
  delta TopCat.Presheaf.restrictOpen TopCat.Presheaf.restrict
  cat_disch

variable {U : Opens X} {F G : Sheaf (ModuleCat.{0} R) X} (g : F ⟶ G) (s : G.obj.obj (op U))

/-- Given a morphism of sheaves `g: F ⟶ G` and a section `s` of `G(U)`, `Under R g s` is comprised of
an open `V` and a section of `F(V)` that maps to `s |_ V` via `g`. -/
abbrev Under := StructuredArrow ⟨op U, s⟩ (Functor.whiskerRight g.hom
  (CategoryTheory.forget (ModuleCat.{0} R))).mapElements

set_option backward.isDefEq.respectTransparency false in
/- The next lemma proves that the relation `fun x y ↦ Nonempty (y ⟶ x)` on `Under R g s`
satisfies the requirements for applying Zorn's lemma -/
lemma structured_arrows_elements_sheaf_chains_bounded (c : Set (Under R g s))
    (h : IsChain (fun x y ↦ Nonempty (y ⟶ x)) c) : ∃ ub, ∀ a ∈ c, Nonempty (ub ⟶ a) := by
  let f : c → (Opens X) := fun x => x.1.right.1.unop
  obtain ⟨t, ht, _⟩ : ∃! s_1, IsGluing F.obj f (fun x => x.val.right.2) s_1 := by
    refine Sheaf.existsUnique_gluing F _ _ (fun i j ↦ ?_)
    obtain (rfl | h₁ | h₁) : i = j ∨ Nonempty (i.val ⟶ j.val) ∨ Nonempty (j.val ⟶ i.val) := by
      grind [Subtype.ext_iff, h i.property j.property]
    · rfl
    all_goals
      rw [← CategoryOfElements.map_snd h₁.some.2]
      dsimp
      rw [← Functor.map_comp_apply]
      rfl
  have le₁ : iSup f ≤ U := iSup_le <| fun j => leOfHom j.1.hom.1.unop
  have le₂ : ∀ i, i ∈ c → unop i.right.1 ≤ iSup f := fun i hi ↦ le_iSup f ⟨i, hi⟩
  use StructuredArrow.mk (CategoryOfElements.homMk _ _ (homOfLE le₁).op (eq_app_of_locally_eq ht
      (fun i ↦ leOfHom i.1.hom.1.unop) (fun i ↦ (CategoryOfElements.map_snd i.1.hom).symm)).symm :
      ⟨op U, s⟩ ⟶ (Functor.whiskerRight g.hom
      (CategoryTheory.forget (ModuleCat.{0} R))).mapElements.obj ⟨op (iSup f), t⟩)
  exact fun i hi => Nonempty.intro (StructuredArrow.homMk (CategoryOfElements.homMk _ _
    (homOfLE (le₂ i hi)).op (ht ⟨i, hi⟩)) (by cat_disch))

set_option backward.isDefEq.respectTransparency false in
/-- Given a short exact sequence of sheaves, `0 ⟶ 𝓕 ⟶ 𝓖 ⟶ 𝓗 ⟶ 0`, if `𝓕` is flasque then
`𝓖(U) ⟶ 𝓗(U)` is surjective, for any open `U`. -/
theorem epi_of_shortExact {S : ShortComplex (Sheaf (ModuleCat.{0} R) X)} (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] : Epi (S.g.1.app (op U)) := by
  refine (ModuleCat.epi_iff_surjective _).mpr (fun s ↦ ?_)
  -- We want to find a preimage of `s` by `S.g`.
  -- We apply Zorn's lemma to obtain a term `t` of `Under R S.g s` that is maximal.
  obtain ⟨t, ht⟩ := exists_maximal_of_chains_bounded
    (structured_arrows_elements_sheaf_chains_bounded R S.g s)
    (fun ⟨f⟩ ⟨g⟩ ↦ ⟨g ≫ f⟩)
  have tle : t.right.1.unop ≤ U := leOfHom t.hom.1.unop
  have tcomp : s |_ t.right.1.unop = S.g.hom.app t.right.1 t.right.2 :=
      CategoryOfElements.map_snd t.hom
  -- We get a section `t.right.2` of `S.g` defined on an open subset `t.right.1.unop` of `U`,
  -- that is sent to the restriction of `s` by `S.g`.
  have : U ≤ t.right.1.unop := by
  -- Prove that the set of definition of `t.right.2` contains `U`.
    intro x hx
    have := (isLocallySurjective_iff_epi S.g).mpr hS.epi_g
    -- We use local surjectivity to find a section `t₁` of `S.X₂` on a neighborhood `W` of `x`
    -- that maps to `s |_ W` by `S.g`.
    obtain ⟨W, Wle, ⟨t₁, ht₁⟩, hW⟩ := (isLocallySurjective_iff S.g.hom).mp this U s x hx
    --`t.right.2` and `t₁` need not agree on their overlap so we need to deal with their
    -- difference `t₂`
    let t₂ := t.right.2 |_ (t.right.1.unop ⊓ W) - t₁ |_ (t.right.1.unop ⊓ W)
    have : (S.g.hom.app (op (t.right.1.unop ⊓ W))) t₂ = 0 := by
      simp [map_restrict, ← tcomp, restrict_restrict, ht₁, t₂]
    -- Since `S` is exact and `t₂` maps to zero, we can lift it to a section `t₃` of `S.X₁`
    obtain ⟨t₃, ht₃⟩ := moduleSheaf_sections_exact_of_left_exact R hS.1 hS.2 t₂ this
    -- Using that `S.X₁` is flasque, we can lift `t₃` to a section on `W`.
    obtain ⟨t₄, (ht₄ : t₄ |_ (t.right.1.unop ⊓ W) = t₃)⟩ := (ModuleCat.epi_iff_surjective
      (S.X₁.obj.map (homOfLE inf_le_right).op)).mp inferInstance t₃
    let f : Fin 2 → Opens X := ![t.right.1.unop, W]
    let sf : (i : Fin 2) → S.X₂.obj.obj (op (f i))
    | 0 => t.right.2
    | 1 => t₁ + (S.f.hom.app (op W)) t₄
    have : sf 0 |_ (t.right.1.unop ⊓ W) = sf 1 |_ (t.right.1.unop ⊓ W) := by
      dsimp [sf, f]
      simp only [modulePresheaf_restrict_sum R, ← map_restrict, ht₄, ht₃, t₂, add_sub_cancel]
    -- We glue `t.right.2` and `t₁ + (S.f.hom.app (op W)) t₄` together to form `t₅`
    obtain ⟨t₅, ht₅, _⟩ : ∃! t₅, IsGluing S.X₂.obj f sf t₅ := by
      apply Sheaf.existsUnique_gluing
      simp only [IsCompatible, Fin.forall_fin_two]
      refine ⟨⟨rfl, this⟩, Eq.symm ?_, rfl⟩
      apply_fun (fun s ↦ restrictOpen s (W ⊓ t.right.1.unop) (le_of_eq (inf_comm _ _))) at this
      rw [restrict_restrict, restrict_restrict] at this
      exact this
    have le : iSup f ≤ U := iSup_le_iff.mpr (Fin.forall_fin_two.mpr ⟨tle, Wle⟩)
    -- We upgrade `t₅` to an object in `Under R S.g s` that is defined on `t.right.1.unop ⊔ W`.
    let t₆ : Under R S.g s :=
      StructuredArrow.mk (S := ⟨op U, s⟩)
        (T := (Functor.whiskerRight S.g.hom (CategoryTheory.forget (ModuleCat.{0} R))).mapElements)
        (Y := ⟨op (iSup f), t₅⟩) <| CategoryOfElements.homMk _ _ (homOfLE le).op (by
          refine (eq_app_of_locally_eq ht₅ (by rw [Fin.forall_fin_two]; exact ⟨tle, Wle⟩) ?_).symm
          rw [Fin.forall_fin_two]
          refine ⟨tcomp.symm, ?_⟩
          simp only [Fin.isValue, map_add, homOfLE_leOfHom, sf, f]
          have : (S.f.hom.app (op W) ≫ S.g.hom.app (op W)) = 0 := by
            rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
            rfl
          simp [← CategoryTheory.comp_apply, this, ht₁]
          rfl)
    -- We prove that `t₆` is bigger than `t` for the preorder used on `Under R S.g s`.
    have : Nonempty (t₆ ⟶ t) := Nonempty.intro (StructuredArrow.homMk (CategoryOfElements.homMk _ _
      (homOfLE (le_iSup f 0)).op (ht₅ 0)) (by cat_disch))
    exact leOfHom ((ht t₆) this).some.right.1.unop ((le_iSup f 1) hW)
  exact ⟨t.right.2 |_ U, by simp [map_restrict, ← tcomp, restrict_restrict]⟩

/-- Given a short exact sequence of sheaves, `0 ⟶ 𝓕 ⟶ 𝓖 ⟶ 𝓗 ⟶ 0`, if `𝓕` and `𝓖` are flasque,
then `𝓗` is flasque. -/
theorem of_shortExact_of_isFlasque₁₂ {S : ShortComplex (Sheaf (ModuleCat.{0} R) X)}
    (hS : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₁] [TopCat.Sheaf.IsFlasque S.X₂] : TopCat.Sheaf.IsFlasque S.X₃ where
  epi {U V} i := by
    have : Epi (S.g.1.app U ≫ S.X₃.obj.map i) := by
      rw [← S.g.hom.naturality i]
      exact CategoryTheory.epi_comp' inferInstance (epi_of_shortExact R hS)
    exact CategoryTheory.epi_of_epi (S.g.1.app U) (S.X₃.obj.map i)


end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

abbrev ringPointSection (A : SheafCategory R (TopCat.of M)) (U : Opens M) (x : M) :=
  ((pointFunctor R (TopCat.of M) x).obj A).obj.obj (op U)

def ringOpenEvaluation (U : Opens M) : SheafCategory R (TopCat.of M) ⥤ ModuleCat.{0} R :=
  TopCat.Sheaf.forget (ModuleCat.{0} R) (TopCat.of M) ⋙
    (evaluation (Opens M)ᵒᵖ (ModuleCat.{0} R)).obj (op U)

instance ringOpenEvaluation_preservesLimits (U : Opens M) :
    PreservesLimitsOfShape (Discrete M) (ringOpenEvaluation R U) := by
  dsimp only [ringOpenEvaluation]
  letI : PreservesLimitsOfShape (Discrete M)
      (TopCat.Sheaf.forget (ModuleCat.{0} R) (TopCat.of M)) := by infer_instance
  letI : PreservesLimitsOfShape (Discrete M)
      ((evaluation (Opens M)ᵒᵖ (ModuleCat.{0} R)).obj (op U)) := by infer_instance
  infer_instance

def ringGodementSectionProductIso (A : SheafCategory R (TopCat.of M)) (U : Opens M) :
    ((degreeZeroFunctor R (TopCat.of M)).obj A).obj.obj (op U) ≅
      ModuleCat.of R (∀ x : M, ringPointSection R A U x) :=
  (ringOpenEvaluation R U).mapIso (piObjIso (pointFunctor R (TopCat.of M)) A) ≪≫
    PreservesProduct.iso (ringOpenEvaluation R U)
      (fun x => (pointFunctor R (TopCat.of M) x).obj A) ≪≫
    ModuleCat.piIsoPi (fun x => ringPointSection R A U x)

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

lemma ringGodementSectionProductIso_coordinate
    (A : SheafCategory R (TopCat.of M)) (U : Opens M) (x : M) :
    (ringGodementSectionProductIso R A U).hom ≫
      ModuleCat.ofHom (LinearMap.proj x) =
      ((projection R (TopCat.of M) x).app A).hom.app (op U) := by
  simp only [ringGodementSectionProductIso, Iso.trans_hom, Category.assoc]
  rw [ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom]
  erw [piComparison_comp_π]
  simp only [Functor.mapIso_hom]
  erw [← Functor.map_comp, piObjIso_hom_comp_π]
  rfl

lemma ringGodementRestriction_surjective
    (A : SheafCategory R (TopCat.of M)) (U V : Opens M) (h : U ≤ V) :
    Function.Surjective
      (((degreeZeroFunctor R (TopCat.of M)).obj A).obj.map (homOfLE h).op) := by
  classical
  let B := (degreeZeroFunctor R (TopCat.of M)).obj A
  have hp : ∀ x : M, Function.Surjective
      (((pointFunctor R (TopCat.of M) x).obj A).obj.map (homOfLE h).op) := by
    intro x
    letI : TopCat.Sheaf.IsFlasque ((pointFunctor R (TopCat.of M) x).obj A) := by
      change TopCat.Sheaf.IsFlasque (skyscraperSheaf (X := TopCat.of M) x
        (TopCat.Presheaf.stalk A.obj x))
      exact isFlasque_skyscraperSheaf_of_hasZeroObject (X := TopCat.of M) x
        (TopCat.Presheaf.stalk A.obj x)
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  intro s
  let su := (ringGodementSectionProductIso R A U).hom s
  choose t ht using fun x => hp x (su x)
  let v := (ringGodementSectionProductIso R A V).inv t
  refine ⟨v, ?_⟩
  apply (ModuleCat.mono_iff_injective (ringGodementSectionProductIso R A U).hom).1
    inferInstance
  funext x
  have hcV := congrArg (fun f => f.hom v)
    (ringGodementSectionProductIso_coordinate R A V x)
  have hn := congrArg (fun f => f.hom v)
    (((projection R (TopCat.of M) x).app A).hom.naturality (homOfLE h).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, LinearMap.proj_apply] at hcV hn
  have hv : (ringGodementSectionProductIso R A V).hom v = t := by
    change ((ringGodementSectionProductIso R A V).inv ≫
      (ringGodementSectionProductIso R A V).hom).hom t = t
    rw [Iso.inv_hom_id]
    rfl
  have hcRU := congrArg (fun f => f.hom (B.obj.map (homOfLE h).op v))
    (ringGodementSectionProductIso_coordinate R A U x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, LinearMap.proj_apply] at hcRU
  rw [hv] at hcV
  exact hcRU.trans (hn.trans (by rw [← hcV]; exact ht x))

theorem ringGodement_isFlasque (A : SheafCategory R (TopCat.of M)) :
    TopCat.Sheaf.IsFlasque ((degreeZeroFunctor R (TopCat.of M)).obj A) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact ringGodementRestriction_surjective R A V.unop U.unop i.unop.le

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]
local instance : (nativeGlobalSections R (TopCat.of M)).IsRightAdjoint := by
  dsimp only [nativeGlobalSections]
  infer_instance
local instance : (nativeGlobalSections R (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  infer_instance

lemma nativeFlasqueGlobalSections_map_epi
    (S : ShortComplex (ModuleSheaf R (TopCat.of M))) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] : Epi ((nativeGlobalSections R (TopCat.of M)).map S.g) := by
  let e := NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of M) R
  letI : Epi ((NativeSheafCoefficients.wholeSections (TopCat.of M) R).map S.g) := by
    change Epi (S.g.hom.app (op (⊤ : Opens M)))
    exact epi_of_shortExact R hS
  have hn := e.hom.naturality S.g
  change (nativeGlobalSections R (TopCat.of M)).map S.g ≫ (e.app S.X₃).hom =
    (e.app S.X₂).hom ≫
      (NativeSheafCoefficients.wholeSections (TopCat.of M) R).map S.g at hn
  have he : (nativeGlobalSections R (TopCat.of M)).map S.g =
      (e.app S.X₂).hom ≫
        (NativeSheafCoefficients.wholeSections (TopCat.of M) R).map S.g ≫
        (e.app S.X₃).inv := by
    rw [←Category.assoc,←hn,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [he]
  infer_instance

lemma nativeFlasqueGlobalSections_shortExact
    (S : ShortComplex (ModuleSheaf R (TopCat.of M))) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] :
    (S.map (nativeGlobalSections R (TopCat.of M))).ShortExact := by
  letI : Mono S.f := hS.mono_f
  letI : Epi ((nativeGlobalSections R (TopCat.of M)).map S.g) :=
    nativeFlasqueGlobalSections_map_epi R S hS
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel (nativeGlobalSections R (TopCat.of M))
      inferInstance inferInstance)
    (by change Mono ((nativeGlobalSections R (TopCat.of M)).map S.f); infer_instance)
    (by change Epi ((nativeGlobalSections R (TopCat.of M)).map S.g); infer_instance)

end

section
variable (R : Type) [CommRing R]
open NativeGodement
variable {M : Type} [TopologicalSpace M]

lemma ringGodementQuotient_isFlasque (A : ModuleSheaf R (TopCat.of M))
    [TopCat.Sheaf.IsFlasque A] :
    TopCat.Sheaf.IsFlasque ((quotientFunctor R (TopCat.of M)).obj A) := by
  let S := augmentationQuotientEvaluatedShortComplex R (TopCat.of M) A
  letI : TopCat.Sheaf.IsFlasque S.X₁ := by
    change TopCat.Sheaf.IsFlasque A
    infer_instance
  letI : TopCat.Sheaf.IsFlasque S.X₂ := ringGodement_isFlasque R A
  exact of_shortExact_of_isFlasque₁₂ R
    (augmentationQuotientEvaluatedShortComplex_shortExact R (TopCat.of M) A)

lemma ringGodementQuotientIter_isFlasque (A : ModuleSheaf R (TopCat.of M))
    [TopCat.Sheaf.IsFlasque A] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((quotientIterFunctor R (TopCat.of M) n).obj A) := by
  induction n with
  | zero => change TopCat.Sheaf.IsFlasque A; infer_instance
  | succ n ih =>
    letI := ih
    exact ringGodementQuotient_isFlasque R
      ((quotientIterFunctor R (TopCat.of M) n).obj A)

lemma ringGodementQuotientProjection_globalSections_epi
    (A : ModuleSheaf R (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] :
    Epi ((nativeGlobalSections R (TopCat.of M)).map
      ((quotientProjection R (TopCat.of M)).app A)) := by
  letI : TopCat.Sheaf.IsFlasque
      (augmentationQuotientEvaluatedShortComplex R (TopCat.of M) A).X₁ := by
    change TopCat.Sheaf.IsFlasque A
    infer_instance
  exact (nativeFlasqueGlobalSections_shortExact R
    (augmentationQuotientEvaluatedShortComplex R (TopCat.of M) A)
    (augmentationQuotientEvaluatedShortComplex_shortExact R (TopCat.of M) A)).epi_g

end

section
variable (R : Type) [CommRing R]
open NativeGodement
variable {M : Type} [TopologicalSpace M]
local instance : (nativeGlobalSections R (TopCat.of M)).IsRightAdjoint := by
  dsimp only [nativeGlobalSections]
  infer_instance
local instance : (nativeGlobalSections R (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  infer_instance

private lemma exact_comp_epi_mono {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex C) (hS : S.Exact) {A B : C}
    (f : A ⟶ S.X₁) [Epi f] (g : S.X₃ ⟶ B) [Mono g] :
    (ShortComplex.mk (f ≫ S.f) (S.g ≫ g) (by simp [Category.assoc])).Exact := by
  let P := ShortComplex.mk (f ≫ S.f) S.g (by simp [Category.assoc])
  let a : P ⟶ S :=
    { τ₁ := f, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
      comm₁₂ := by simp [P], comm₂₃ := by simp [P] }
  haveI : Epi a.τ₁ := by change Epi f; infer_instance
  haveI : IsIso a.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  haveI : Mono a.τ₃ := by change Mono (𝟙 S.X₃); infer_instance
  have hP : P.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr hS
  let b : P ⟶ ShortComplex.mk (f ≫ S.f) (S.g ≫ g)
      (by simp [Category.assoc]) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := g,
      comm₁₂ := by simp [P], comm₂₃ := by simp [P] }
  haveI : Epi b.τ₁ := by change Epi (𝟙 A); infer_instance
  haveI : IsIso b.τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  haveI : Mono b.τ₃ := by change Mono g; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp hP

lemma nativeFlasqueGodementSections_positive_exact
    (A : ModuleSheaf R (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] (n : ℕ) :
    (nativeGodementSectionsComplex R (TopCat.of M) A).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  let Γ := nativeGlobalSections R (TopCat.of M)
  letI : Γ.PreservesZeroMorphisms := by
    change (nativeGlobalSections R (TopCat.of M)).PreservesZeroMorphisms
    infer_instance
  letI : Γ.IsRightAdjoint := by
    change (nativeGlobalSections R (TopCat.of M)).IsRightAdjoint
    infer_instance
  let B := (quotientIterFunctor R (TopCat.of M) (n+1)).obj A
  let S := augmentationQuotientEvaluatedShortComplex R (TopCat.of M) B
  letI : TopCat.Sheaf.IsFlasque B := ringGodementQuotientIter_isFlasque R A (n+1)
  letI : TopCat.Sheaf.IsFlasque S.X₁ := by
    change TopCat.Sheaf.IsFlasque B
    infer_instance
  have hS : (S.map Γ).ShortExact := nativeFlasqueGlobalSections_shortExact R S
    (augmentationQuotientEvaluatedShortComplex_shortExact R (TopCat.of M) B)
  letI : TopCat.Sheaf.IsFlasque
      ((quotientIterFunctor R (TopCat.of M) n).obj A) :=
    ringGodementQuotientIter_isFlasque R A n
  letI : Epi (Γ.map ((quotientProjection R (TopCat.of M)).app
      ((quotientIterFunctor R (TopCat.of M) n).obj A))) :=
    ringGodementQuotientProjection_globalSections_epi R _
  letI : Mono (Γ.map ((augmentation R (TopCat.of M)).app
      ((quotientIterFunctor R (TopCat.of M) (n+2)).obj A))) := by
    letI := augmentation_app_mono R (TopCat.of M)
      ((quotientIterFunctor R (TopCat.of M) (n+2)).obj A)
    infer_instance
  have he := exact_comp_epi_mono (S.map Γ) hS.exact
    (Γ.map ((quotientProjection R (TopCat.of M)).app
      ((quotientIterFunctor R (TopCat.of M) n).obj A)))
    (Γ.map ((augmentation R (TopCat.of M)).app
      ((quotientIterFunctor R (TopCat.of M) (n+2)).obj A)))
  dsimp only [HomologicalComplex.sc',shortComplexFunctor']
  simp only [nativeGodementSectionsComplex,Functor.mapHomologicalComplex_obj_d,
    resolutionFunctor_d]
  simpa [Γ,S,B,
    augmentationQuotientEvaluatedShortComplex,augmentationQuotientShortComplex,
    differential,degreeFunctor,quotientIterFunctor] using he

lemma ringFlasqueSheaf_globalSectionsAcyclic
    (A : ModuleSheaf R (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] :
    NativeGlobalSectionsAcyclic R (TopCat.of M) A := by
  intro n
  have hz : IsZero ((nativeGodementSectionsComplex R (TopCat.of M) A).homology (n+1)) :=
    (exactAt_iff_isZero_homology _ _).mp (nativeFlasqueGodementSections_positive_exact R A n)
  exact hz.of_iso (nativeGodementSectionsComputedIso R (TopCat.of M) A (n+1))

lemma nativeFlasqueSheaf_positiveDerived_isZero
    (A : ModuleSheaf R (TopCat.of M)) [TopCat.Sheaf.IsFlasque A] (n : ℕ) :
    IsZero ((nativeDerivedGlobalSections R (TopCat.of M) (n+1)).obj A) :=
  ringFlasqueSheaf_globalSectionsAcyclic R A n

end

end CodexAIGC.MixedHodge.RingFlasque

#print axioms CodexAIGC.MixedHodge.RingFlasque.epi_of_shortExact
#print axioms CodexAIGC.MixedHodge.RingFlasque.of_shortExact_of_isFlasque₁₂
#print axioms CodexAIGC.MixedHodge.RingFlasque.ringGodement_isFlasque
#print axioms CodexAIGC.MixedHodge.RingFlasque.nativeFlasqueGlobalSections_shortExact
#print axioms CodexAIGC.MixedHodge.RingFlasque.ringGodementQuotientIter_isFlasque
#print axioms CodexAIGC.MixedHodge.RingFlasque.nativeFlasqueGodementSections_positive_exact
#print axioms CodexAIGC.MixedHodge.RingFlasque.ringFlasqueSheaf_globalSectionsAcyclic
