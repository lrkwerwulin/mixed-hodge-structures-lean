import CodexAIGCModuleEtaleCovering
import CodexAIGCModuleEtaleSectionChart
import CodexAIGCModuleEtaleTransport
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomologyCore
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso

/-! Actual sheaf cohomology, constant-module sheaves, and path transport on
locally constant sheaves. Transport is tied to germs of local sections, so an
unrelated representation cannot be substituted for the sheaf's monodromy. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients

def sheafInDegreeZero (R : Type) [CommRing R] {T : TopCat} (A : ModuleSheaf R T) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨(HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).obj A,
    ⟨0, inferInstance⟩⟩

def sheafCohomology (R : Type) [CommRing R] {T : TopCat}
    (A : ModuleSheaf R T) (k : ℤ) : ModuleCat R :=
  hypercohomology R T (sheafInDegreeZero R A) k

def sheafCohomologyMap (R : Type) [CommRing R] {T : TopCat}
    {A B : ModuleSheaf R T} (u : A ⟶ B) (k : ℤ) :
    sheafCohomology R A k ⟶ sheafCohomology R B k :=
  (hypercohomologyComparisonFunctor T R k).map
    ⟨(HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).map u⟩

theorem sheafCohomology_zero_iso (R : Type) [CommRing R] {T : TopCat}
    (A : ModuleSheaf R T) :
    Nonempty (sheafCohomology R A 0 ≅ A.obj.obj (op ⊤)) := by
  let e : nativeSheafObjectAsBoundedComplex R T A ≅ sheafInDegreeZero R A :=
    ObjectProperty.isoMk _
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl)
  let F := (CochainComplex.Plus.quasiIso (ModuleSheaf R T)).Q ⋙
    nativeHypercohomologyFunctor R T 0
  exact ⟨(F.mapIso e).symm ≪≫ nativeObjectComplexDerivedGlobalSectionsIso R T A 0 ≪≫
    (nativeDerivedGlobalSectionsZeroIso R T).app A ≪≫ (globalSectionsWholeIso T R).app A⟩

def constantModuleSheaf (R : Type) [CommRing R] (T : TopCat) (M : ModuleCat R) :
    ModuleSheaf R T :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj M

def constantModuleSectionUnit (R : Type) [CommRing R] (T : TopCat) (M : ModuleCat R) :
    (Functor.const (Opens T)ᵒᵖ).obj M ⟶ (constantModuleSheaf R T M).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) (ModuleCat R)).unit.app _

theorem exists_constantMapOfGlobal (R : Type) [CommRing R] {T : TopCat}
    (M : ModuleCat R) (A : ModuleSheaf R T) (u : M ⟶ A.obj.obj (op ⊤)) :
    ∃! v : constantModuleSheaf R T M ⟶ A,
      ∀ (V : Opens T) (a : M),
        (v.hom.app (op V)).hom
          (((constantModuleSectionUnit R T M).app (op V)).hom a) =
        (A.obj.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom (u a) := by
  let v : (Functor.const (Opens T)ᵒᵖ).obj M ⟶ A.obj := {
    app := fun V => u ≫ A.obj.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op
    naturality := by
      intro V W f
      change 𝟙 M ≫ (u ≫ A.obj.map _) = (u ≫ A.obj.map _) ≫ A.obj.map f
      rw [Category.id_comp, Category.assoc, ← A.obj.map_comp]
      congr 1 }
  let E := (sheafificationAdjunction (Opens.grothendieckTopology T)
    (ModuleCat R)).homEquiv ((Functor.const (Opens T)ᵒᵖ).obj M) A
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V a
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) a
  · intro g hg
    apply E.injective
    rw [E.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact hg V.unop a

def constantMapOfGlobal (R : Type) [CommRing R] {T : TopCat}
    (M : ModuleCat R) (A : ModuleSheaf R T) (u : M ⟶ A.obj.obj (op ⊤)) :=
  Classical.choose (exists_constantMapOfGlobal R M A u)

def openToSpace {T : TopCat} (V : Opens T) : TopCat.of V ⟶ T :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

/-- Locally constant means actual local isomorphisms with constant sheaves. -/
def IsLocallyConstantRational {T : TopCat} (A : ModuleSheaf ℚ T) : Prop :=
  ∀ x : T, ∃ V : Opens T, x ∈ V ∧ ∃ M : ModuleCat ℚ,
    Nonempty ((TopCat.Sheaf.pullback (ModuleCat ℚ) (openToSpace V)).obj A ≅
      constantModuleSheaf ℚ (TopCat.of V) M)

structure LocalSystemTransport {T : TopCat} (A : ModuleSheaf ℚ T) where
  along : ∀ {x y : T} (_g : Path x y), moduleSheafStalk ℚ A x ≅ moduleSheafStalk ℚ A y
  identity : ∀ x, along (Path.refl x) = Iso.refl _
  composition : ∀ {x y z : T} (g : Path x y) (h : Path y z),
    along (g.trans h) = along g ≪≫ along h
  homotopy : ∀ {x y : T} (g h : Path x y), Path.Homotopic g h → along g=along h
  sections : ∀ (V : Opens T) (a : A.obj.obj (op V)) {x y : T}
    (hx : x ∈ V) (hy : y ∈ V) (g : Path x y),
    (∀ t, g t ∈ V) →
      (along g).hom ((TopCat.Presheaf.germ A.obj V x hx).hom a) =
        (TopCat.Presheaf.germ A.obj V y hy).hom a

theorem exists_localSystemTransport {T : TopCat}
    (A : ModuleSheaf ℚ T) (h : IsLocallyConstantRational A) :
    Nonempty (LocalSystemTransport A) := by
  let F : TopCat.Presheaf (ModuleCat ℚ) T := A.obj
  have hc : IsCoveringMap (TopCat.Presheaf.EtaleSpace.base (F := F)) := by
    apply CodexAIGC.ModuleEtaleSpace.isCoveringMap_of_sections
    intro x
    obtain ⟨V, hx, M, ⟨e⟩⟩ := h x
    obtain ⟨s, hs⟩ := CodexAIGC.ModuleEtaleSpace.exists_section_chart A V M e
    refine ⟨V, hx, M, fun a => s a, ?_⟩
    intro y hy
    letI := hs y hy
    exact ConcreteCategory.bijective_of_isIso (s ≫ TopCat.Presheaf.germ A.obj V y hy)
  exact ⟨{
    along := fun g => CodexAIGC.ModuleEtaleSpace.transportIso F hc g
    identity := CodexAIGC.ModuleEtaleSpace.transportIso_refl F hc
    composition := CodexAIGC.ModuleEtaleSpace.transportIso_trans F hc
    homotopy := CodexAIGC.ModuleEtaleSpace.transportIso_homotopic F hc
    sections := fun _ a {_ _} hx hy g hg =>
      CodexAIGC.ModuleEtaleSpace.transportIso_germ F hc a hx hy g hg }⟩

def localSystemTransport {T : TopCat}
    (A : ModuleSheaf ℚ T) (h : IsLocallyConstantRational A) :=
  Classical.choice (exists_localSystemTransport A h)

def monodromyInvariants {T : TopCat} {A : ModuleSheaf ℚ T}
    (P : LocalSystemTransport A) (s : T) : Submodule ℚ (moduleSheafStalk ℚ A s) where
  carrier := {v | ∀ g : Path s s, (P.along g).hom v=v}
  zero_mem' := by intro g; exact map_zero (P.along g).hom.hom
  add_mem' := by
    intro a b ha hb g
    rw [map_add, ha g, hb g]
  smul_mem' := by
    intro r a ha g
    rw [map_smul, ha g]

def globalSectionsToInvariants {T : TopCat} {A : ModuleSheaf ℚ T}
    (P : LocalSystemTransport A) (s : T) :
    A.obj.obj (op ⊤) →ₗ[ℚ] monodromyInvariants P s where
  toFun a := ⟨(TopCat.Presheaf.germ A.obj ⊤ s (by simp)).hom a, by
    intro g
    exact P.sections ⊤ a (by simp) (by simp) g (by simp)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add _ a b
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul _ r a

theorem globalSectionsToInvariants_bijective {T : TopCat}
    [PathConnectedSpace T] [LocPathConnectedSpace T]
    {A : ModuleSheaf ℚ T} (h : IsLocallyConstantRational A)
    (P : LocalSystemTransport A) (s : T) :
    Function.Bijective (globalSectionsToInvariants P s) := by
  classical
  clear h
  let F : TopCat.Sheaf (ModuleCat ℚ) T := A
  let B : TopCat.Presheaf (ModuleCat ℚ) T := F.presheaf
  let γ (x : T) : Path s x := (PathConnectedSpace.joined s x).somePath
  constructor
  · intro a b hab
    have hs : B.Γgerm s a = B.Γgerm s b := congrArg Subtype.val hab
    apply TopCat.Presheaf.section_ext F
    intro x hx
    exact (P.sections ⊤ a (by simp) hx (γ x) (by simp)).symm.trans
      ((congrArg (fun u => (P.along (γ x)).hom u) hs).trans
        (P.sections ⊤ b (by simp) hx (γ x) (by simp)))
  · intro v
    have hloop (g : Path s s) : (P.along g).hom v.val = v.val := v.property g
    have hpath {x : T} (g h : Path s x) : (P.along g).hom v.val = (P.along h).hom v.val := by
      apply (ModuleCat.mono_iff_injective (P.along h.symm).hom).mp inferInstance
      have comp (p : Path s x) :
          (P.along (p.trans h.symm)).hom v.val =
            (P.along h.symm).hom ((P.along p).hom v.val) := by
        rw [P.composition]
        rfl
      rw [← comp g, ← comp h, hloop, hloop]
    let u (x : T) : moduleSheafStalk ℚ A x := (P.along (γ x)).hom v.val
    have htransport {x y : T} (g : Path x y) : u y = (P.along g).hom (u x) := by
      change (P.along (γ y)).hom v.val = (P.along g).hom ((P.along (γ x)).hom v.val)
      rw [hpath (γ y) ((γ x).trans g), P.composition]
      rfl
    have hlocal (x : T) : ∃ (W : Opens T) (_ : x ∈ W) (a : A.obj.obj (op W)),
        ∀ y (hy : y ∈ W), B.germ W y hy a = u y := by
      obtain ⟨O, hxO, a, ha⟩ := B.exists_germ_eq (u x)
      obtain ⟨W, ⟨hopen, hxW, hconn⟩, hWO⟩ :=
        (isOpen_isPathConnected_basis x).mem_iff.mp (O.isOpen.mem_nhds hxO)
      let W' : Opens T := ⟨W, hopen⟩
      let i : W' ⟶ O := homOfLE hWO
      refine ⟨W', hxW, A.obj.map i.op a, ?_⟩
      intro y hy
      obtain ⟨g, hg⟩ := hconn.joinedIn x hxW y hy
      rw [B.germ_res_apply i y hy]
      exact (P.sections O a hxO (hWO hy) g (fun t => hWO (hg t))).symm.trans
        ((congrArg (fun v => (P.along g).hom v) ha).trans (htransport g).symm)
    choose W hW a ha using hlocal
    let i (x : T) : W x ⟶ ⊤ := homOfLE le_top
    have hcover : (⊤ : Opens T) ≤ iSup W := by
      intro x _
      exact Opens.mem_iSup.mpr ⟨x, hW x⟩
    have hcompat : TopCat.Presheaf.IsCompatible A.obj W a := by
      intro x y
      apply TopCat.Presheaf.section_ext F
      intro z hz
      change B.germ _ z hz (A.obj.map (homOfLE inf_le_left).op (a x)) =
        B.germ _ z hz (A.obj.map (homOfLE inf_le_right).op (a y))
      rw [B.germ_res_apply, B.germ_res_apply, ha, ha]
    obtain ⟨b, hb, _⟩ := F.existsUnique_gluing' W ⊤ i hcover a hcompat
    refine ⟨b, Subtype.ext ?_⟩
    change B.germ ⊤ s (by simp) b = v.val
    calc
      _ = B.germ (W s) s (hW s) (B.map (i s).op b) :=
        (B.germ_res_apply (i s) s (hW s) b).symm
      _ = B.germ (W s) s (hW s) (a s) :=
        congrArg (fun c => B.germ (W s) s (hW s) c) (hb s)
      _ = u s := ha s s (hW s)
      _ = v.val := hloop (γ s)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
