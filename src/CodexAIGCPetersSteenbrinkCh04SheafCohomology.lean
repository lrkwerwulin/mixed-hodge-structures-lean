import CodexAIGCPetersSteenbrinkCh04TopologicalCohomology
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
    Nonempty (LocalSystemTransport A) := by sorry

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
    Function.Bijective (globalSectionsToInvariants P s) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
