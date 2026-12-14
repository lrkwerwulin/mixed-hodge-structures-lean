import CodexAIGCNativeObjectDerivedGlobalSectionsConnecting
import CodexAIGCNativeReplacementComparisonIdentity
import CodexAIGCNativeComplexFunctorExtendNaturality
import CodexAIGCNativeDerivedConeInclusionNaturality

/-!
# The fixed native injective-replacement model with an arbitrary additive target

The input category and its chosen bounded injective replacements are the
existing native sheaf model.  Only the additive functor applied to those
replacements is varied.  In particular this file does not assume a long
exact sequence, preservation of quasi-isomorphisms by ordinary direct
image, or any acyclicity conclusion.

The comparison with object right-derived functors uses the original
injective resolution and its specified extension map.  Naturality is
proved for those actual maps.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.NativeModuleSheaves.LeftExactDerivedModel

universe u v w
variable (R : Type u) [Ring R] (X : TopCat.{u})
variable {D : Type v} [Category.{w} D] [Abelian D]
variable (F : ModuleSheaf R X ⥤ D) [F.Additive]

/-- Apply the specified functor to the already constructed native
injective-replacement functor. -/
def replacementFunctor :
    CochainComplex.Plus (ModuleSheaf R X) ⥤ HomotopyCategory D (.up ℤ) :=
  nativeBoundedBelowResolutionFunctor R X ⋙ F.mapHomotopyCategory (.up ℤ)

theorem replacementFunctor_map_isIso
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) [QuasiIso f.hom] :
    IsIso ((replacementFunctor R X F).map f) := by
  letI := nativeBoundedBelowResolutionFunctor_map_isIso R X f
  change IsIso ((F.mapHomotopyCategory (.up ℤ)).map
    ((nativeBoundedBelowResolutionFunctor R X).map f))
  infer_instance

def cohomologyFunctor (n : ℤ) : CochainComplex.Plus (ModuleSheaf R X) ⥤ D :=
  replacementFunctor R X F ⋙ HomotopyCategory.homologyFunctor D (.up ℤ) n

/-- The original arbitrary-replacement comparison after applying F. -/
def replacementIso (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (a : K.obj ⟶ J) [QuasiIso a] :
    (replacementFunctor R X F).obj K ≅
      (F.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj J) :=
  (F.mapHomotopyCategory (.up ℤ)).mapIso (nativeReplacementHomotopyIso R X K J a)

theorem replacementIso_self (K : CochainComplex.Plus (ModuleSheaf R X)) :
    replacementIso R X F K (nativePlusInjectiveComplex R X K)
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K)) =
      Iso.refl _ := by
  unfold replacementIso
  rw [nativeReplacementHomotopyIso_self]
  change (F.mapHomotopyCategory (.up ℤ)).mapIso
      (Iso.refl (nativePlusInjectiveHomotopyObj R X K)) =
    Iso.refl ((F.mapHomotopyCategory (.up ℤ)).obj
      (nativePlusInjectiveHomotopyObj R X K))
  exact (F.mapHomotopyCategory (.up ℤ)).mapIso_refl _

@[reassoc] theorem replacementIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (J₁ J₂ : CochainComplex (ModuleSheaf R X) ℤ) [J₁.IsKInjective] [J₂.IsKInjective]
    (a₁ : K.obj ⟶ J₁) (a₂ : L.obj ⟶ J₂) [QuasiIso a₁] [QuasiIso a₂]
    (g : J₁ ⟶ J₂) (square : f.hom ≫ a₂ = a₁ ≫ g) :
    (replacementFunctor R X F).map f ≫ (replacementIso R X F L J₂ a₂).hom =
      (replacementIso R X F K J₁ a₁).hom ≫
        (F.mapHomotopyCategory (.up ℤ)).map
          ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map g) := by
  have h := congrArg (F.mapHomotopyCategory (.up ℤ)).map
    (nativeReplacementHomotopyIso_naturality R X f J₁ J₂ a₁ a₂ g square)
  dsimp only [replacementFunctor, replacementIso, Functor.comp_map, Functor.comp_obj,
    Functor.mapIso_hom, nativeBoundedBelowResolutionFunctor]
  simpa only [Functor.map_comp] using h

def complexReplacementIso (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (a : K.obj ⟶ J) [QuasiIso a] :
    (replacementFunctor R X F).obj K ≅
      (HomotopyCategory.quotient D (.up ℤ)).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj J) :=
  replacementIso R X F K J a ≪≫ (F.mapHomotopyCategoryFactors (.up ℤ)).app J

@[reassoc] theorem complexReplacementIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (J₁ J₂ : CochainComplex (ModuleSheaf R X) ℤ) [J₁.IsKInjective] [J₂.IsKInjective]
    (a₁ : K.obj ⟶ J₁) (a₂ : L.obj ⟶ J₂) [QuasiIso a₁] [QuasiIso a₂]
    (g : J₁ ⟶ J₂) (square : f.hom ≫ a₂ = a₁ ≫ g) :
    (replacementFunctor R X F).map f ≫
        (complexReplacementIso R X F L J₂ a₂).hom =
      (complexReplacementIso R X F K J₁ a₁).hom ≫
        (HomotopyCategory.quotient D (.up ℤ)).map
          ((F.mapHomologicalComplex (.up ℤ)).map g) := by
  have h := replacementIso_naturality R X F f J₁ J₂ a₁ a₂ g square
  have hn := (F.mapHomotopyCategoryFactors (.up ℤ)).hom.naturality g
  simp only [Functor.comp_map] at hn
  have h₁ := congrArg (fun t => t ≫
    ((F.mapHomotopyCategoryFactors (.up ℤ)).app J₂).hom) h
  have h₂ := congrArg (fun t => (replacementIso R X F K J₁ a₁).hom ≫ t) hn
  simp only [Category.assoc] at h₁ h₂
  convert h₁.trans h₂ using 1
  all_goals try simp only [complexReplacementIso, Iso.trans_hom, Category.assoc]
  all_goals rfl

def homologyReplacementIso (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (a : K.obj ⟶ J) [QuasiIso a] (n : ℤ) :
    (cohomologyFunctor R X F n).obj K ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj J).homology n :=
  (HomotopyCategory.homologyFunctor D (.up ℤ) n).mapIso
      (complexReplacementIso R X F K J a) ≪≫
    (HomotopyCategory.homologyFunctorFactors D (.up ℤ) n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj J)

@[reassoc] theorem homologyReplacementIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (J₁ J₂ : CochainComplex (ModuleSheaf R X) ℤ) [J₁.IsKInjective] [J₂.IsKInjective]
    (a₁ : K.obj ⟶ J₁) (a₂ : L.obj ⟶ J₂) [QuasiIso a₁] [QuasiIso a₂]
    (g : J₁ ⟶ J₂) (square : f.hom ≫ a₂ = a₁ ≫ g) (n : ℤ) :
    (cohomologyFunctor R X F n).map f ≫
        (homologyReplacementIso R X F L J₂ a₂ n).hom =
      (homologyReplacementIso R X F K J₁ a₁ n).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map g) n := by
  let H := HomotopyCategory.homologyFunctor D (.up ℤ) n
  have h := congrArg H.map
    (complexReplacementIso_naturality R X F f J₁ J₂ a₁ a₂ g square)
  simp only [Functor.map_comp] at h
  have hf := (HomotopyCategory.homologyFunctorFactors D (.up ℤ) n).hom.naturality
    ((F.mapHomologicalComplex (.up ℤ)).map g)
  simp only [Functor.comp_map] at hf
  have h₁ := congrArg (fun t => t ≫
    (HomotopyCategory.homologyFunctorFactors D (.up ℤ) n).hom.app _) h
  have h₂ := congrArg (fun t => H.map
    (complexReplacementIso R X F K J₁ a₁).hom ≫ t) hf
  simp only [Category.assoc] at h₁ h₂
  convert h₁.trans h₂ using 1
  all_goals try simp only [homologyReplacementIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  all_goals rfl

/-- The actual degree-zero sheaf complex computes the independently
defined object right derived functor. -/
def objectIso (A : ModuleSheaf R X) (n : ℕ) :
    (cohomologyFunctor R X F (n : ℤ)).obj
        (nativeSheafObjectAsBoundedComplex R X A) ≅
      (F.rightDerived n).obj A :=
  homologyReplacementIso R X F (nativeSheafObjectAsBoundedComplex R X A)
      (nativeInjectiveResolutionExtendedComplex R X A)
      (nativeInjectiveResolutionExtendedι R X A) (n : ℤ) ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℤ) (n : ℤ)).mapIso
      (nativeFunctorMapComplexExtendIso F (nativeInjectiveResolution R X A).cocomplex
        ComplexShape.embeddingUpNat) ≪≫
    (((F.mapHomologicalComplex (.up ℕ)).obj
      (nativeInjectiveResolution R X A).cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (show (n : ℤ) = (n : ℤ) from rfl)) ≪≫
    ((nativeInjectiveResolution R X A).isoRightDerivedObj F n).symm

@[reassoc] theorem objectIso_naturality {A B : ModuleSheaf R X}
    (f : A ⟶ B) (n : ℕ) :
    (cohomologyFunctor R X F (n : ℤ)).map (nativeSheafObjectAsBoundedComplexMap R X f) ≫
        (objectIso R X F B n).hom =
      (objectIso R X F A n).hom ≫ (F.rightDerived n).map f := by
  let I := nativeInjectiveResolution R X A
  let J := nativeInjectiveResolution R X B
  let d := InjectiveResolution.desc f J I
  let H := HomologicalComplex.homologyFunctor D (.up ℤ) (n : ℤ)
  let B' (Y : ModuleSheaf R X) := H.mapIso
    (nativeFunctorMapComplexExtendIso F (nativeInjectiveResolution R X Y).cocomplex
      ComplexShape.embeddingUpNat)
  let E (Y : ModuleSheaf R X) :=
    ((F.mapHomologicalComplex (.up ℕ)).obj
      (nativeInjectiveResolution R X Y).cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (show (n : ℤ) = (n : ℤ) from rfl)
  let C (Y : ModuleSheaf R X) := ((nativeInjectiveResolution R X Y).isoRightDerivedObj F n).symm
  let A' (Y : ModuleSheaf R X) := homologyReplacementIso R X F
    (nativeSheafObjectAsBoundedComplex R X Y)
    (nativeInjectiveResolutionExtendedComplex R X Y)
    (nativeInjectiveResolutionExtendedι R X Y) (n : ℤ)
  have h₁ := homologyReplacementIso_naturality R X F
    (nativeSheafObjectAsBoundedComplexMap R X f)
    (nativeInjectiveResolutionExtendedComplex R X A)
    (nativeInjectiveResolutionExtendedComplex R X B)
    (nativeInjectiveResolutionExtendedι R X A) (nativeInjectiveResolutionExtendedι R X B)
    (nativeObjectResolutionExtendedMap R X f)
    (nativeObjectResolutionExtendedMap_square R X f) (n : ℤ)
  have h₂ := congrArg H.map
    (nativeFunctorMapComplexExtendIso_naturality F ComplexShape.embeddingUpNat d)
  have h₃ := HomologicalComplex.extendHomologyIso_hom_naturality
    ((F.mapHomologicalComplex (.up ℕ)).map d) ComplexShape.embeddingUpNat
    (show (n : ℤ) = (n : ℤ) from rfl)
  have h₄ := (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J d
    (InjectiveResolution.desc_commutes_zero f J I) F n).symm
  simp only [Functor.map_comp] at h₂
  simp only [Functor.comp_map] at h₄
  have q₁ := congrArg (fun t => t ≫ (B' B).hom ≫ (E B).hom ≫ (C B).hom) h₁
  have q₂ := congrArg (fun t => (A' A).hom ≫ t ≫ (E B).hom ≫ (C B).hom) h₂
  have q₃ := congrArg (fun t => (A' A).hom ≫ (B' A).hom ≫ t ≫ (C B).hom) h₃
  have q₄ := congrArg (fun t => (A' A).hom ≫ (B' A).hom ≫ (E A).hom ≫ t) h₄
  simp only [Category.assoc] at q₁ q₂ q₃ q₄
  convert ((q₁.trans q₂).trans q₃).trans q₄ using 1
  all_goals try simp only [objectIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeModuleSheaves.LeftExactDerivedModel
