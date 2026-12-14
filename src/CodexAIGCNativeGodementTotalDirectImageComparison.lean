import CodexAIGCNativeGodementDirectImageComparison
import CodexAIGCNativeGodementIntegerTotal
import CodexAIGCNativeGodementCanonicalTotalAugmentation
import CodexAIGCExtendToFunctorMapCoherence20261130
import CodexAIGCNativeRestrictionGodementAugmentationComponents

/-!
# Direct-image comparison for the existing total Godement complex

The natural-degree comparison from DirectImageComparison is extended by
zero using the existing extension/functor comparison. For a complex K on S,
the component in total degree n is the actual coproduct descendant whose
(i,j)-summand, i+j=n, is the extended Godement comparison followed by the
direct image of the existing total inclusion.

This gives the canonical direction Gtot_T(f_* K) ⟶ f_* Gtot_S(K) for an
arbitrary continuous map f. The construction uses the existing signed
totalResolutionFunctor, including its actual differentials. It requires
neither a boundedness hypothesis nor preservation of infinite coproducts
by direct image. It supplies a comparison map, without an isomorphism or
quasi-isomorphism assertion.

Candidate proofs of the total differential relation, naturality,
augmentation square and identity/composition laws are inserted in
dependency order. They still require successful compiler and axiom checks
before this candidate replaces the original source. Uniqueness below is normalized on every
actual total summand, rather than only on the augmentation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
attribute [local instance] Classical.propDecidable

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison
open CodexAIGC.MixedHodge.NativeModuleSheaves CodexAIGC.MixedHodge.NativeSheafCoefficients

variable (R : Type) [CommRing R]

/-- Extend the previously specified comparison to the existing integer
Godement resolution, using the actual extension/functor isomorphism. -/
def integerResolutionMap {S T : TopCat} (f : S ⟶ T) (A : SheafCategory R S) :
    (integerResolutionFunctor R T).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ⟶
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj
      ((integerResolutionFunctor R S).obj A) :=
  CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) f)
    ((resolutionFunctor R S).obj A) ComplexShape.embeddingUpNat
      (resolutionMap R f A)

/-- The integer comparison retains the actual old component in every
natural degree, with the prescribed zero-extension identifications. -/
theorem integerResolutionMap_f {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) (n : ℕ) :
    (integerResolutionMap R f A).f (ComplexShape.embeddingUpNat.f n) =
      (((resolutionFunctor R T).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)).extendXIso
          ComplexShape.embeddingUpNat (i := n) rfl).hom ≫
        (resolutionMap R f A).f n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((resolutionFunctor R S).obj A).extendXIso
            ComplexShape.embeddingUpNat (i := n) rfl).inv :=
  CodexAIGC.ExtendToFunctorMap.map_f (TopCat.Sheaf.pushforward (ModuleCat R) f)
    ((resolutionFunctor R S).obj A) ComplexShape.embeddingUpNat
      (resolutionMap R f A) n

/- BEGIN INTEGRATED HELPERS: integer extension, summand formula and augmentation coordinate -/
/-- Naturality survives the actual extension/functor comparison. -/
@[reassoc]
theorem integerResolutionMap_naturality {S T : TopCat} (f : S ⟶ T)
    {A B : SheafCategory R S} (u : A ⟶ B) :
    (integerResolutionFunctor R T).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u) ≫
      integerResolutionMap R f B =
    integerResolutionMap R f A ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
        ((integerResolutionFunctor R S).map u) := by
  change extendMap ((resolutionFunctor R T).map
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).map u))
        ComplexShape.embeddingUpNat ≫
      CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) f)
        ((resolutionFunctor R S).obj B) ComplexShape.embeddingUpNat
        (resolutionMap R f B) =
    CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) f)
      ((resolutionFunctor R S).obj A) ComplexShape.embeddingUpNat
      (resolutionMap R f A) ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
        (extendMap ((resolutionFunctor R S).map u) ComplexShape.embeddingUpNat)
  rw [CodexAIGC.ExtendToFunctorMap.map_precomp,
    CodexAIGC.ExtendToFunctorMap.map_postcomp, resolutionMap_naturality]

@[simp]
theorem integerResolutionMap_id (S : TopCat) (A : SheafCategory R S) :
    integerResolutionMap R (𝟙 S) A = 𝟙 ((integerResolutionFunctor R S).obj A) := by
  unfold integerResolutionMap
  rw [resolutionMap_id]
  exact CodexAIGC.ExtendToFunctorMap.map_identity ComplexShape.embeddingUpNat
    ((resolutionFunctor R S).obj A)

theorem integerResolutionMap_comp {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (A : SheafCategory R S) :
    integerResolutionMap R (f ≫ g) A =
      integerResolutionMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℤ)).map
          (integerResolutionMap R f A) := by
  unfold integerResolutionMap
  rw [resolutionMap_comp]
  exact CodexAIGC.ExtendToFunctorMap.map_cross_comp ComplexShape.embeddingUpNat
    (TopCat.Sheaf.pushforward (ModuleCat R) f)
    (TopCat.Sheaf.pushforward (ModuleCat R) g)
    ((resolutionFunctor R S).obj A)
    ((resolutionFunctor R T).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A))
    ((resolutionFunctor R U).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).obj A))
    (resolutionMap R g ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A))
    (resolutionMap R f A)

/-- Normalize the old total functor map on an actual bicomplex summand. -/
@[reassoc]
theorem totalResolutionMap_inclusion {X : TopCat}
    {K L : CochainComplex (SheafCategory R X) ℤ} (u : K ⟶ L)
    (i j n : ℤ) (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    ((integerBicomplexFunctor R X).obj K).ιTotal (.up ℤ) i j n hij ≫
        ((totalResolutionFunctor R X).map u).f n =
      ((integerResolutionFunctor R X).map (u.f i)).f j ≫
        ((integerBicomplexFunctor R X).obj L).ιTotal (.up ℤ) i j n hij :=
  HomologicalComplex₂.ιTotal_map
    ((integerBicomplexFunctor R X).obj K) ((integerBicomplexFunctor R X).obj L)
    ((integerBicomplexFunctor R X).map u) (.up ℤ) i j n hij

/-- The existing total-single collapse coordinate turns the extended
augmentation into the original degree-zero augmentation. -/
@[reassoc]
theorem integerAugmentation_zero_coordinate (X : TopCat) (A : SheafCategory R X) :
    (nativeGodementIntegerSingleZeroNatIso R X).inv.app A ≫
        ((integerResolutionAugmentation R X).app A).f 0 =
      (augmentation R X).app A ≫
        (((resolutionFunctor R X).obj A).extendXIso ComplexShape.embeddingUpNat (i := 0)
          (show ComplexShape.embeddingUpNat.f (0 : ℕ) = (0 : ℤ) from rfl)).inv := by
  change (singleObjXSelf (.up ℤ) 0 A).inv ≫
      (extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl).inv.f 0 ≫
      (extendMap (resolutionAugmentation R X A) ComplexShape.embeddingUpNat).f 0 = _
  rw [extendSingleIso_inv_f,
    extendMap_f _ _ (show ComplexShape.embeddingUpNat.f (0 : ℕ) = (0 : ℤ) from rfl)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, resolutionAugmentation_f_zero]
  simp [singleObjXSelf, singleObjXIsoOfEq]

/-- The spatial comparison has the required strict square with the
actual integer augmentation in its nonzero source degree. -/
@[reassoc]
theorem integerResolutionMap_zero_augmentation {S T : TopCat} (f : S ⟶ T)
    (A : SheafCategory R S) :
    ((nativeGodementIntegerSingleZeroNatIso R T).inv.app
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≫
        ((integerResolutionAugmentation R T).app
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A)).f 0) ≫
      (integerResolutionMap R f A).f 0 =
    (TopCat.Sheaf.pushforward (ModuleCat R) f).map
      ((nativeGodementIntegerSingleZeroNatIso R S).inv.app A ≫
        ((integerResolutionAugmentation R S).app A).f 0) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  let eT := ((resolutionFunctor R T).obj (P.obj A)).extendXIso
    ComplexShape.embeddingUpNat (i := 0)
    (show ComplexShape.embeddingUpNat.f (0 : ℕ) = (0 : ℤ) from rfl)
  let eS := ((resolutionFunctor R S).obj A).extendXIso
    ComplexShape.embeddingUpNat (i := 0)
    (show ComplexShape.embeddingUpNat.f (0 : ℕ) = (0 : ℤ) from rfl)
  have hT :
      (nativeGodementIntegerSingleZeroNatIso R T).inv.app (P.obj A) ≫
          ((integerResolutionAugmentation R T).app (P.obj A)).f 0 =
        (augmentation R T).app (P.obj A) ≫ eT.inv :=
    integerAugmentation_zero_coordinate R T (P.obj A)
  have hS :
      (nativeGodementIntegerSingleZeroNatIso R S).inv.app A ≫
          ((integerResolutionAugmentation R S).app A).f 0 =
        (augmentation R S).app A ≫ eS.inv :=
    integerAugmentation_zero_coordinate R S A
  have hm : (integerResolutionMap R f A).f (0 : ℤ) =
      eT.hom ≫ (resolutionMap R f A).f (0 : ℕ) ≫ P.map eS.inv :=
    integerResolutionMap_f R f A 0
  have ha : (augmentation R T).app (P.obj A) ≫
      (resolutionMap R f A).f (0 : ℕ) = P.map ((augmentation R S).app A) :=
    (congrArg (fun v => (augmentation R T).app (P.obj A) ≫ v)
      (resolutionMap_f_zero R f A)).trans (degreeZeroMap_augmentation R f A)
  calc
    ((nativeGodementIntegerSingleZeroNatIso R T).inv.app (P.obj A) ≫
        ((integerResolutionAugmentation R T).app (P.obj A)).f 0) ≫
        (integerResolutionMap R f A).f 0 =
        ((augmentation R T).app (P.obj A) ≫ eT.inv) ≫
          (integerResolutionMap R f A).f 0 :=
      congrArg (fun v => v ≫ (integerResolutionMap R f A).f 0) hT
    _ = ((augmentation R T).app (P.obj A) ≫ eT.inv) ≫
          (eT.hom ≫ (resolutionMap R f A).f 0 ≫ P.map eS.inv) :=
      congrArg (fun v => ((augmentation R T).app (P.obj A) ≫ eT.inv) ≫ v) hm
    _ = ((augmentation R T).app (P.obj A) ≫ (resolutionMap R f A).f 0) ≫
          P.map eS.inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = P.map ((augmentation R S).app A) ≫ P.map eS.inv :=
      congrArg (fun v => v ≫ P.map eS.inv) ha
    _ = P.map ((augmentation R S).app A ≫ eS.inv) :=
      (P.map_comp _ _).symm
    _ = P.map ((nativeGodementIntegerSingleZeroNatIso R S).inv.app A ≫
          ((integerResolutionAugmentation R S).app A).f 0) :=
      congrArg (fun v => P.map v) hS.symm

/- END INTEGRATED HELPERS: integer extension, summand formula and augmentation coordinate -/

/-- The actual coproduct descendant in total degree n. Each summand is
fixed by the integer Godement comparison and the native total inclusion. -/
def totalDegreeMap {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) (n : ℤ) :
    ((totalResolutionFunctor R T).obj
      (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).X n ⟶
    (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
      (((totalResolutionFunctor R S).obj K).X n) :=
  ((integerBicomplexFunctor R T).obj
    (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).totalDesc
      (fun i j hij => (integerResolutionMap R f (K.X i)).f j ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i j n hij))

/-- The defining normalization is imposed on every summand of the
existing signed total complex. -/
@[reassoc]
theorem totalDegreeMap_inclusion {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) (i j n : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    ((integerBicomplexFunctor R T).obj
      (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).ιTotal
        (.up ℤ) i j n hij ≫ totalDegreeMap R f K n =
      (integerResolutionMap R f (K.X i)).f j ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i j n hij) :=
  HomologicalComplex₂.ι_totalDesc _ _ i j hij

theorem totalDegreeMap_unique {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) (n : ℤ)
    (u : ((totalResolutionFunctor R T).obj
      (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).X n ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
        (((totalResolutionFunctor R S).obj K).X n))
    (hu : ∀ (i j : ℤ) (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n),
      ((integerBicomplexFunctor R T).obj
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).ιTotal
          (.up ℤ) i j n hij ≫ u =
        (integerResolutionMap R f (K.X i)).f j ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f).map
            (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i j n hij)) :
    u = totalDegreeMap R f K n := by
  apply HomologicalComplex₂.total.hom_ext (.up ℤ)
  intro i j hij
  exact (hu i j hij).trans (totalDegreeMap_inclusion R f K i j n hij).symm

/- BEGIN INTEGRATED HELPERS: the actual signed differential -/
/-- The signed total differential commutes with the prescribed maps.
Horizontal terms use naturality of the integer resolution; vertical
terms use its chain-map equation. -/
theorem totalDegreeMap_comm_proved {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) (n m : ℤ)
    (hnm : (ComplexShape.up ℤ).Rel n m) :
    totalDegreeMap R f K n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((totalResolutionFunctor R S).obj K).d n m) =
      ((totalResolutionFunctor R T).obj
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).d n m ≫
          totalDegreeMap R f K m := by
  obtain rfl : m = n + 1 := by simpa only [ComplexShape.up_Rel] using hnm.symm
  apply HomologicalComplex₂.total.hom_ext (.up ℤ)
  intro i j hij
  have hij₁ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i+1,j) = n+1 := by
    change i+1+j = n+1
    change i+j = n at hij
    omega
  have hij₂ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j+1) = n+1 := by
    change i+(j+1) = n+1
    change i+j = n at hij
    omega
  rw [← Category.assoc, totalDegreeMap_inclusion, Category.assoc, ← Functor.map_comp]
  simp only [totalResolutionFunctor, Functor.comp_obj, HomologicalComplex₂.totalFunctor_obj,
    HomologicalComplex₂.total_d, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  erw [HomologicalComplex₂.d₁_eq ((integerBicomplexFunctor R S).obj K) _
      (show (ComplexShape.up ℤ).Rel i (i+1) by simp) j _ hij₁,
    HomologicalComplex₂.d₂_eq ((integerBicomplexFunctor R S).obj K) _ i
      (show (ComplexShape.up ℤ).Rel j (j+1) by simp) _ hij₂,
    HomologicalComplex₂.d₁_eq ((integerBicomplexFunctor R T).obj
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)) _
      (show (ComplexShape.up ℤ).Rel i (i+1) by simp) j _ hij₁,
    HomologicalComplex₂.d₂_eq ((integerBicomplexFunctor R T).obj
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)) _ i
      (show (ComplexShape.up ℤ).Rel j (j+1) by simp) _ hij₂]
  simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp,
    Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc, totalDegreeMap_inclusion]
  have hh := congrArg (fun a => a.f j)
    (integerResolutionMap_naturality R f (K.d i (i+1)))
  simp only [comp_f, Functor.mapHomologicalComplex_map_f] at hh
  have hv := (integerResolutionMap R f (K.X i)).comm j (j+1)
  change ((integerResolutionFunctor R T).map
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (K.d i (i+1)))).f j ≫
      (integerResolutionMap R f (K.X (i+1))).f j =
    (integerResolutionMap R f (K.X i)).f j ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map
        (((integerResolutionFunctor R S).map (K.d i (i+1))).f j) at hh
  change (integerResolutionMap R f (K.X i)).f j ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map
        (((integerResolutionFunctor R S).obj (K.X i)).d j (j+1)) =
    ((integerResolutionFunctor R T).obj
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (K.X i))).d j (j+1) ≫
      (integerResolutionMap R f (K.X i)).f (j+1) at hv
  congr 1
  · change (ComplexShape.up ℤ).ε₁ (.up ℤ) (.up ℤ) (i,j) •
        ((integerResolutionMap R f (K.X i)).f j ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f).map
            (((integerResolutionFunctor R S).map (K.d i (i+1))).f j)) ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f).map
            (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) (i+1) j (n+1) hij₁) =
      (ComplexShape.up ℤ).ε₁ (.up ℤ) (.up ℤ) (i,j) •
        ((integerResolutionFunctor R T).map
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (K.d i (i+1)))).f j ≫
          (integerResolutionMap R f (K.X (i+1))).f j ≫
            (TopCat.Sheaf.pushforward (ModuleCat R) f).map
              (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) (i+1) j (n+1) hij₁)
    simpa only [Linear.units_smul_comp, Category.assoc] using congrArg
      (fun z => ((ComplexShape.up ℤ).ε₁ (.up ℤ) (.up ℤ) (i,j) • z) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) (i+1) j (n+1) hij₁))
      hh.symm
  · change (ComplexShape.up ℤ).ε₂ (.up ℤ) (.up ℤ) (i,j) •
        ((integerResolutionMap R f (K.X i)).f j ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f).map
            (((integerResolutionFunctor R S).obj (K.X i)).d j (j+1))) ≫
          (TopCat.Sheaf.pushforward (ModuleCat R) f).map
            (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i (j+1) (n+1) hij₂) =
      (ComplexShape.up ℤ).ε₂ (.up ℤ) (.up ℤ) (i,j) •
        ((integerResolutionFunctor R T).obj
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (K.X i))).d j (j+1) ≫
          (integerResolutionMap R f (K.X i)).f (j+1) ≫
            (TopCat.Sheaf.pushforward (ModuleCat R) f).map
              (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i (j+1) (n+1) hij₂)
    simpa only [Linear.units_smul_comp, Category.assoc] using congrArg
      (fun z => ((ComplexShape.up ℤ).ε₂ (.up ℤ) (.up ℤ) (i,j) • z) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i (j+1) (n+1) hij₂)) hv

/- END INTEGRATED HELPERS: the actual signed differential -/

/-- The actual signed differential commutes with the specified total
components. This includes the horizontal naturality of the old comparison. -/
theorem totalDegreeMap_comm {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) (n m : ℤ)
    (hnm : (ComplexShape.up ℤ).Rel n m) :
    totalDegreeMap R f K n ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((totalResolutionFunctor R S).obj K).d n m) =
      ((totalResolutionFunctor R T).obj
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).d n m ≫
          totalDegreeMap R f K m := by
  exact totalDegreeMap_comm_proved R f K n m hnm

/-- The cross-space map between the existing total Godement complexes. -/
def totalMap {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) :
    (totalResolutionFunctor R T).obj
      (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K) ⟶
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj
      ((totalResolutionFunctor R S).obj K) where
  f n := totalDegreeMap R f K n
  comm' n m hnm := totalDegreeMap_comm R f K n m hnm

@[simp]
theorem totalMap_f {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) (n : ℤ) :
    (totalMap R f K).f n = totalDegreeMap R f K n := rfl

/-- Every summand of the chain map is the prescribed old Godement
component followed by the direct image of the actual total inclusion. -/
@[reassoc]
theorem totalMap_inclusion {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) (i j n : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    ((integerBicomplexFunctor R T).obj
      (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)).ιTotal
        (.up ℤ) i j n hij ≫ (totalMap R f K).f n =
      (integerResolutionMap R f (K.X i)).f j ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i j n hij) :=
  totalDegreeMap_inclusion R f K i j n hij

/- BEGIN INTEGRATED HELPERS: total-map naturality -/
/-- Naturality of the prescribed total map, proved at every summand. -/
@[reassoc]
theorem totalMap_naturality_proved {S T : TopCat} (f : S ⟶ T)
    {K L : CochainComplex (SheafCategory R S) ℤ} (u : K ⟶ L) :
    (totalResolutionFunctor R T).map
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map u) ≫
      totalMap R f L =
    totalMap R f K ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
        ((totalResolutionFunctor R S).map u) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (.up ℤ)
  intro i j hij
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  let uP := (P.mapHomologicalComplex (.up ℤ)).map u
  let tK := ((integerBicomplexFunctor R T).obj
    ((P.mapHomologicalComplex (.up ℤ)).obj K)).ιTotal (.up ℤ) i j n hij
  let tL := ((integerBicomplexFunctor R T).obj
    ((P.mapHomologicalComplex (.up ℤ)).obj L)).ιTotal (.up ℤ) i j n hij
  let sK := ((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) i j n hij
  let sL := ((integerBicomplexFunctor R S).obj L).ιTotal (.up ℤ) i j n hij
  let a := ((integerResolutionFunctor R T).map (P.map (u.f i))).f j
  let b := ((integerResolutionFunctor R S).map (u.f i)).f j
  let dK := (integerResolutionMap R f (K.X i)).f j
  let dL := (integerResolutionMap R f (L.X i)).f j
  let v := ((totalResolutionFunctor R S).map u).f n
  change tK ≫ ((totalResolutionFunctor R T).map uP).f n ≫
      (totalMap R f L).f n =
    tK ≫ (totalMap R f K).f n ≫ P.map v
  have hT : tK ≫ ((totalResolutionFunctor R T).map uP).f n = a ≫ tL :=
    totalResolutionMap_inclusion R uP i j n hij
  have hS : sK ≫ v = b ≫ sL :=
    totalResolutionMap_inclusion R u i j n hij
  have hK : tK ≫ (totalMap R f K).f n = dK ≫ P.map sK :=
    totalMap_inclusion R f K i j n hij
  have hL : tL ≫ (totalMap R f L).f n = dL ≫ P.map sL :=
    totalMap_inclusion R f L i j n hij
  have hn : a ≫ dL = dK ≫ P.map b :=
    congrArg (fun z => z.f j) (integerResolutionMap_naturality R f (u.f i))
  calc
    tK ≫ ((totalResolutionFunctor R T).map uP).f n ≫ (totalMap R f L).f n =
        a ≫ tL ≫ (totalMap R f L).f n := by
      simpa only [Category.assoc] using
        congrArg (fun z => z ≫ (totalMap R f L).f n) hT
    _ = a ≫ dL ≫ P.map sL := congrArg (fun z => a ≫ z) hL
    _ = dK ≫ P.map b ≫ P.map sL := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ P.map sL) hn
    _ = dK ≫ P.map sK ≫ P.map v := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun z => dK ≫ P.map z) hS.symm
    _ = tK ≫ (totalMap R f K).f n ≫ P.map v := by
      simpa only [Category.assoc] using
        congrArg (fun z => z ≫ P.map v) hK.symm

/- END INTEGRATED HELPERS: total-map naturality -/

/-- Naturality of the fixed total comparison in the original complex. -/
@[reassoc]
theorem totalMap_naturality {S T : TopCat} (f : S ⟶ T)
    {K L : CochainComplex (SheafCategory R S) ℤ} (u : K ⟶ L) :
    (totalResolutionFunctor R T).map
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map u) ≫
      totalMap R f L =
    totalMap R f K ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
        ((totalResolutionFunctor R S).map u) := by
  exact totalMap_naturality_proved R f u

/-- The resulting transformation uses the existing totalResolutionFunctor
on both spaces and the existing degreewise direct-image functor. -/
def totalComparison {S T : TopCat} (f : S ⟶ T) :
    (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ) ⋙
        totalResolutionFunctor R T ⟶
      totalResolutionFunctor R S ⋙
        (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ) where
  app K := totalMap R f K
  naturality K L u := totalMap_naturality R f u

/- BEGIN INTEGRATED HELPERS: canonical total augmentation -/
/-- The prescribed total comparison commutes with the canonical total
augmentation, including its genuine single-column collapse. -/
@[reassoc]
theorem totalMap_augmentation_proved {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) :
    (nativeGodementTotalAugmentation R T).app
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K) ≫
      totalMap R f K =
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
      ((nativeGodementTotalAugmentation R S).app K) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [comp_f, Functor.mapHomologicalComplex_map_f]
  rw [nativeGodementTotalAugmentation_degree T R,
    nativeGodementTotalAugmentation_degree S R]
  simp only [Category.assoc, Functor.map_comp]
  rw [totalMap_inclusion]
  have h := congrArg
    (fun v => v ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map
      (((integerBicomplexFunctor R S).obj K).ιTotal (.up ℤ) n 0 n (by simp)))
    (integerResolutionMap_zero_augmentation R f (K.X n))
  dsimp only [Functor.id_obj, Functor.mapHomologicalComplex_obj_X,
    totalResolutionFunctor, Functor.comp_obj, HomologicalComplex₂.totalFunctor_obj] at h ⊢
  simpa only [Functor.map_comp, Category.assoc] using h

/- END INTEGRATED HELPERS: canonical total augmentation -/

/-- Compatibility with the previously constructed canonical total
augmentation, including its actual single-column collapse isomorphism. -/
@[reassoc]
theorem totalMap_augmentation {S T : TopCat} (f : S ⟶ T)
    (K : CochainComplex (SheafCategory R S) ℤ) :
    (nativeGodementTotalAugmentation R T).app
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K) ≫
      totalMap R f K =
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
      ((nativeGodementTotalAugmentation R S).app K) := by
  exact totalMap_augmentation_proved R f K

/- BEGIN INTEGRATED HELPERS: strict identity and composition -/
/-- Strict identity follows from the integer normalization on each
coproduct generator, not from a homotopy uniqueness assertion. -/
theorem totalMap_id_proved (S : TopCat)
    (K : CochainComplex (SheafCategory R S) ℤ) :
    totalMap R (𝟙 S) K = 𝟙 ((totalResolutionFunctor R S).obj K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (.up ℤ)
  intro i j hij
  rw [totalMap_inclusion, integerResolutionMap_id]
  simp only [id_f, Category.id_comp, Category.comp_id] <;> rfl

/-- Strict composition is the composite integer comparison on each
actual total generator. Direct image need not preserve infinite sums. -/
theorem totalMap_comp_proved {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (K : CochainComplex (SheafCategory R S) ℤ) :
    totalMap R (f ≫ g) K =
      totalMap R g
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K) ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℤ)).map
        (totalMap R f K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (.up ℤ)
  intro i j hij
  simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc]
  erw [totalMap_inclusion R (f ≫ g) K i j n hij,
    totalMap_inclusion_assoc R g
      (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K)
      i j n hij,
    ← Functor.map_comp, totalMap_inclusion R f K i j n hij,
    Functor.map_comp, integerResolutionMap_comp]
  simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc] <;> rfl

/- END INTEGRATED HELPERS: strict identity and composition -/

/-- Identity normalization for the prescribed total comparison. -/
@[simp]
theorem totalMap_id (S : TopCat) (K : CochainComplex (SheafCategory R S) ℤ) :
    totalMap R (𝟙 S) K = 𝟙 ((totalResolutionFunctor R S).obj K) := by
  exact totalMap_id_proved R S K

/-- Composition for the prescribed total comparison. The statement uses
the literal degreewise pushforwards, as does the old resolution comparison. -/
theorem totalMap_comp {S T U : TopCat} (f : S ⟶ T) (g : T ⟶ U)
    (K : CochainComplex (SheafCategory R S) ℤ) :
    totalMap R (f ≫ g) K =
      totalMap R g
        (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K) ≫
      ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℤ)).map
        (totalMap R f K) := by
  exact totalMap_comp_proved R f g K

end CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison
