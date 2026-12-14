import CodexAIGCEvaluationHomologyNaturality
import CodexAIGCNativeDerivedReplacementHomotopyNaturality
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCKInjectiveLift

/-! The edge to sections of the cohomology sheaf, computed using any
K-injective model. The representative maps need commute up to homotopy. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.DerivedEvaluationHomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] (T : TopCat)

local instance : HasDerivedCategory (ModuleSheaf R T) :=
  HasDerivedCategory.standard (ModuleSheaf R T)

abbrev V := evaluationSheafFunctor R T ⊤
private abbrev K := (V R T).mapHomologicalComplex (.up ℤ)
private abbrev G := (nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)
private abbrev H (n : ℤ) := hypercohomologyComparisonFunctor T R n

local instance : (wholeSections T R).PreservesZeroMorphisms := by
  letI : (nativeGlobalSections R T).Additive := by
    unfold nativeGlobalSections
    exact Functor.additive_of_preserves_binary_products _
  exact Functor.preservesZeroMorphisms_of_iso (globalSectionsWholeIso T R)

private def ΓIso : G R T ≅ K R T :=
  NatIso.mapHomologicalComplex (globalSectionsWholeIso T R) (.up ℤ)

def computedIso (A : CochainComplex.Plus (ModuleSheaf R T)) (I : Complex R T)
    [I.IsKInjective] (a : A.obj ⟶ I) [QuasiIso a] (n : ℤ) :
    (H R T n).obj A ≅ ((K R T).obj I).homology n :=
  nativeHypercohomologyAnyReplacementIso R T A I a n ≪≫
    (homologyFunctor (ModuleCat R) (.up ℤ) n).mapIso ((ΓIso R T).app I)

private theorem computedIso_square {A B : CochainComplex.Plus (ModuleSheaf R T)}
    (f : A ⟶ B) (I J : Complex R T) [I.IsKInjective] [J.IsKInjective]
    (a : A.obj ⟶ I) (b : B.obj ⟶ J) [QuasiIso a] [QuasiIso b]
    (g : I ⟶ J) (h : Homotopy (f.hom ≫ b) (a ≫ g)) (n : ℤ) :
    (H R T n).map f ≫ (computedIso R T B J b n).hom =
      (computedIso R T A I a n).hom ≫ homologyMap ((K R T).map g) n := by
  let P := HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n
  let γ := HomotopyCategory.homologyFunctorFactors (ModuleCat R) (.up ℤ) n
  let E := homologyFunctor (ModuleCat R) (.up ℤ) n
  let s := nativeComplexDerivedGlobalSectionsAnyReplacementIso R T A I a
  let t := nativeComplexDerivedGlobalSectionsAnyReplacementIso R T B J b
  let γJ := γ.hom.app ((G R T).obj J)
  let γI := γ.hom.app ((G R T).obj I)
  let δJ := E.map ((ΓIso R T).hom.app J)
  let δI := E.map ((ΓIso R T).hom.app I)
  have h₁ := congrArg P.map
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso_homotopy_naturality
      R T f I J a b g h)
  simp only [Functor.map_comp] at h₁
  have h₂ := γ.hom.naturality ((G R T).map g)
  simp only [Functor.comp_map] at h₂
  have h₃ := congrArg E.map ((ΓIso R T).hom.naturality g)
  simp only [Functor.map_comp] at h₃
  have q₁ := congrArg (fun m => m ≫ γJ ≫ δJ) h₁
  have q₂ := congrArg (fun m => P.map s.hom ≫ m ≫ δJ) h₂
  have q₃ := congrArg (fun m => P.map s.hom ≫ γI ≫ m) h₃
  simp only [Category.assoc] at q₁ q₂ q₃
  change (H R T n).map f ≫ ((P.map t.hom ≫ γJ) ≫ δJ) =
    ((P.map s.hom ≫ γI) ≫ δI) ≫ E.map ((K R T).map g)
  simp only [Category.assoc]
  exact (q₁.trans q₂).trans q₃

def edge (A : CochainComplex.Plus (ModuleSheaf R T)) (I : Complex R T)
    [I.IsKInjective] (a : A.obj ⟶ I) [QuasiIso a] (n : ℤ) :
    (H R T n).obj A ⟶ (V R T).obj (A.obj.homology n) :=
  (computedIso R T A I a n).hom ≫ evaluationHomologyComparison R T ⊤ I n ≫
    (V R T).map (inv (homologyMap a n))

theorem edge_square {A B : CochainComplex.Plus (ModuleSheaf R T)}
    (f : A ⟶ B) (I J : Complex R T) [I.IsKInjective] [J.IsKInjective]
    (a : A.obj ⟶ I) (b : B.obj ⟶ J) [QuasiIso a] [QuasiIso b]
    (g : I ⟶ J) (h : Homotopy (f.hom ≫ b) (a ≫ g)) (n : ℤ) :
    (H R T n).map f ≫ edge R T B J b n =
      edge R T A I a n ≫ (V R T).map (homologyMap f.hom n) := by
  let F := V R T
  have hh := h.homologyMap_eq n
  simp only [homologyMap_comp] at hh
  have hinv : homologyMap g n ≫ inv (homologyMap b n) =
      inv (homologyMap a n) ≫ homologyMap f.hom n := by
    apply (cancel_mono (homologyMap b n)).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      hh, IsIso.inv_hom_id_assoc]
  unfold edge
  rw [← Category.assoc, ← Category.assoc, computedIso_square R T f I J a b g h n]
  simp only [Category.assoc]
  have hm : homologyMap ((K R T).map g) n ≫ evaluationHomologyComparison R T ⊤ J n =
      evaluationHomologyComparison R T ⊤ I n ≫ F.map (homologyMap g n) :=
    EvaluationHomologyNaturality.homology R T ⊤ g n
  rw [reassoc_of% hm, ← F.map_comp, hinv, F.map_comp]

theorem isIso_of_previous_term_zero
    (A : CochainComplex.Plus (ModuleSheaf R T)) (I : Complex R T)
    [I.IsKInjective] (a : A.obj ⟶ I) [QuasiIso a] (n : ℤ)
    (h : IsZero (I.X (n-1))) :
    IsIso (edge R T A I a n) := by
  letI := EvaluationHomologyNaturality.isIso_of_previous_term_zero R T ⊤ I n h
  unfold edge
  infer_instance

theorem edge_independent (A : CochainComplex.Plus (ModuleSheaf R T))
    (I J : Complex R T) [I.IsKInjective] [J.IsKInjective]
    (a : A.obj ⟶ I) (b : A.obj ⟶ J) [QuasiIso a] [QuasiIso b] (n : ℤ) :
    edge R T A J b n = edge R T A I a n := by
  obtain ⟨g,⟨h⟩⟩ := KInjectiveLift.exists_lift a b
  have h' : Homotopy ((𝟙 A : A ⟶ A).hom ≫ b) (a ≫ g) := by simpa using h.symm
  have sq := edge_square R T (𝟙 A) I J a b g h' n
  simpa only [Functor.map_id, Category.id_comp, ObjectProperty.FullSubcategory.id_hom,
    homologyMap_id, CategoryTheory.Functor.map_id, Category.comp_id] using sq

end CodexAIGC.DerivedEvaluationHomology

#print axioms CodexAIGC.DerivedEvaluationHomology.edge_square
#print axioms CodexAIGC.DerivedEvaluationHomology.isIso_of_previous_term_zero
#print axioms CodexAIGC.DerivedEvaluationHomology.edge_independent
