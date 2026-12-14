import CodexAIGCNativeLeftExactDerivedModel20261130
import CodexAIGCNativeObjectDerivedTriangleSecondMap

/-!
# The needed segment of the actual object right-derived long exact sequence

This uses the existing mapping cone of the fixed native injective
replacement map.  The actual source short exact sequence supplies a
quasi-isomorphism from its source cone to the quotient.  The comparison
square for the cone inclusion identifies the second homology arrow with
the specified right-derived image of the original quotient map.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CodexAIGC.MixedHodge.NativeModuleSheaves.LeftExactDerivedModel

universe u v w
variable (R : Type u) [Ring R] (X : TopCat.{u})
variable {D : Type v} [Category.{w} D] [Abelian D]
variable (F : ModuleSheaf R X ⥤ D) [F.Additive]

def replacementTriangle {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    Triangle (HomotopyCategory D (.up ℤ)) :=
  (F.mapHomotopyCategory (.up ℤ)).mapTriangle.obj
    (CochainComplex.mappingCone.triangleh (nativeReplacementChainMap R X f))

theorem replacementTriangle_distinguished
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    replacementTriangle R X F f ∈ distTriang (HomotopyCategory D (.up ℤ)) :=
  (F.mapHomotopyCategory (.up ℤ)).map_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished (nativeReplacementChainMap R X f))

def coneIso {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (replacementFunctor R X F).obj (nativeBoundedMappingCone R X f) ≅
      (replacementTriangle R X F f).obj₃ :=
  replacementIso R X F (nativeBoundedMappingCone R X f)
    (nativeReplacementCone R X f) (nativeReplacementConeArrow R X f)

/-- The fixed source cone inclusion becomes the actual second triangle
arrow under the fixed comparison. -/
@[reassoc] theorem coneInr_square
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (replacementFunctor R X F).map (nativeBoundedMappingConeInr R X f) ≫
        (coneIso R X F f).hom = (replacementTriangle R X F f).mor₂ := by
  let j := CochainComplex.mappingCone.inr (nativeReplacementChainMap R X f)
  have hs : (nativeBoundedMappingConeInr R X f).hom ≫
      nativeReplacementConeArrow R X f =
    nativeComplexInjectiveReplacementι R X L.obj (nativePlusLowerBound R X L) ≫ j :=
    CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂
      (nativeReplacementChainMap_homotopy R X f)
  have h := replacementIso_naturality R X F (nativeBoundedMappingConeInr R X f)
    (nativePlusInjectiveComplex R X L) (nativeReplacementCone R X f)
    (nativeComplexInjectiveReplacementι R X L.obj (nativePlusLowerBound R X L))
    (nativeReplacementConeArrow R X f) j hs
  rw [replacementIso_self] at h
  change (replacementFunctor R X F).map (nativeBoundedMappingConeInr R X f) ≫
      (replacementIso R X F (nativeBoundedMappingCone R X f)
        (nativeReplacementCone R X f) (nativeReplacementConeArrow R X f)).hom =
    (F.mapHomotopyCategory (.up ℤ)).map
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map j)
  simpa only [Iso.refl_hom, Category.id_comp] using h

def objectTriangleFirstIso (S : ShortComplex (ModuleSheaf R X)) (n : ℕ) :
    (HomotopyCategory.homologyFunctor D (.up ℤ) (n : ℤ)).obj
        (replacementTriangle R X F (nativeObjectSESFirstMap R X S)).obj₁ ≅
      (F.rightDerived n).obj S.X₁ :=
  objectIso R X F S.X₁ n

def objectTriangleSecondIso (S : ShortComplex (ModuleSheaf R X)) (n : ℕ) :
    (HomotopyCategory.homologyFunctor D (.up ℤ) (n : ℤ)).obj
        (replacementTriangle R X F (nativeObjectSESFirstMap R X S)).obj₂ ≅
      (F.rightDerived n).obj S.X₂ :=
  objectIso R X F S.X₂ n

def objectTriangleThirdIso (S : ShortComplex (ModuleSheaf R X))
    (hS : S.ShortExact) (n : ℕ) :
    (HomotopyCategory.homologyFunctor D (.up ℤ) (n : ℤ)).obj
        (replacementTriangle R X F (nativeObjectSESFirstMap R X S)).obj₃ ≅
      (F.rightDerived n).obj S.X₃ := by
  let a := nativeObjectSESConeProjection R X S
  letI : QuasiIso a.hom := nativeObjectSESConeProjection_quasiIso R X S hS
  letI := replacementFunctor_map_isIso R X F a
  letI : IsIso ((cohomologyFunctor R X F (n : ℤ)).map a) :=
    inferInstanceAs (IsIso ((HomotopyCategory.homologyFunctor D (.up ℤ) (n : ℤ)).map
      ((replacementFunctor R X F).map a)))
  exact ((HomotopyCategory.homologyFunctor D (.up ℤ) (n : ℤ)).mapIso
      (coneIso R X F (nativeObjectSESFirstMap R X S))).symm ≪≫
    asIso ((cohomologyFunctor R X F (n : ℤ)).map a) ≪≫ objectIso R X F S.X₃ n

@[reassoc] theorem objectTriangleSecondMap_square
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (HomotopyCategory.homologyFunctor D (.up ℤ) (n : ℤ)).map
        (replacementTriangle R X F (nativeObjectSESFirstMap R X S)).mor₂ ≫
        (objectTriangleThirdIso R X F S hS n).hom =
      (objectTriangleSecondIso R X F S n).hom ≫ (F.rightDerived n).map S.g := by
  let f := nativeObjectSESFirstMap R X S
  let H := HomotopyCategory.homologyFunctor D (.up ℤ) (n : ℤ)
  let P := cohomologyFunctor R X F (n : ℤ)
  let c := H.mapIso (coneIso R X F f)
  let a := P.map (nativeObjectSESConeProjection R X S)
  let b := H.map (replacementTriangle R X F f).mor₂
  have hc : P.map (nativeBoundedMappingConeInr R X f) ≫ c.hom = b := by
    convert congrArg H.map (coneInr_square R X F f) using 1
    all_goals try simp only [Functor.map_comp]
    all_goals rfl
  have hp : P.map (nativeBoundedMappingConeInr R X f) ≫ a =
      P.map (nativeSheafObjectAsBoundedComplexMap R X S.g) := by
    rw [← P.map_comp, nativeObjectSESConeInrProjection]
  change b ≫ (c.inv ≫ a ≫ (objectIso R X F S.X₃ n).hom) =
    (objectIso R X F S.X₂ n).hom ≫ _
  rw [← hc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, hp]
  exact objectIso_naturality R X F S.g n

def objectConnecting (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n+1)).obj S.X₁ :=
  (objectTriangleThirdIso R X F S hS n).inv ≫
    (HomotopyCategory.homologyFunctor D (.up ℤ) 0).homologySequenceδ
      (replacementTriangle R X F (nativeObjectSESFirstMap R X S))
      (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega) ≫
    (objectTriangleFirstIso R X F S (n+1)).hom

@[reassoc] theorem objectConnecting_square
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (objectTriangleThirdIso R X F S hS n).hom ≫ objectConnecting R X F S hS n =
      (HomotopyCategory.homologyFunctor D (.up ℤ) 0).homologySequenceδ
        (replacementTriangle R X F (nativeObjectSESFirstMap R X S))
        (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega) ≫
        (objectTriangleFirstIso R X F S (n+1)).hom := by
  simp only [objectConnecting, Iso.hom_inv_id_assoc]

theorem object_g_connecting (S : ShortComplex (ModuleSheaf R X))
    (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).map S.g ≫ objectConnecting R X F S hS n = 0 := by
  let T := replacementTriangle R X F (nativeObjectSESFirstMap R X S)
  let H := HomotopyCategory.homologyFunctor D (.up ℤ) 0
  have hT := replacementTriangle_distinguished R X F (nativeObjectSESFirstMap R X S)
  apply (cancel_epi (objectTriangleSecondIso R X F S n).hom).mp
  rw [← Category.assoc, ← objectTriangleSecondMap_square R X F S hS n]
  rw [Category.assoc, objectConnecting_square R X F S hS n]
  convert congrArg (fun a => a ≫ (objectTriangleFirstIso R X F S (n+1)).hom)
    (H.comp_homologySequenceδ T hT (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega)) using 1
  all_goals try simp only [Category.assoc, comp_zero, zero_comp]
  all_goals rfl

/-- Exactness of this specific segment is derived from the fixed
distinguished triangle and its proved actual quotient-map square. -/
theorem object_exact_after_g (S : ShortComplex (ModuleSheaf R X))
    (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk ((F.rightDerived n).map S.g) (objectConnecting R X F S hS n)
      (object_g_connecting R X F S hS n)).Exact := by
  let T := replacementTriangle R X F (nativeObjectSESFirstMap R X S)
  let H := HomotopyCategory.homologyFunctor D (.up ℤ) 0
  have hT := replacementTriangle_distinguished R X F (nativeObjectSESFirstMap R X S)
  refine ShortComplex.exact_of_iso ?_
    (H.homologySequence_exact₃ T hT (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega))
  exact ShortComplex.isoMk
    (objectTriangleSecondIso R X F S n)
    (objectTriangleThirdIso R X F S hS n)
    (objectTriangleFirstIso R X F S (n+1))
    (objectTriangleSecondMap_square R X F S hS n).symm
    (objectConnecting_square R X F S hS n)

end CodexAIGC.MixedHodge.NativeModuleSheaves.LeftExactDerivedModel
