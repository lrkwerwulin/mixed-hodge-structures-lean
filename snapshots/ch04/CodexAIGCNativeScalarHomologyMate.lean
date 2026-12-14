import CodexAIGCComplexAdjunction
import CodexAIGCComplexCohomologyFunctor
import CodexAIGCFlatComparisonExtension

/-! Homology commutes with the actual complex scalar adjoint. This
identifies the adjoint after taking homology with the homology of the
degreewise adjoint through the canonical exact-functor comparisons. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.NativeScalarHomologyMate

open MixedHodge MixedHodge.Comparison

universe u₁ u₂ u₃ v₁ v₂ v₃

local instance compose_preservesHomology {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Abelian A] [Category.{v₂} B] [Abelian B] [Category.{v₃} C] [Abelian C]
    (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro T hT
  exact (hT.map F).map G

private theorem leftData_ext {A : Type u₁} [Category.{v₁} A] [HasZeroMorphisms A]
    {T : ShortComplex A} (P Q : T.LeftHomologyData)
    (hK : P.K = Q.K) (hH : P.H = Q.H) (hi : HEq P.i Q.i) (hπ : HEq P.π Q.π) : P = Q := by
  rcases P with ⟨K₁, H₁, i₁, π₁, w₁, l₁, v₁, c₁⟩
  rcases Q with ⟨K₂, H₂, i₂, π₂, w₂, l₂, v₂, c₂⟩
  dsimp only at hK hH hi hπ
  cases hK
  cases hH
  cases hi
  cases hπ
  have hl : l₁ = l₂ := Subsingleton.elim _ _
  cases hl
  have hc : c₁ = c₂ := Subsingleton.elim _ _
  cases hc
  rfl

private theorem shortComparison_comp {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Abelian A] [Category.{v₂} B] [Abelian B] [Category.{v₃} C] [Abelian C]
    (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] (T : ShortComplex A) :
    ((T.map F).mapHomologyIso G).hom ≫ G.map (T.mapHomologyIso F).hom =
      (T.mapHomologyIso (F ⋙ G)).hom := by
  let h := T.homologyData.left
  rw [(h.map F).mapHomologyIso_eq G, h.mapHomologyIso_eq F, h.mapHomologyIso_eq (F ⋙ G)]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  have hd : (h.map F).map G = h.map (F ⋙ G) := by
    apply leftData_ext <;> rfl
  have hc := congrArg (fun t => ((h.map F).map G).homologyIso.hom ≫ G.map t)
    (Iso.inv_hom_id_assoc (h.map F).homologyIso (F.map h.homologyIso.inv))
  have hh : ((h.map F).map G).homologyIso.hom =
      (h.map (F ⋙ G)).homologyIso.hom := by
    congr 2
  have ht := congrArg (fun t => t ≫ G.map (F.map h.homologyIso.inv)) hh
  simp only [Functor.map_comp] at hc
  exact hc.trans ht

private theorem shortComparison_id_inv {A : Type u₁} [Category.{v₁} A] [Abelian A]
    (T : ShortComplex A) : (T.mapHomologyIso (𝟭 A)).inv = 𝟙 T.homology := by
  let h := T.homologyData.left
  let e : T.homology ≅ T.homology := T.mapHomologyIso (𝟭 A)
  have he : e.hom = 𝟙 T.homology := by
    change (T.mapHomologyIso (𝟭 A)).hom = 𝟙 _
    rw [h.mapHomologyIso_eq (𝟭 A)]
    have hd : h.map (𝟭 A) = h := by
      apply leftData_ext <;> rfl
    have hh : (h.map (𝟭 A)).homologyIso.hom = h.homologyIso.hom := by congr 2
    change (h.map (𝟭 A)).homologyIso.hom ≫ h.homologyIso.inv = 𝟙 _
    rw [hh, Iso.hom_inv_id]
  have h_cancel := e.inv_hom_id
  rw [he, Category.comp_id] at h_cancel
  exact h_cancel

section Coefficients

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat)
variable {ι : Type} (c : ComplexShape ι)

private abbrev E := ModuleCat.extendScalars.{0,0,0} f
private abbrev U := ModuleCat.restrictScalars.{0,0,0} f

local instance : (U f).PreservesHomology :=
  ((Functor.exact_tfae (U f)).out 3 2).mp
    (show PreservesFiniteLimits (U f) ∧ PreservesFiniteColimits (U f) from
      ⟨inferInstance, inferInstance⟩)

private def counitMap (D : HomologicalComplex (ModuleCat S) c) :
    ((E f).mapHomologicalComplex c).obj (((U f).mapHomologicalComplex c).obj D) ⟶ D :=
  ((ModuleCat.extendRestrictScalarsAdj f).counit.mapHomologicalComplex c).app D

private theorem counit_homology (D : HomologicalComplex (ModuleCat S) c) (n : ι) :
    letI := extendScalars_preservesHomology f hf
    homologyMap (counitMap f c D) n =
      (mappedCohomologyIso (E f) (((U f).mapHomologicalComplex c).obj D) n).hom ≫
      (E f).map (mappedCohomologyIso (U f) D n).hom ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app (D.homology n) := by
  letI := extendScalars_preservesHomology f hf
  let T := D.sc n
  let ε := (ModuleCat.extendRestrictScalarsAdj f).counit
  letI : (ModuleCat.restrictScalars.{0,0,0} f ⋙
      ModuleCat.extendScalars.{0,0,0} f).PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro A hA
    exact (hA.map (U f)).map (E f)
  let a := (T.mapHomologyIso (U f ⋙ E f)).hom
  let b := ε.app T.homology
  let d := (T.mapHomologyIso (𝟭 (ModuleCat S))).inv
  have hd : d = 𝟙 T.homology := shortComparison_id_inv (A := ModuleCat S) T
  have h : homologyMap (counitMap f c D) n = a ≫ b ≫ d :=
    ShortComplex.homologyMap_mapNatTrans T ε
  have hd' : a ≫ b ≫ d = a ≫ b := calc
    _ = a ≫ b ≫ 𝟙 T.homology := congrArg (fun k => a ≫ b ≫ k) hd
    _ = a ≫ b := congrArg (a ≫ ·) (Category.comp_id b)
  have hcomp := shortComparison_comp (U f) (E f) T
  refine h.trans (hd'.trans ?_)
  exact (congrArg (· ≫ b) hcomp.symm).trans (Category.assoc _ _ _)

theorem adjoint {C : HomologicalComplex (ModuleCat R) c}
    {D : HomologicalComplex (ModuleCat S) c}
    (g : C ⟶ ((U f).mapHomologicalComplex c).obj D) (n : ι) :
    letI := extendScalars_preservesHomology f hf
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
        (homologyMap g n ≫ (mappedCohomologyIso (U f) D n).hom) =
      (mappedCohomologyIso (E f) C n).inv ≫
        homologyMap (complexAdjoint (ModuleCat.extendRestrictScalarsAdj f) c g) n := by
  letI := extendScalars_preservesHomology f hf
  let a := ModuleCat.extendRestrictScalarsAdj f
  have hc : complexAdjoint a c g =
      ((E f).mapHomologicalComplex c).map g ≫ counitMap f c D := by
    apply HomologicalComplex.hom_ext
    intro i
    change (a.homEquiv _ _).symm (g.f i) = (E f).map (g.f i) ≫ a.counit.app (D.X i)
    exact a.homEquiv_symm_apply _ _ (g.f i)
  have hn := mappedCohomologyIso_naturality (E f) g n
  let j := mappedCohomologyIso (E f) C n
  let i := mappedCohomologyIso (E f) (((U f).mapHomologicalComplex c).obj D) n
  let v := mappedCohomologyIso (U f) D n
  let t := homologyMap (((E f).mapHomologicalComplex c).map g) n
  let ε := a.counit.app (D.homology n)
  have h : j.inv ≫ t ≫ i.hom = (E f).map (homologyMap g n) := by
    rw [hn, Iso.inv_hom_id_assoc]
  rw [hc, homologyMap_comp, counit_homology f hf]
  change (a.homEquiv _ _).symm (homologyMap g n ≫ v.hom) =
    j.inv ≫ t ≫ i.hom ≫ (E f).map v.hom ≫ ε
  rw [a.homEquiv_symm_apply, (E f).map_comp, reassoc_of% h, Category.assoc]

end Coefficients

end CodexAIGC.NativeScalarHomologyMate

#print axioms CodexAIGC.NativeScalarHomologyMate.adjoint
