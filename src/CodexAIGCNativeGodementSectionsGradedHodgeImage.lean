import CodexAIGCNativeGodementSectionsLeftExactImages
import CodexAIGCExactFunctorGradedHodgeImage

/-! Prepared, unverified: the actual graded Hodge intersection/projection
image comparison for Γ-total, proved from local image and cokernel comparisons. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits ExactFunctorFiltrations
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
  {A : CochainComplex (ModuleSheaf R X) ℤ}

theorem nativeGodementSections_subquotientHodgeStep (P Q H : Subobject A) (h : P ≤ Q)
    (d : ℤ) [A.IsStrictlyGE d] :
    (Subobject.map (nativeGodementSectionsMappedSubquotientIso R X P Q h d).hom).obj
      (subquotientHodgeStep (mappedSubobject (nativeGodementSectionsComplexFunctor R X) P) (mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q)
        (mappedSubobject (nativeGodementSectionsComplexFunctor R X) H) (mappedSubobject_monotone (nativeGodementSectionsComplexFunctor R X) h)) =
      mappedSubobject (nativeGodementSectionsComplexFunctor R X) (subquotientHodgeStep P Q H h) := by
  let U := mappedSubobject (nativeGodementSectionsComplexFunctor R X) (Q ⊓ H)
  let V := mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q ⊓ mappedSubobject (nativeGodementSectionsComplexFunctor R X) H
  have hi : U = V := leftExact_mappedSubobject_inf (nativeGodementSectionsComplexFunctor R X) Q H
  have hu : U ≤ mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q :=
    mappedSubobject_monotone (nativeGodementSectionsComplexFunctor R X) (inf_le_left : Q ⊓ H ≤ Q)
  let e : (U : CochainComplex (ModuleCat.{u} R) ℤ) ≅ (V : CochainComplex (ModuleCat.{u} R) ℤ) := eqToIso (congrArg Subobject.underlying.obj hi)
  let g := Subobject.ofLE V (mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q) inf_le_left ≫
    cokernel.π (Subobject.ofLE (mappedSubobject (nativeGodementSectionsComplexFunctor R X) P) (mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q)
      (mappedSubobject_monotone (nativeGodementSectionsComplexFunctor R X) h))
  let f := Subobject.ofLE (Q ⊓ H) Q inf_le_left ≫
    cokernel.π (Subobject.ofLE P Q h)
  letI : CochainComplex.IsStrictlyGE ((Q ⊓ H : Subobject A) : CochainComplex (ModuleSheaf R X) ℤ) d :=
    nativeSubcomplex_isStrictlyGE R X (Q ⊓ H) d
  have hc :
      e.hom ≫ (g ≫ (nativeGodementSectionsMappedSubquotientIso R X P Q h d).hom) =
      (mappedSubobjectIso (nativeGodementSectionsComplexFunctor R X) (Q ⊓ H)).hom ≫
        (nativeGodementSectionsComplexFunctor R X).map f := by
    dsimp only [e,g]
    rw [Category.assoc,subobjectEqIso_ofLE_assoc U V (mappedSubobject (nativeGodementSectionsComplexFunctor R X) Q) hi hu
      inf_le_left]
    rw [nativeGodementSectionsMappedSubquotientIso_projection R X P Q h d,
      mappedSubobject_inclusion (nativeGodementSectionsComplexFunctor R X) (Q ⊓ H) Q (inf_le_left : Q ⊓ H ≤ Q)]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,← Functor.map_comp,f]
  change (Subobject.map (nativeGodementSectionsMappedSubquotientIso R X P Q h d).hom).obj
    (imageSubobject g) = mappedSubobject (nativeGodementSectionsComplexFunctor R X) (imageSubobject f)
  rw [imageSubobject_map_iso]
  calc
    imageSubobject (g ≫ (nativeGodementSectionsMappedSubquotientIso R X P Q h d).hom) =
        imageSubobject (e.hom ≫ (g ≫ (nativeGodementSectionsMappedSubquotientIso R X P Q h d).hom)) :=
      (imageSubobject_iso_comp e.hom _).symm
    _ = imageSubobject ((mappedSubobjectIso (nativeGodementSectionsComplexFunctor R X) (Q ⊓ H)).hom ≫ (nativeGodementSectionsComplexFunctor R X).map f) :=
      congrArg (fun t : (U : CochainComplex (ModuleCat.{u} R) ℤ) ⟶ (nativeGodementSectionsComplexFunctor R X).obj (cokernel (Subobject.ofLE P Q h)) =>
        imageSubobject t) hc
    _ = imageSubobject ((nativeGodementSectionsComplexFunctor R X).map f) := imageSubobject_iso_comp _ _
    _ = mappedSubobject (nativeGodementSectionsComplexFunctor R X) (imageSubobject f) := (nativeGodementSections_mappedImage R X f d).symm


end CodexAIGC.MixedHodge.NativeModuleSheaves
