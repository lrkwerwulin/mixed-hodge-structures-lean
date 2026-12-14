import CodexAIGCNativeAcyclicFiniteSupportCoproducts
import CodexAIGCNativeGodementIntegerTotal
import Mathlib.Data.Int.Interval

/-!
# A fixed finite presentation of each bounded total Godement term

For a complex strictly supported in degrees at least d, the term in total
degree n has support only at (i,j) with d <= i <= n and j = n-i >= 0.
The support depends on d and n, so one common lower bound gives the same
finite index set for all objects and maps of a short exact sequence.

The comparison with the finite biproduct is the existing explicit
finite-support coproduct isomorphism.  Its normalization and naturality
are proved on the actual total inclusions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts

namespace CodexAIGC.MixedHodge.NativeGodement.FiniteTotalTerms

variable (R : Type) [CommRing R] (X : TopCat)

abbrev Diagonal (n : ℤ) :=
  (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) ⁻¹' {n}

def support (d n : ℤ) : Finset (Diagonal n) := by
  classical
  exact (Finset.Icc d n).attach.image (fun (i : {i // i ∈ Finset.Icc d n}) =>
    (⟨(i.1, n-i.1), by change i.1+(n-i.1)=n; omega⟩ : Diagonal n))

abbrev Support (d n : ℤ) := {i : Diagonal n // i ∈ support d n}

def diagonalTerm (K : CochainComplex (SheafCategory R X) ℤ) (n : ℤ)
    (i : Diagonal n) : SheafCategory R X :=
  ((((integerBicomplexFunctor R X).obj K).X i.1.1).X i.1.2)

def finiteTerm (K : CochainComplex (SheafCategory R X) ℤ) (d n : ℤ)
    (i : Support d n) : SheafCategory R X := diagonalTerm R X K n i.1

theorem outside_support_isZero (K : CochainComplex (SheafCategory R X) ℤ)
    (d n : ℤ) [K.IsStrictlyGE d] (i : Diagonal n) (hi : i ∉ support d n) :
    IsZero (diagonalTerm R X K n i) := by
  classical
  have hsum : i.1.1 + i.1.2 = n := i.2
  have hout : i.1.1 < d ∨ i.1.2 < 0 := by
    by_contra h
    have hh : i.1.1 ∈ Finset.Icc d n := by
      simp only [Finset.mem_Icc]
      omega
    apply hi
    change i ∈ (Finset.Icc d n).attach.image _
    apply Finset.mem_image.mpr
    refine ⟨⟨i.1.1, hh⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      omega
  rcases hout with hh | hv
  · exact integerBicomplex_term_isZero_of_horizontal R X K _ _
      (K.isZero_of_isStrictlyGE d _ hh)
  · exact CochainComplex.isZero_of_isStrictlyGE
      (((integerBicomplexFunctor R X).obj K).X i.1.1) 0 _ hv

/-- The actual total term is a finite biproduct with index set fixed by
the common source lower bound, not by an individual map. -/
def iso (K : CochainComplex (SheafCategory R X) ℤ) (d n : ℤ)
    [K.IsStrictlyGE d] :
    ((totalResolutionFunctor R X).obj K).X n ≅
      ⨁ (finiteTerm R X K d n) := by
  classical
  letI : HasCoproduct (diagonalTerm R X K n) := by
    change HasCoproduct (((integerBicomplexFunctor R X).obj K).toGradedObject.mapObjFun
      (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) n)
    exact integerBicomplex_hasTotal R X _ n
  exact AcyclicResolution.finiteSupportCoproductIso (diagonalTerm R X K n)
    (support d n) (outside_support_isZero R X K d n)

@[reassoc] theorem inclusion_iso_hom
    (K : CochainComplex (SheafCategory R X) ℤ) (d n : ℤ)
    [K.IsStrictlyGE d] (i : Support d n) :
    ((integerBicomplexFunctor R X).obj K).ιTotal (.up ℤ)
        i.1.1.1 i.1.1.2 n i.1.2 ≫ (iso R X K d n).hom =
      biproduct.ι (finiteTerm R X K d n) i := by
  classical
  change Sigma.ι (diagonalTerm R X K n) i.1 ≫
    (AcyclicResolution.finiteSupportCoproductIso (diagonalTerm R X K n)
      (support d n) (outside_support_isZero R X K d n)).hom = _
  simp only [AcyclicResolution.finiteSupportCoproductIso, Sigma.ι_desc, dif_pos i.2]
  rfl

@[reassoc] theorem inclusion_iso_inv
    (K : CochainComplex (SheafCategory R X) ℤ) (d n : ℤ)
    [K.IsStrictlyGE d] (i : Support d n) :
    biproduct.ι (finiteTerm R X K d n) i ≫ (iso R X K d n).inv =
      ((integerBicomplexFunctor R X).obj K).ιTotal (.up ℤ)
        i.1.1.1 i.1.1.2 n i.1.2 := by
  classical
  change biproduct.ι (finiteTerm R X K d n) i ≫
    (AcyclicResolution.finiteSupportCoproductIso (diagonalTerm R X K n)
      (support d n) (outside_support_isZero R X K d n)).inv = _
  simp only [AcyclicResolution.finiteSupportCoproductIso, biproduct.ι_desc]
  rfl

def componentMap {K L : CochainComplex (SheafCategory R X) ℤ}
    (u : K ⟶ L) (d n : ℤ) (i : Support d n) :
    finiteTerm R X K d n i ⟶ finiteTerm R X L d n i :=
  (((integerBicomplexFunctor R X).map u).f i.1.1.1).f i.1.1.2

/-- The finite presentation retains the actual maps of total Godement
complexes.  This is the needed common-support square for exact sequences. -/
@[reassoc] theorem naturality {K L : CochainComplex (SheafCategory R X) ℤ}
    (u : K ⟶ L) (d n : ℤ) [K.IsStrictlyGE d] [L.IsStrictlyGE d] :
    ((totalResolutionFunctor R X).map u).f n ≫ (iso R X L d n).hom =
      (iso R X K d n).hom ≫ biproduct.map (componentMap R X u d n) := by
  apply (cancel_epi (iso R X K d n).inv).1
  simp only [Iso.inv_hom_id_assoc]
  apply biproduct.hom_ext'
  intro i
  simp only [← Category.assoc, inclusion_iso_inv, biproduct.ι_map]
  change (((integerBicomplexFunctor R X).obj K).ιTotal (.up ℤ)
    i.1.1.1 i.1.1.2 n i.1.2 ≫
      (HomologicalComplex₂.total.map ((integerBicomplexFunctor R X).map u) (.up ℤ)).f n) ≫
        (iso R X L d n).hom = _
  rw [HomologicalComplex₂.ιTotal_map, Category.assoc, inclusion_iso_hom]
  rfl

end CodexAIGC.MixedHodge.NativeGodement.FiniteTotalTerms
