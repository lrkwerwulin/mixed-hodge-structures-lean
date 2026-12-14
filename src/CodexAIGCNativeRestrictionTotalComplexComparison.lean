import CodexAIGCNativeRestrictionTotalDegreeComparison
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! Actual: the genuine chain-level coefficient restriction-total comparison.
No quasi-isomorphism or differential-commutation premise is introduced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open NativeModuleSheaves NativeGodement

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

@[reassoc] lemma restrictTotalDegreeIso_inverse_inclusion 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] [(restrictMappedBicomplex X f B).HasTotal (.up ℤ)] (i j n : ℤ)
    (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j)=n) :
    (restrictMappedBicomplex X f B).ιTotal (.up ℤ) i j n hn ≫
      (restrictTotalDegreeIso X f B n).inv =
      (restrict X f).map (B.ιTotal (.up ℤ) i j n hn) := by
  rw [← restrictTotalDegreeIso_inclusion X f B i j n hn]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma restrictTotal_hom_ext 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] [(restrictMappedBicomplex X f B).HasTotal (.up ℤ)] (n : ℤ) {A : ModuleSheaf R X}
    {α β : (restrict X f).obj ((B.total (.up ℤ)).X n) ⟶ A}
    (h : ∀ i j (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j)=n),
      (restrict X f).map (B.ιTotal (.up ℤ) i j n hn) ≫ α =
      (restrict X f).map (B.ιTotal (.up ℤ) i j n hn) ≫ β) : α=β := by
  apply (cancel_epi (restrictTotalDegreeIso X f B n).inv).mp
  apply HomologicalComplex₂.total.hom_ext (K := restrictMappedBicomplex X f B) (.up ℤ)
  intro i j hn
  simp only [← Category.assoc, restrictTotalDegreeIso_inverse_inclusion]
  exact h i j hn

lemma restrictTotalDegreeIso_comm 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] [(restrictMappedBicomplex X f B).HasTotal (.up ℤ)] (n m : ℤ) (hnm : (ComplexShape.up ℤ).Rel n m) :
    (restrictTotalDegreeIso X f B n).hom ≫
      ((restrictMappedBicomplex X f B).total (.up ℤ)).d n m =
    (restrict X f).map ((B.total (.up ℤ)).d n m) ≫
      (restrictTotalDegreeIso X f B m).hom := by
  obtain rfl : m=n+1 := by simpa only [ComplexShape.up_Rel] using hnm.symm
  apply restrictTotal_hom_ext X f B n
  intro i j hn
  have hn₁ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i+1,j)=n+1 := by
    change i+1+j=n+1
    change i+j=n at hn
    omega
  have hn₂ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j+1)=n+1 := by
    change i+(j+1)=n+1
    change i+j=n at hn
    omega
  rw [← Category.assoc, restrictTotalDegreeIso_inclusion]
  rw [← Category.assoc, ← Functor.map_comp]
  simp only [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp) j _ hn₁,
    HomologicalComplex₂.d₂_eq _ _ i (show (ComplexShape.up ℤ).Rel j (j+1) by simp) _ hn₂,
    HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp) j _ hn₁,
    HomologicalComplex₂.d₂_eq _ _ i (show (ComplexShape.up ℤ).Rel j (j+1) by simp) _ hn₂]
  simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp,
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
    restrictTotalDegreeIso_inclusion]
  rfl

def restrictTotalComplexIso 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] [(restrictMappedBicomplex X f B).HasTotal (.up ℤ)] :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).obj
        (B.total (.up ℤ)) ≅
      (restrictMappedBicomplex X f B).total (.up ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (restrictTotalDegreeIso X f B)
    (restrictTotalDegreeIso_comm X f B)

end CodexAIGC.MixedHodge.NativeSheafCoefficients


