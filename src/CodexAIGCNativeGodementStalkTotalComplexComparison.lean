import CodexAIGCNativeGodementStalkTotalDegreeComparison
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! Actual: the genuine chain-level stalk-total comparison.
No quasi-isomorphism or differential-commutation premise is introduced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

@[reassoc] lemma stalkTotalDegreeIso_inverse_inclusion (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] (i j n : ℤ)
    (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j)=n) :
    (stalkMappedBicomplex R X x B).ιTotal (.up ℤ) i j n hn ≫
      (stalkTotalDegreeIso R X x B n).inv =
      (godementStalkFunctor R X x).map (B.ιTotal (.up ℤ) i j n hn) := by
  rw [← stalkTotalDegreeIso_inclusion R X x B i j n hn]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma stalkTotal_hom_ext (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] (n : ℤ) {A : ModuleCat.{u} R}
    {f g : (godementStalkFunctor R X x).obj ((B.total (.up ℤ)).X n) ⟶ A}
    (h : ∀ i j (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j)=n),
      (godementStalkFunctor R X x).map (B.ιTotal (.up ℤ) i j n hn) ≫ f =
      (godementStalkFunctor R X x).map (B.ιTotal (.up ℤ) i j n hn) ≫ g) : f=g := by
  apply (cancel_epi (stalkTotalDegreeIso R X x B n).inv).mp
  apply HomologicalComplex₂.total.hom_ext
  intro i j hn
  simp only [← Category.assoc, stalkTotalDegreeIso_inverse_inclusion]
  exact h i j hn

lemma stalkTotalDegreeIso_comm (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] (n m : ℤ) (hnm : (ComplexShape.up ℤ).Rel n m) :
    (stalkTotalDegreeIso R X x B n).hom ≫
      ((stalkMappedBicomplex R X x B).total (.up ℤ)).d n m =
    (godementStalkFunctor R X x).map ((B.total (.up ℤ)).d n m) ≫
      (stalkTotalDegreeIso R X x B m).hom := by
  obtain rfl : m=n+1 := by simpa only [ComplexShape.up_Rel] using hnm.symm
  apply stalkTotal_hom_ext R X x B n
  intro i j hn
  have hn₁ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i+1,j)=n+1 := by
    change i+1+j=n+1
    change i+j=n at hn
    omega
  have hn₂ : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j+1)=n+1 := by
    change i+(j+1)=n+1
    change i+j=n at hn
    omega
  rw [← Category.assoc, stalkTotalDegreeIso_inclusion]
  rw [← Category.assoc, ← Functor.map_comp]
  simp only [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp) j _ hn₁,
    HomologicalComplex₂.d₂_eq _ _ i (show (ComplexShape.up ℤ).Rel j (j+1) by simp) _ hn₂,
    HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp) j _ hn₁,
    HomologicalComplex₂.d₂_eq _ _ i (show (ComplexShape.up ℤ).Rel j (j+1) by simp) _ hn₂]
  simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp,
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
    stalkTotalDegreeIso_inclusion]
  rfl

def stalkTotalComplexIso (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).obj
        (B.total (.up ℤ)) ≅
      (stalkMappedBicomplex R X x B).total (.up ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (stalkTotalDegreeIso R X x B)
    (stalkTotalDegreeIso_comm R X x B)

end CodexAIGC.MixedHodge.NativeGodement


