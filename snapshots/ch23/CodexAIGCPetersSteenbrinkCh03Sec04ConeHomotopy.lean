import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-! Remark 3.23. The off-diagonal term of the cone map is the chosen
chain homotopy, which can be recovered from the resulting strict map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {A B A' B' : CochainComplex C ℤ}
  {f : A ⟶ B} {g : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')

private def coneComponents {X Y : CochainComplex C ℤ} (u : X ⟶ Y) (n : ℤ) :
    (CochainComplex.mappingCone u).X n ≅ X.X (n+1) ⊞ Y.X n :=
  homotopyCofiber.XIsoBiprod u n (n+1) rfl

/-- A homotopy for the square determines the off-diagonal block of
the associated cone map in each cochain degree. -/
theorem exists_coneComparisonFromHomotopy (h : Homotopy (f ≫ b) (a ≫ g)) :
    ∃! u : CochainComplex.mappingCone f ⟶ CochainComplex.mappingCone g,
      ∀ n : ℤ,
        (coneComponents f n).inv ≫ u.f n ≫ (coneComponents g n).hom =
          biprod.lift (biprod.fst ≫ a.f (n+1))
            (biprod.fst ≫ h.hom (n+1) n + biprod.snd ≫ b.f n) := by
  sorry

def coneComparisonFromHomotopy (h : Homotopy (f ≫ b) (a ≫ g)) :=
  Classical.choose (exists_coneComparisonFromHomotopy a b h)

theorem coneComparisonFromHomotopy_injective :
    Function.Injective (coneComparisonFromHomotopy (f := f) (g := g) a b) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_04
