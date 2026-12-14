import CodexAIGCNormalizedGradedFDegeneration
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex
namespace RationalCochainTensor
/-- The genuine mathlib total tensor cochain complex, over Q. -/
abbrev complex (K L : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    CochainComplex (ModuleCat.{0} ℚ) ℤ := HomologicalComplex.tensorObj K L
/-- Inclusion of an actual tensor summand, with i+j=n. -/
abbrev inclusion (K L : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i j n : ℤ) (h : i+j=n) :=
  HomologicalComplex.ιTensorObj K L i j n h
/-- The genuine total differential has the book's Koszul sign on each summand. -/
theorem inclusion_d (K L : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i j n : ℤ) (h : i+j=n) :
    inclusion K L i j n h ≫ (complex K L).d n (n+1) =
      ((CategoryTheory.MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)).map (K.d i (i+1))).app (L.X j) ≫
        inclusion K L (i+1) j (n+1) (by omega) +
      i.negOnePow • (((CategoryTheory.MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)).obj (K.X i)).map
        (L.d j (j+1)) ≫ inclusion K L i (j+1) (n+1) (by omega)) := by
  rw [HomologicalComplex.mapBifunctor.d_eq,Preadditive.comp_add,HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K L (CategoryTheory.MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel i (i+1) from rfl) j (n+1)
      (by change (i+1)+j=n+1; omega),
    HomologicalComplex.mapBifunctor.d₂_eq K L (CategoryTheory.MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ) i (show (ComplexShape.up ℤ).Rel j (j+1) from rfl) (n+1)
      (by change i+(j+1)=n+1; omega)]
  simp [ComplexShape.ε₁,ComplexShape.ε₂]

/-- d²=0 is the actual homological-complex law. -/
theorem differential_squared (K L : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i j k : ℤ) :
    (complex K L).d i j ≫ (complex K L).d j k=0 :=
  (complex K L).d_comp_d i j k

/-- The actual total tensor of complexes supported above N and M is supported above N+M. -/
theorem boundedBelow (K L : CochainComplex (ModuleCat.{0} ℚ) ℤ) (N M : ℤ)
    [K.IsStrictlyGE N] [L.IsStrictlyGE M] : (complex K L).IsStrictlyGE (N+M) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  apply (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n at hij
  rcases (show i<N ∨ j<M by omega) with hi | hj
  · have hz := (MonoidalCategory.tensorRight (L.X j)).map_isZero
      (K.isZero_of_isStrictlyGE N i hi)
    exact hz.eq_of_src _ _
  · have hz := (MonoidalCategory.tensorLeft (K.X i)).map_isZero
      (L.isZero_of_isStrictlyGE M j hj)
    exact hz.eq_of_src _ _
end RationalCochainTensor
end CodexAIGC.MixedHodge






