import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-! Algebraic de Rham forms on the affine charts in §2.4. The
differential and pullback are fixed on the actual exterior generators. -/

noncomputable section
open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

variable (k A : Type) [Field k] [CommRing A] [Algebra k A]

abbrev AlgebraicForms (p : ℕ) : Type := ↥(⋀[A]^p (KaehlerDifferential k A))

instance algebraicFormsModule (p : ℕ) : Module k (AlgebraicForms k A p) :=
  Module.compHom (AlgebraicForms k A p) (algebraMap k A)

/-- The actual generator a₀ da₁ ∧ … ∧ daₚ of algebraic p-forms. -/
def algebraicFormGenerator (p : ℕ) (a₀ : A) (a : Fin p → A) : AlgebraicForms k A p :=
  a₀ • exteriorPower.ιMulti A p (fun j => KaehlerDifferential.D k A (a j))

/-- The universal differential is fixed on every exterior generator. -/
theorem exists_algebraicExteriorDerivative (p : ℕ) :
    ∃! d : AlgebraicForms k A p →ₗ[k] AlgebraicForms k A (p+1),
      ∀ (a₀ : A) (a : Fin p → A), d (algebraicFormGenerator k A p a₀ a) =
        exteriorPower.ιMulti A (p+1)
          (Fin.cons (KaehlerDifferential.D k A a₀) (fun j => KaehlerDifferential.D k A (a j))) := by
  sorry

def algebraicExteriorDerivative (p : ℕ) := Classical.choose (exists_algebraicExteriorDerivative k A p)

theorem algebraicExteriorDerivative_squared (p : ℕ) :
    (algebraicExteriorDerivative k A (p+1)).comp (algebraicExteriorDerivative k A p) = 0 := by
  sorry

/-- The affine algebraic de Rham complex, over the ground field k. -/
def affineDeRham : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of k (AlgebraicForms k A p))
    (fun p => ModuleCat.ofHom (algebraicExteriorDerivative k A p)) (by
      intro p
      apply ModuleCat.hom_ext
      exact algebraicExteriorDerivative_squared k A p)

variable {A} {B : Type} [CommRing B] [Algebra k B]

/-- Pullback along a k-algebra map, specified on the actual generators. -/
theorem exists_algebraicFormsMap (f : A →ₐ[k] B) (p : ℕ) :
    ∃! u : AlgebraicForms k A p →ₗ[k] AlgebraicForms k B p,
      ∀ (a₀ : A) (a : Fin p → A),
        u (algebraicFormGenerator k A p a₀ a) = algebraicFormGenerator k B p (f a₀) (f ∘ a) := by
  sorry

def algebraicFormsMap (f : A →ₐ[k] B) (p : ℕ) := Classical.choose (exists_algebraicFormsMap k f p)

def affineDeRhamMap (f : A →ₐ[k] B) : affineDeRham k A ⟶ affineDeRham k B :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom (algebraicFormsMap k f p)) (by
    sorry)

@[simp] theorem affineDeRhamMap_id : affineDeRhamMap k (AlgHom.id k A) = 𝟙 (affineDeRham k A) := by
  sorry

theorem affineDeRhamMap_comp {B' : Type} [CommRing B'] [Algebra k B']
    (f : A →ₐ[k] B) (g : B →ₐ[k] B') :
    affineDeRhamMap k (g.comp f) = affineDeRhamMap k f ≫ affineDeRhamMap k g := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
