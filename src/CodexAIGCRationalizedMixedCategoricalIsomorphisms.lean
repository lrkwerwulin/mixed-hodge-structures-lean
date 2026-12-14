import CodexAIGCRationalizedMixedIsomorphisms
import CodexAIGCRationalizedMixedScope

/-! Corollary 3.7 as an isomorphism in the actual retained-coefficient
mixed Hodge category. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.RationalizedMixedHodgeCat
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {X Y : RationalizedMixedHodgeCat.{u} R K e}

def isoOfBijective (f : X ⟶ Y) (hf : Function.Bijective f.linear) : X ≅ Y where
  hom := f
  inv := f.inverse hf
  hom_inv_id := f.inverse_comp hf
  inv_hom_id := f.comp_inverse hf

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] in
theorem isIso_of_bijective (f : X ⟶ Y) (hf : Function.Bijective f.linear) : IsIso f :=
  ⟨⟨f.inverse hf, f.inverse_comp hf, f.comp_inverse hf⟩⟩

end CodexAIGC.MixedHodge.RationalizedMixedHodgeCat
