import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Degreewise factorization through the actual categorical cokernel
complex, via the genuine evaluation/cokernel comparison isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ChainCokernelDescent
variable {R : Type} [CommRing R] {A C : ChainComplex (ModuleCat.{0} R) ℕ}
  (i : A ⟶ C)

def degreeDesc (p q : ℕ) (h : C.X p ⟶ (cokernel i).X q)
    (hi : i.f p ≫ h = 0) : (cokernel i).X p ⟶ (cokernel i).X q :=
  (PreservesCokernel.iso (HomologicalComplex.eval (ModuleCat R) (.down ℕ) p) i).hom ≫
    cokernel.desc (i.f p) h hi

lemma degreeDesc_fac (p q : ℕ) (h : C.X p ⟶ (cokernel i).X q)
    (hi : i.f p ≫ h = 0) :
    (cokernel.π i).f p ≫ degreeDesc i p q h hi = h := by
  dsimp only [degreeDesc]
  have he := PreservesCokernel.π_iso_hom (HomologicalComplex.eval (ModuleCat R) (.down ℕ) p) i
  have hh := congrArg (fun t => t ≫ cokernel.desc (i.f p) h hi) he
  exact (Category.assoc _ _ _).symm.trans (hh.trans (cokernel.π_desc (i.f p) h hi))

def endDesc (f : C ⟶ C) (hf : i ≫ f ≫ cokernel.π i = 0) :
    cokernel i ⟶ cokernel i := cokernel.desc i (f ≫ cokernel.π i) hf

lemma endDesc_fac (f : C ⟶ C) (hf : i ≫ f ≫ cokernel.π i = 0) :
    cokernel.π i ≫ endDesc i f hf = f ≫ cokernel.π i :=
  cokernel.π_desc _ _ _

lemma endDesc_fac_degree (f : C ⟶ C) (hf : i ≫ f ≫ cokernel.π i = 0) (n : ℕ) :
    (cokernel.π i).f n ≫ (endDesc i f hf).f n = f.f n ≫ (cokernel.π i).f n :=
  congrArg (fun t => t.f n) (endDesc_fac i f hf)

end CodexAIGC.MixedHodge.ChainCokernelDescent
