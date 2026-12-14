import CodexAIGCNativeDualScalarExtension
import CodexAIGCFlatComparisonExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Scalar extension commutes with the actual simplicial chains. The
isomorphism sends each scalar-extended simplex to the same simplex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial TensorProduct ChangeOfRings

namespace CodexAIGC.SimplicialChainScalarExtension

open NativeDualScalarExtension MixedHodge.NativeScalarExtension MixedHodge.Comparison

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private def unitIso : (extension R S).obj (ModuleCat.of R R) ≅ ModuleCat.of S S :=
  ((tensorEquiv (S := S) (ModuleCat.of R R)).trans
    (TensorProduct.AlgebraTensorModule.rid R S S)).toModuleIso

private theorem unitIso_one :
    (unitIso R S).hom ((1 : S) ⊗ₜ[R,algebraMap R S] (1 : R)) = 1 := by
  change TensorProduct.AlgebraTensorModule.rid R S S
    (tensorEquiv (S := S) (ModuleCat.of R R) ((1 : S) ⊗ₜ[R,algebraMap R S] (1 : R))) = _
  rw [tensorEquiv_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

variable (K : SSet.{0})

abbrev chains (A : Type) [CommRing A] := K.chainComplex (ModuleCat.of A A)

private def sourceColimit (n : ℕ) :
    IsColimit (Cofan.mk ((extension R S).obj ((chains K R).X n))
      (fun x : K _⦋n⦌ => (extension R S).map (K.ιChainComplex (R := ModuleCat.of R R) x))) :=
  isColimitCofanMkObjOfIsColimit (extension R S) (fun _ : K _⦋n⦌ => ModuleCat.of R R)
    (K.ιChainComplex (R := ModuleCat.of R R)) (K.isColimitChainComplexXCofan (ModuleCat.of R R) n)

private def coefficientsIso (n : ℕ) :
    Discrete.functor (fun _ : K _⦋n⦌ => (extension R S).obj (ModuleCat.of R R)) ≅
      Discrete.functor (fun _ : K _⦋n⦌ => ModuleCat.of S S) :=
  Discrete.natIso (fun _ => unitIso R S)

private def targetColimit (n : ℕ) :
    IsColimit ((Cocone.precompose (coefficientsIso R S K n).hom).obj
      (K.chainComplexXCofan (ModuleCat.of S S) n)) :=
  (IsColimit.precomposeHomEquiv (coefficientsIso R S K n)
    (K.chainComplexXCofan (ModuleCat.of S S) n)).symm
      (K.isColimitChainComplexXCofan (ModuleCat.of S S) n)

def degreeIso (n : ℕ) : (extension R S).obj ((chains K R).X n) ≅ (chains K S).X n :=
  (sourceColimit R S K n).coconePointUniqueUpToIso (targetColimit R S K n)

theorem degreeIso_inclusion (n : ℕ) (x : K _⦋n⦌) :
    (extension R S).map (K.ιChainComplex (R := ModuleCat.of R R) x) ≫
      (degreeIso R S K n).hom =
    (unitIso R S).hom ≫ K.ιChainComplex (R := ModuleCat.of S S) x :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (sourceColimit R S K n) (targetColimit R S K n) (Discrete.mk x)

def iso : ((extension R S).mapHomologicalComplex (.down ℕ)).obj (chains K R) ≅ chains K S :=
  Hom.isoOfComponents (degreeIso R S K) (by
    intro i j hij
    have hi : j + 1 = i := hij
    subst i
    apply (sourceColimit R S K (j + 1)).hom_ext
    intro x
    let F := extension R S
    let a := K.ιChainComplex (R := ModuleCat.of R R) x.as
    change F.map a ≫ ((degreeIso R S K (j + 1)).hom ≫ (chains K S).d (j + 1) j) =
      F.map a ≫ (F.map ((chains K R).d (j + 1) j) ≫ (degreeIso R S K j).hom)
    rw [reassoc_of% (degreeIso_inclusion R S K (j + 1) x.as), K.ιChainComplex_d,
      Preadditive.comp_sum, ← F.map_comp_assoc, K.ιChainComplex_d, F.map_sum, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro l _
    rw [Preadditive.comp_zsmul, F.map_zsmul, Preadditive.zsmul_comp, degreeIso_inclusion])

theorem iso_on_simplex (n : ℕ) (x : K _⦋n⦌) :
    ((iso R S K).hom.f n) ((1 : S) ⊗ₜ[R,algebraMap R S]
      ((K.ιChainComplex (R := ModuleCat.of R R) x) (1 : R))) =
    (K.ιChainComplex (R := ModuleCat.of S S) x) (1 : S) := by
  have h := congrArg (fun a : (extension R S).obj (ModuleCat.of R R) ⟶ (chains K S).X n =>
    a ((1 : S) ⊗ₜ[R,algebraMap R S] (1 : R))) (degreeIso_inclusion R S K n x)
  change (degreeIso R S K n).hom
      ((extension R S).map (K.ιChainComplex (R := ModuleCat.of R R) x)
        ((1 : S) ⊗ₜ[R,algebraMap R S] (1 : R))) =
    (K.ιChainComplex (R := ModuleCat.of S S) x)
      ((unitIso R S).hom ((1 : S) ⊗ₜ[R,algebraMap R S] (1 : R))) at h
  rw [ModuleCat.ExtendScalars.map_tmul, unitIso_one] at h
  exact h

end CodexAIGC.SimplicialChainScalarExtension

#print axioms CodexAIGC.SimplicialChainScalarExtension.iso
#print axioms CodexAIGC.SimplicialChainScalarExtension.iso_on_simplex
