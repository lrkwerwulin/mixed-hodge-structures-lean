import CodexAIGCFieldChainDualScalarCohomology
import CodexAIGCSimplicialChainScalarExtension

/-! The scalar extension map on the actual simplicial dual cochains
has the specified value on every simplex generator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct ChangeOfRings

namespace CodexAIGC.SimplicialDualScalarMap

open MixedHodge.NativeSingularCochains NativeDualScalarExtension
open SimplicialChainScalarExtension

variable (R S : Type) [Field R] [Field S] [Algebra R S] (K : SSet.{0})

def map :
    ((extension R S).mapHomologicalComplex (.up ℕ)).obj
        (dualChainCochainComplex (chains K R)) ⟶
      dualChainCochainComplex (chains K S) :=
  FieldChainDualScalarCohomology.map R S (chains K R) ≫
    dualChainMap (iso R S K).inv

theorem on_simplex (n : ℕ) (x : K _⦋n⦌)
    (φ : Module.Dual R ((chains K R).X n)) :
    (show Module.Dual S ((chains K S).X n) from
      (map R S K).f n ((1 : S) ⊗ₜ[R,algebraMap R S] φ))
      (K.ιChainComplex (R := ModuleCat.of S S) x (1 : S)) =
    algebraMap R S (φ (K.ιChainComplex (R := ModuleCat.of R R) x (1 : R))) := by
  let e := (Hom.isoApp (iso R S K) n).toLinearEquiv
  let a := K.ιChainComplex (R := ModuleCat.of R R) x (1 : R)
  let b := K.ιChainComplex (R := ModuleCat.of S S) x (1 : S)
  have h : (iso R S K).inv.f n b = (1 : S) ⊗ₜ[R,algebraMap R S] a :=
    e.symm_apply_eq.mpr (iso_on_simplex R S K n x).symm
  change (show Module.Dual S ((extension R S).obj ((chains K R).X n)) from
    mate R S ((chains K R).X n) ((1 : S) ⊗ₜ[R,algebraMap R S] φ))
    ((iso R S K).inv.f n b) = algebraMap R S (φ a)
  rw [h, mate_one_tmul]

theorem homologyMap_isIso (n : ℕ)
    [Module.Finite R ((dualChainCochainComplex (chains K R)).homology n)] :
    IsIso (homologyMap (map R S K) n) := by
  let C := chains K R
  let e := iso R S K
  letI := FieldChainDualScalarCohomology.homologyMap_isIso_of_dual_finite R S C n
  letI : IsIso (dualChainMap e.inv) := ⟨⟨dualChainMap e.hom,
    by rw [← dualChainMap_comp, e.hom_inv_id, dualChainMap_id],
    by rw [← dualChainMap_comp, e.inv_hom_id, dualChainMap_id]⟩⟩
  unfold map
  rw [homologyMap_comp]
  infer_instance

end CodexAIGC.SimplicialDualScalarMap

#print axioms CodexAIGC.SimplicialDualScalarMap.on_simplex
#print axioms CodexAIGC.SimplicialDualScalarMap.homologyMap_isIso
