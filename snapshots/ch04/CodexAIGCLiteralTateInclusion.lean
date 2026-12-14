import CodexAIGCResidueTateComparison
import CodexAIGCTateComplexLattice

noncomputable section

open CategoryTheory

namespace CodexAIGC.ResidueTateComparison

def literalInclusion (R : Type) [CommRing R] [Algebra R ℂ] (k : ℤ) :
    ModuleCat.of R (MixedHodge.TateComplexLattice.Carrier R k) ⟶
      (ModuleCat.restrictScalars (algebraMap R ℂ)).obj (ModuleCat.of ℂ ℂ) := by
  let A := ModuleCat.of R (MixedHodge.TateComplexLattice.Carrier R k)
  let B := (ModuleCat.restrictScalars (algebraMap R ℂ)).obj (ModuleCat.of ℂ ℂ)
  exact ConcreteCategory.ofHom (C := ModuleCat R) (X := A) (Y := B)
    { toFun := fun t => (t : ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a t
        change (↑(a • t) : ℂ) = algebraMap R ℂ a * (t : ℂ)
        exact Algebra.smul_def a (t : ℂ) }

end CodexAIGC.ResidueTateComparison
