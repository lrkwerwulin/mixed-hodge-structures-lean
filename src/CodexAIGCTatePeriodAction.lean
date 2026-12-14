import CodexAIGCTateComplexLattice
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Prepared, unverified: literal Tate period action on native complex carriers.
Every complex subspace is invariant, proved rather than supplied as data. -/
noncomputable section
namespace CodexAIGC.MixedHodge.TatePeriodAction
open CategoryTheory
variable (V : Type*) [AddCommGroup V] [Module ℂ V]

def equiv (k : ℤ) : V ≃ₗ[ℂ] V where
  toFun x := TateComplexLattice.period k • x
  invFun x := TateComplexLattice.period (-k) • x
  left_inv x := by simp only [smul_smul,TateComplexLattice.period_neg_mul,one_smul]
  right_inv x := by simp only [smul_smul,TateComplexLattice.period_mul_neg,one_smul]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _

theorem map_submodule (k : ℤ) (P : Submodule ℂ V) : P.map (equiv V k).toLinearMap = P := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact P.smul_mem _ hx
  · intro x hx
    refine ⟨TateComplexLattice.period (-k) • x,P.smul_mem _ hx,?_⟩
    change TateComplexLattice.period k • (TateComplexLattice.period (-k) • x) = x
    rw [smul_smul,TateComplexLattice.period_mul_neg,one_smul]

theorem comap_submodule (k : ℤ) (P : Submodule ℂ V) : P.comap (equiv V k).toLinearMap = P := by
  ext x
  constructor
  · intro hx
    have h := P.smul_mem (TateComplexLattice.period (-k)) hx
    change TateComplexLattice.period (-k) • (TateComplexLattice.period k • x) ∈ P at h
    simpa only [smul_smul,TateComplexLattice.period_neg_mul,one_smul] using h
  · intro hx
    exact P.smul_mem _ hx

variable {V}
def complexIso (C : CochainComplex (ModuleCat ℂ) ℤ) (k : ℤ) : C ≅ C :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (equiv (C.X i) k).toModuleIso) (by
    intro i j _
    apply ModuleCat.hom_ext
    ext x
    change (C.d i j).hom (TateComplexLattice.period k • x) =
      TateComplexLattice.period k • (C.d i j).hom x
    exact (C.d i j).hom.map_smul _ _)

theorem complexIso_hom (C : CochainComplex (ModuleCat ℂ) ℤ) (k : ℤ) :
    (complexIso C k).hom = TateComplexLattice.period k • 𝟙 C := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  ext x
  rfl

theorem cohomologyMap_apply (C : CochainComplex (ModuleCat ℂ) ℤ) (k n : ℤ)
    (x : C.homology n) :
    (HomologicalComplex.homologyMap (complexIso C k).hom n).hom x =
      TateComplexLattice.period k • x := by
  rw [complexIso_hom]
  have hs : HomologicalComplex.homologyMap (TateComplexLattice.period k • 𝟙 C) n =
      TateComplexLattice.period k • HomologicalComplex.homologyMap (𝟙 C) n := by
    change CategoryTheory.ShortComplex.homologyMap
      (TateComplexLattice.period k • ((HomologicalComplex.shortComplexFunctor
        (ModuleCat ℂ) (ComplexShape.up ℤ) n).map (𝟙 C))) = _
    exact CategoryTheory.ShortComplex.homologyMap_smul _ _
  rw [hs, HomologicalComplex.homologyMap_id]
  rfl

end CodexAIGC.MixedHodge.TatePeriodAction