import CodexAIGCCochainDirectSumCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainCohomologySubspaces
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K]
variable (C D : CochainComplex (ModuleCat.{u} K) ℤ)

def zeroMap (f : C ⟶ D) : WeightedCochainComplex.Map
    (CochainDirectSum.zeroWeighted C) (CochainDirectSum.zeroWeighted D) where
  chainMap := f
  weight_preserves := by
    intro n a
    by_cases ha : a<0 <;> simp [CochainDirectSum.zeroWeighted, IncreasingFiltration.concentrated, ha]

def inducedSubspace (n : ℤ) (S : Submodule K (C.X n)) : Submodule K (C.homology n) :=
  (S.comap ((CochainDirectSum.zeroWeighted C).cochainCycles n).subtype).map
    ((CochainDirectSum.zeroWeighted C).cohomologyProjection n)

theorem map_inducedSubspace_le (f : C ⟶ D) (n : ℤ)
    (S : Submodule K (C.X n)) (T : Submodule K (D.X n))
    (h : S.map (f.f n).hom ≤ T) :
    (inducedSubspace C n S).map (HomologicalComplex.homologyMap f n).hom ≤
      inducedSubspace D n T := by
  let fw := zeroMap C D f
  change ((S.comap ((CochainDirectSum.zeroWeighted C).cochainCycles n).subtype).map
    ((CochainDirectSum.zeroWeighted C).cohomologyProjection n)).map _ ≤ _
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨fw.cochainCyclesLinear n z,?_,?_⟩
  · exact h ⟨z.val,hz,rfl⟩
  · have hp := congrArg (fun l => l z) (fw.cohomologyLinear_projection n)
    rw [fw.cohomologyLinear_eq_homologyMap n] at hp
    exact hp.symm

theorem iso_inducedSubspace_eq (e : C ≅ D) (n : ℤ)
    (S : Submodule K (C.X n)) (T : Submodule K (D.X n))
    (h : S.map (e.hom.f n).hom = T) :
    (inducedSubspace C n S).map
      (((homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).mapIso e).hom).hom =
      inducedSubspace D n T := by
  have hi : T.map (e.inv.f n).hom = S := by
    simpa only [] using! (Submodule.map_symm_eq_iff (Hom.isoApp e n).toLinearEquiv).mpr h
  have hf := map_inducedSubspace_le C D e.hom n S T h.le
  have hb := map_inducedSubspace_le D C e.inv n T S hi.le
  apply le_antisymm hf
  intro y hy
  let E := ((homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) n).mapIso e).toLinearEquiv
  refine ⟨E.symm y,?_,E.apply_symm_apply y⟩
  exact hb ⟨y,hy,rfl⟩
end CodexAIGC.MixedHodge.CochainCohomologySubspaces