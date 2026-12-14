import CodexAIGCDirectSumFiniteSupport
import CodexAIGCPureFiniteSumMorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.PureFiniteSupport
open Complexification
open scoped DirectSum
variable {I : Type u} [DecidableEq I] {V : I → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, FiniteDimensional ℚ (V i)]
variable {T : Type u} [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T] {k : ℤ}
variable (H : ∀ i, PureHodgeStructure (V i) k) (s : Finset I)
  (hs : ∀ i, i ∉ s → Subsingleton (V i)) (e : (⨁ i, V i) ≃ₗ[ℚ] T)
def transport : PureHodgeStructure T k :=
  (PureFiniteSums.directSumPure (fun i : s => H i.val)).transport
    ((DirectSumFiniteSupport.equiv V s hs).trans e).symm
/-- Exact actual Hodge images for a finite-supported pure family transported by a genuine rational equivalence. -/
theorem transport_hodge_images (p : ℤ) :
    (transport H s hs e).hodge.step p =
      ⨆ i : I, ((H i).hodge.step p).map
        ((e.toLinearMap.comp (DirectSum.lof ℚ I V i)).baseChange ℂ) := by
  classical
  let E := (DirectSumFiniteSupport.equiv V s hs).trans e
  change ((PureFiniteSums.directSumPure (fun i : s => H i.val)).hodge.step p).comap
    (E.symm.baseChange ℚ ℂ _ _).toLinearMap = _
  rw [Submodule.comap_equiv_eq_map_symm]
  change ((PureFiniteSums.directSumPure (fun i : s => H i.val)).hodge.step p).map
    (E.baseChange ℚ ℂ _ _).toLinearMap = _
  rw [PureFiniteSums.directSum_hodge_eq_iSup,Submodule.map_iSup]
  have hf : (⨆ i : s, ((H i.val).hodge.step p).map
      (((DirectSum.lof ℚ s (fun i => V i.val) i).baseChange ℂ))).map
      (E.baseChange ℚ ℂ _ _).toLinearMap =
      ⨆ i : s, ((H i.val).hodge.step p).map
        ((e.toLinearMap.comp (DirectSum.lof ℚ I V i.val)).baseChange ℂ) := by
    rw [Submodule.map_iSup]
    congr 1
    funext i
    rw [← Submodule.map_comp]
    have hi : E.toLinearMap.comp (DirectSum.lof ℚ s (fun i => V i.val) i) =
        e.toLinearMap.comp (DirectSum.lof ℚ I V i.val) := by
      apply LinearMap.ext
      intro x
      change e (DirectSumFiniteSupport.inclusion V s (DirectSum.lof ℚ s (fun i => V i.val) i x)) = e (DirectSum.lof ℚ I V i.val x)
      rw [DirectSumFiniteSupport.inclusion_lof]
    simpa only [LinearMap.baseChange_comp] using! congrArg
      (fun f => ((H i.val).hodge.step p).map (f.baseChange ℂ)) hi
  rw [← Submodule.map_iSup,hf]
  apply le_antisymm
  · exact iSup_le fun i => le_iSup_of_le i.val le_rfl
  · refine iSup_le fun i => ?_
    by_cases hi : i ∈ s
    · exact le_iSup_of_le (⟨i,hi⟩ : s) le_rfl
    · letI := hs i hi
      have hz : DirectSum.lof ℚ I V i = 0 := by
        apply LinearMap.ext
        intro x
        rw [Subsingleton.elim x 0]
        simp
      rw [hz]
      simp
end CodexAIGC.MixedHodge.PureFiniteSupport