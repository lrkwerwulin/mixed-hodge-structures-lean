import CodexAIGCKahlerExteriorTypes
import CodexAIGCExteriorFieldDegreeContraction

/-! Genuine polarized-coordinate interior contraction shifts exterior Hodge
indices by the type of the removed covector. Prepared for compilation. -/
noncomputable section
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def frameIndexType (j : Fin n × Fin 2) : ℤ := if j.2=0 then 1 else 0

theorem polarizedFrameBasis_mem_component (b : PairedFrame n M) (j : Fin n × Fin 2) :
    polarizedFrameBasis b j ∈ (framePureHodgeStructure b).toFieldPure.component
      (frameIndexType j) (1-frameIndexType j) := by
  exact polarizedFrameBasis_hodge b j.1 j.2

/-- Actual Clifford contraction by a polarized dual coordinate removes precisely
its holomorphic index; the antiholomorphic index follows from the degree drop. -/
theorem polarizedDegreeContraction_type (b : PairedFrame n M) (j : Fin n × Fin 2)
    (k : ℕ) (p : ℤ) :
    (complexExteriorType b (k+1) p).map
      (FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord j) k) ≤
      complexExteriorType b k (p-frameIndexType j) := by
  rw [Submodule.map_le_iff_le_comap, complexExteriorType_eq_basisSpan, basisGroupedSubspace]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  change FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord j) k
    ((polarizedFrameBasis b).exteriorPower (k+1) s) ∈ complexExteriorType b k (p-frameIndexType j)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    FieldExteriorContraction.degreeContraction_ιMulti]
  apply Submodule.sum_mem
  intro i _
  let z : Fin (k+1) → Fin n × Fin 2 := Set.powersetCard.ofFinEmbEquiv.symm s
  let r : Fin (k+1) → ℤ := fun i => frameIndexType (z i)
  let x : Fin (k+1) → Carrier M := fun i => polarizedFrameBasis b (z i)
  change ((-1:ℂ)^i.val * (polarizedFrameBasis b).coord j (x i)) •
    exteriorPower.ιMulti ℂ k (i.removeNth x) ∈ complexExteriorType b k (p-frameIndexType j)
  by_cases hij : z i = j
  · apply Submodule.smul_mem
    have hs' : (∑ a : Fin (k+1), r a) = p := hs
    have hi : r i = frameIndexType j := by simp only [r,hij]
    have hsum : (∑ a : Fin k, i.removeNth r a) = p-frameIndexType j := by
      have h := Fin.sum_univ_succAbove r i
      simp only [Fin.removeNth] at *
      omega
    have h := exterior_wedge_mem_component_image b (framePureHodgeStructure b).toFieldPure
      k (i.removeNth r) (i.removeNth x) (fun a => polarizedFrameBasis_mem_component b (z (i.succAbove a)))
    rw [hsum] at h
    simpa only [complexExteriorType,mul_one] using h
  · have hz : (polarizedFrameBasis b).coord j (x i) = 0 := by
      change (polarizedFrameBasis b).coord j (polarizedFrameBasis b (z i)) = 0
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      simp only [Finsupp.single_apply, hij, if_false]
    rw [hz,mul_zero,zero_smul]
    exact Submodule.zero_mem _

end CodexAIGC.MixedHodge.KahlerCovectorOperators