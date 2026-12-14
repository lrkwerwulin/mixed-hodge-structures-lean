import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite independent families have their actual sum of dimensions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem finrank_iSup_of_iSupIndep {ι : Type*} [Fintype ι]
    (A : ι → Submodule K V) (hA : iSupIndep A) :
    Module.finrank K ↥(⨆ i,A i)=∑ i,Module.finrank K (A i) := by
  classical
  have hi : Function.Injective (DirectSum.coeLinearMap A) := hA.dfinsupp_lsum_injective
  rw [← DirectSum.range_coeLinearMap,LinearMap.finrank_range_of_inj hi,
    Module.finrank_directSum]

theorem iSup_eq_top_of_dimension_bound {ι : Type*} [Fintype ι]
    (A : ι → Submodule K V) (hA : iSupIndep A)
    (hd : Module.finrank K V≤∑ i,Module.finrank K (A i)) : (⨆ i,A i)=⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  simpa only [finrank_iSup_of_iSupIndep A hA] using hd

end CodexAIGC.MixedHodge.Sl2Lefschetz
