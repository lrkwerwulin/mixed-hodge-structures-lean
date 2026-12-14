import Mathlib.Algebra.Lie.Sl2
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A pure-module eigenbasis embedding helper, avoiding Lie subtype instance expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem submodule_le_integer_eigenspaces (P : Submodule ℝ V)
    (B : Module.End ℝ V) (BP : Module.End ℝ P)
    (hinc : ∀ v : P,(BP v:V)=B (v:V)) (m N : ℕ)
    (hN : (⨆ j ∈ Finset.range N,BP.eigenspace (-(m:ℝ)+2*(j:ℝ)))=⊤) :
    P ≤ ⨆ z : ℤ,B.eigenspace (z:ℝ) := by
  have hmap : P=(⊤:Submodule ℝ P).map P.subtype := by simp
  rw [hmap,← hN,Submodule.map_iSup]
  apply iSup_le
  intro j
  rw [Submodule.map_iSup]
  apply iSup_le
  intro _
  apply le_iSup_of_le (-(m:ℤ)+2*(j:ℤ))
  rintro _ ⟨v,hv,rfl⟩
  have hh := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  rw [hinc v] at hh
  have hz : ((-(m:ℤ)+2*(j:ℤ) : ℤ) :ℝ)=-(m:ℝ)+2*(j:ℝ) := by push_cast; ring
  apply Module.End.mem_eigenspace_iff.mpr
  rw [hz]
  exact hh

end CodexAIGC.MixedHodge.Sl2Lefschetz
