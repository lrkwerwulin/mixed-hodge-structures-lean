import CodexAIGCSl2IrreduciblePolynomialDecomposition
import Mathlib.Order.CompactlyGenerated.Basic

/-! Every invariant subspace has an actual invariant complement. The lattice
argument uses the previously derived irreducible primitive chains, not Weyl
complete reducibility as an assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem primitiveChain_isAtom (i : primitiveChainIndex (V := V)) :
    IsAtom (primitiveChain (V := V) i) := by
  refine ⟨?_,?_⟩
  · exact (LieSubmodule.nontrivial_iff_ne_bot (N := primitiveChain (V := V) i)).mp
      inferInstance
  · intro U hU
    rcases primitiveChain_irreducible i (U.comap (primitiveChain (V := V) i).incl)
      with hb | ht
    · have h := LieSubmodule.comap_incl_eq_bot.mp hb
      simpa only [inf_eq_right.mpr hU.le] using h
    · exact False.elim (hU.not_ge (LieSubmodule.comap_incl_eq_top.mp ht))

theorem book_lieSubmodule_atoms_span :
    sSup {U : LieSubmodule ℝ RealSl2 V | IsAtom U}=⊤ := by
  apply top_unique
  have hspan : (⨆ i,primitiveChain (V := V) i)=⊤ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule]
    exact (primitiveChains_internal (V := V)).submodule_iSup_eq_top
  rw [← hspan]
  exact iSup_le (fun i => le_sSup (primitiveChain_isAtom i))

theorem book_exists_invariant_complement (U : LieSubmodule ℝ RealSl2 V) :
    ∃ W : LieSubmodule ℝ RealSl2 V,IsCompl U W := by
  letI : ComplementedLattice (LieSubmodule ℝ RealSl2 V) :=
    complementedLattice_of_sSup_atoms_eq_top (book_lieSubmodule_atoms_span (V := V))
  exact exists_isCompl U

end CodexAIGC.MixedHodge.Sl2Lefschetz
