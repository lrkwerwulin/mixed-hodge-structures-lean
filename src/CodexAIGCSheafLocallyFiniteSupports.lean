import CodexAIGCSheafLocallyFiniteSum
import Mathlib.Topology.LocallyFinite

/-! Topological local finiteness of actual support sets supplies the finite
local index sets needed for summing sections. Vanishing off the support is
a support condition, not a global-sum or global-lifting assertion. -/
noncomputable section
open CategoryTheory TopCat TopologicalSpace Opposite Filter
open scoped Topology
namespace CodexAIGC.MixedHodge.SheafLocallyFiniteSum
universe u
variable {X : TopCat.{u}} {ι : Type u}

theorem locallyFinite_support_neighborhood (K : ι → Set X)
    (hK : LocallyFinite K) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ indices : Finset ι,
      ∀ i ∉ indices, Disjoint (U : Set X) (K i) := by
  classical
  obtain ⟨t,ht,hfinite⟩ := hK x
  obtain ⟨v,hvt,hv,hx⟩ := mem_nhds_iff.mp ht
  refine ⟨⟨v,hv⟩,hx,hfinite.toFinset,?_⟩
  intro i hi
  apply Set.disjoint_left.mpr
  intro y hyv hyK
  have hit : i ∈ {i | (K i ∩ t).Nonempty} := ⟨y,hyK,hvt hyv⟩
  exact hi (hfinite.mem_toFinset.mpr hit)

theorem exists_sum_of_locally_finite_supports
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (s : ι → F.obj.obj (op (⊤ : Opens X)))
    (K : ι → Set X) (hK : LocallyFinite K)
    (hvanish : ∀ i (U : Opens X), Disjoint (U : Set X) (K i) →
      F.obj.map (homOfLE (le_top : U ≤ ⊤)).op (s i) = 0) :
    ∃ (U : X → Opens X) (indices : X → Finset ι)
      (total : F.obj.obj (op (⊤ : Opens X))),
      (∀ x, x ∈ U x) ∧
      ∀ x, F.obj.map (homOfLE (le_top : U x ≤ ⊤)).op total =
        ∑ i ∈ indices x,
          F.obj.map (homOfLE (le_top : U x ≤ ⊤)).op (s i) := by
  classical
  choose U hx indices hdisjoint using locallyFinite_support_neighborhood K hK
  have hcover : (⊤ : Opens X) ≤ iSup U := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hx x⟩
  have hz : ∀ x i, i ∉ indices x →
      F.obj.map (homOfLE (le_top : U x ≤ ⊤)).op (s i) = 0 := by
    intro x i hi
    exact hvanish i (U x) (hdisjoint x i hi)
  obtain ⟨total,ht,_⟩ := exists_locally_finite_sum F s U hcover indices hz
  exact ⟨U,indices,total,hx,ht⟩

end CodexAIGC.MixedHodge.SheafLocallyFiniteSum
