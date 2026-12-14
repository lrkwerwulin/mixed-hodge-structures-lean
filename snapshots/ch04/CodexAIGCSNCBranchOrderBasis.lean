import CodexAIGCSNCActiveBranchCoordinates
import CodexAIGCCh04DivisorialLogCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators

namespace CodexAIGC.SNCBranchOrderBasis

open CategoryTheory TopologicalSpace Opposite Algebra.GrothendieckGroup
  MixedHodge.PetersSteenbrink.Ch04 SNCPuncturedPolydiskCharts
  DivisorialBranchOrder DivisorialNormalizationOrders DivisorialOrderMorphism
  NormalizationOrderLifting

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {x : X.space} (c : AdaptedChart D.component x)

def branchIndex (i : ↥(activeCoordinates D c)) : Fin c.branches :=
  ⟨i.val.val, (Finset.mem_filter.1 i.property).2.1⟩

theorem cast_branchIndex (i : ↥(activeCoordinates D c)) :
    Fin.castLE c.branches_le (branchIndex D c i) = i.val := Fin.ext rfl

theorem branchIndex_injective : Function.Injective (branchIndex D c) := by
  intro i j h
  apply Subtype.ext
  rw [← cast_branchIndex D c i, ← cast_branchIndex D c j, h]

/-- The integer combination of the actual holomorphic coordinate generators
of the branches passing through the center of the specified chart. -/
def groupClass (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (n : ↥(activeCoordinates D c) → ℤ) : DivisorialGroupRaw D W :=
  ∑ i : ↥(activeCoordinates D c), n i •
    Additive.ofMul (of (DivisorialCoordinateOrders.branch c W hW (branchIndex D c i)))

private theorem order_at_label {W : Opens X.space} (m : divisorialSubmonoid D W)
    (y : over D W) (i : Fin D.count) (hi : label D y.val = i) :
    orderSection D W m y =
      (order D W m i ⟨map D y.val,y.property,hi ▸ label_member D y.val⟩ : ℤ) := by
  subst i
  rfl

theorem evaluate (W : Opens X.space) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (n : ↥(activeCoordinates D c) → ℤ) (y : over D W) (j : Fin c.branches)
    (hj : label D y.val = c.label j) :
    completedOrder D W (groupClass D c W hW n) y =
      ∑ i : ↥(activeCoordinates D c), if branchIndex D c i = j then n i else 0 := by
  classical
  let ev : LocallyConstant (over D W) ℤ →ₗ[ℤ] ℤ :=
    { toFun := fun f => f y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : OnComponent D W (c.label j) := ⟨map D y.val,y.property,hj ▸ label_member D y.val⟩
  change ev (completedOrder D W (groupClass D c W hW n)) = _
  rw [groupClass, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, completedOrder_of]
  change n i • (orderSection D W (DivisorialCoordinateOrders.branch c W hW (branchIndex D c i)) y) = _
  rw [order_at_label D _ y _ hj, show (⟨map D y.val,y.property,hj ▸ label_member D y.val⟩ :
    OnComponent D W (c.label j)) = q from rfl, DivisorialCoordinateOrders.order_branch c W hW]
  by_cases hi : branchIndex D c i = j
  · simp [hi]
  · simp [hi, Ne.symm hi]

/-- A normalization order section is the order of a combination of the active
branch coordinates in the prescribed chart, on some neighborhood of its center. -/
theorem locally_represents {V : Opens X.space} (s : LocallyConstant (over D V) ℤ)
    (hx : x ∈ V) :
    ∃ (W : Opens X.space) (hWV : W ≤ V) (hW : (W : Set X.space) ⊆ c.chart.val.source),
      x ∈ W ∧ ∃ n : ↥(activeCoordinates D c) → ℤ,
        completedOrder D W (groupClass D c W hW n) = ((orderSheaf D).obj.map (homOfLE hWV).op) s := by
  classical
  let O : Opens X.space := ⟨c.chart.val.source,c.chart.val.open_source⟩
  obtain ⟨W,hWV,hxW,hWO,huniform⟩ := uniform_neighborhood D s ⟨x,hx⟩ O c.contains
  let n (i : ↥(activeCoordinates D c)) := values D s ⟨x,hx⟩ (c.label (branchIndex D c i))
  refine ⟨W,hWV,hWO,hxW,n,?_⟩
  apply LocallyConstant.ext
  intro y
  let i := label D y.val
  obtain ⟨j,hj,_⟩ := (c.component_equation i (map D y.val) (hWO y.property)).1
    (label_member D y.val)
  have hlabel : label D y.val = c.label j := hj.symm
  change completedOrder D W (groupClass D c W hWO n) y = s ⟨y.val,hWV y.property⟩
  rw [evaluate D c W hWO n y j hlabel, huniform y, hlabel]
  by_cases hz : c.chart.val x (Fin.castLE c.branches_le j) = 0
  · let k : ↥(activeCoordinates D c) := ⟨Fin.castLE c.branches_le j,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt, hz⟩⟩
    have hk : branchIndex D c k = j := Fin.ext rfl
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [hk, ↓reduceIte, n]
    · intro l _ hl
      have hne : branchIndex D c l ≠ j := fun he =>
        hl ((branchIndex_injective D c) (he.trans hk.symm))
      exact if_neg hne
  · have hx' : x ∉ D.component (c.label j) := by
      intro h
      obtain ⟨k, hk, he⟩ := (c.component_equation (c.label j) x c.contains).1 h
      have := c.label.injective hk
      subst k
      exact hz he
    rw [values, dif_neg hx']
    apply Finset.sum_eq_zero
    intro l _
    apply if_neg
    intro he
    have hz' := (Finset.mem_filter.1 l.property).2.2
    apply hz
    simpa only [← he, cast_branchIndex D c] using hz'

#print axioms evaluate
#print axioms locally_represents

end CodexAIGC.SNCBranchOrderBasis
