import CodexAIGCPermutedAdaptedChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.SubsetAdaptedChart
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

def index : Fin I.card ≃ I :=
  ((Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))).symm

structure Data (x : X.space) where
  adapted : AdaptedChart D.component x
  enough : I.card ≤ adapted.branches
  first_labels : ∀ j : Fin I.card, adapted.label (Fin.castLE enough j) = (index D I j).val

theorem exists_data (x : X.space) (hx : ∀ j ∈ I, x ∈ D.component j) : Nonempty (Data D I x) := by
  let c := Classical.choice (D.adapted x)
  have he (j : Fin I.card) : ∃ a : Fin c.branches, c.label a = (index D I j).val := by
    obtain ⟨a,ha,hz⟩ := (c.component_equation _ x c.contains).mp
      (hx _ (index D I j).property)
    exact ⟨a,ha⟩
  choose a ha using he
  have hi : Function.Injective a := by
    intro j k hjk
    apply (index D I).injective
    apply Subtype.ext
    exact (ha j).symm.trans ((congrArg c.label hjk).trans (ha k))
  let emb : Fin I.card ↪ Fin c.branches := ⟨a,hi⟩
  have hk : I.card ≤ c.branches := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a hi
  obtain ⟨s,hs⟩ := FiniteBranchPermutation.exists_ordered hk emb
  refine ⟨{adapted := PermutedAdaptedChart.chart c s,enough := hk,first_labels := ?_}⟩
  intro j
  change c.label (s (Fin.castLE hk j)) = (index D I j).val
  rw [hs j]
  exact ha j

def data (x : X.space) (hx : ∀ j ∈ I, x ∈ D.component j) : Data D I x :=
  Classical.choice (exists_data D I x hx)

theorem equation (x : X.space) (c : Data D I x) (y : X.space)
    (hy : y ∈ c.adapted.chart.val.source) :
    (∀ j ∈ I, y ∈ D.component j) ↔
      ∀ j : Fin I.card,
        c.adapted.chart.val y (Fin.castLE (c.enough.trans c.adapted.branches_le) j) = 0 := by
  constructor
  · intro h j
    obtain ⟨a,ha,hz⟩ := (c.adapted.component_equation _ y hy).mp
      (h _ (index D I j).property)
    have he : a = Fin.castLE c.enough j :=
      c.adapted.label.injective (ha.trans (c.first_labels j).symm)
    have hcast : Fin.castLE c.adapted.branches_le (Fin.castLE c.enough j) =
        Fin.castLE (c.enough.trans c.adapted.branches_le) j := by
      apply Fin.ext
      rfl
    rw [he,hcast] at hz
    exact hz
  · intro h j hj
    let k := (index D I).symm ⟨j,hj⟩
    apply (c.adapted.component_equation j y hy).mpr
    refine ⟨Fin.castLE c.enough k,?_,h k⟩
    have he := c.first_labels k
    simpa only [k,Equiv.apply_symm_apply] using he

end CodexAIGC.SubsetAdaptedChart
