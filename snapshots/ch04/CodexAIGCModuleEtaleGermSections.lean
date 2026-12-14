import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Filter TopologicalSpace Opposite
open scoped Topology

namespace CodexAIGC.ModuleEtaleSpace

variable {X : TopCat.{0}} (F : X.Presheaf (ModuleCat.{0} ℚ))

/-- A map into the étalé space converges if its base converges and it is
eventually represented by one section whose germ represents the limit. -/
theorem tendsto_of_eventually_germ {ι : Type*} {l : Filter ι}
    {a : ι → F.EtaleSpace} {z : F.EtaleSpace}
    (hbase : Tendsto (fun i => (a i).base) l (𝓝 z.base))
    {U : Opens X} (hz : z.base ∈ U) (s : F.obj (op U))
    (hs : F.germ U z.base hz s = z.germ)
    (ha : ∀ᶠ i in l, ∃ hi : (a i).base ∈ U, (a i).germ = F.germ U (a i).base hi s) :
    Tendsto a l (𝓝 z) := by
  simp only [nhds_generateFrom, tendsto_iInf, mem_setOf_eq, tendsto_principal]
  rintro _ ⟨hmem, V, t, rfl⟩
  simp only [mem_setOf_eq] at hmem
  obtain ⟨hzV, ht⟩ := hmem
  obtain ⟨W, hzW, iU, iV, hres⟩ := F.germ_eq z.base hz hzV s t (hs.trans ht)
  have hW : ∀ᶠ i in l, (a i).base ∈ W := hbase.eventually (W.isOpen.mem_nhds hzW)
  filter_upwards [ha, hW] with i hi hiW
  obtain ⟨hiU, hia⟩ := hi
  exact ⟨iV.le hiW, hia.trans (F.germ_ext W hiW iU iV hres)⟩

/-- A section gives a continuous germ map over its domain. -/
theorem continuous_germ_section {ι : Type*} [TopologicalSpace ι] {a : ι → X}
    (ha : Continuous a) {U : Opens X} (hU : ∀ i, a i ∈ U) (s : F.obj (op U)) :
    Continuous (fun i => (⟨a i, F.germ U (a i) (hU i) s⟩ : F.EtaleSpace)) := by
  rw [continuous_iff_continuousAt]
  intro i
  exact tendsto_of_eventually_germ F ha.continuousAt (hU i) s rfl
    (Eventually.of_forall fun j => ⟨hU j, rfl⟩)

/-- Pointwise sums of continuous lifts over a common base map are continuous. -/
theorem continuous_lift_add {ι : Type*} [TopologicalSpace ι] {x : ι → X}
    (hx : Continuous x) {a b : ∀ i, F.stalk (x i)}
    (ha : Continuous (fun i => (⟨x i, a i⟩ : F.EtaleSpace)))
    (hb : Continuous (fun i => (⟨x i, b i⟩ : F.EtaleSpace))) :
    Continuous (fun i => (⟨x i, a i + b i⟩ : F.EtaleSpace)) := by
  rw [continuous_iff_continuousAt]
  intro i
  obtain ⟨U, _, s, hs⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
    (ha.continuousAt (x := i))
  obtain ⟨V, _, t, ht⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
    (hb.continuousAt (x := i))
  obtain ⟨hiU, hsi⟩ := mem_of_mem_nhds hs
  obtain ⟨hiV, hti⟩ := mem_of_mem_nhds ht
  let W := U ⊓ V
  let u : W ⟶ U := homOfLE inf_le_left
  let v : W ⟶ V := homOfLE inf_le_right
  let st := F.map u.op s + F.map v.op t
  have hsum (j : ι) (hj : x j ∈ W) :
      F.germ W (x j) hj st = F.germ U (x j) (u.le hj) s + F.germ V (x j) (v.le hj) t := by
    exact (map_add (F.germ W (x j) hj).hom _ _).trans
      (congrArg₂ (· + ·) (F.germ_res_apply u (x j) hj s) (F.germ_res_apply v (x j) hj t))
  refine tendsto_of_eventually_germ F (a := fun j => ⟨x j, a j + b j⟩)
    (z := ⟨x i, a i + b i⟩) hx.continuousAt (U := W) ⟨hiU, hiV⟩ st ?_ ?_
  · exact (hsum i ⟨hiU, hiV⟩).trans (congrArg₂ (· + ·) hsi.symm hti.symm)
  · filter_upwards [hs, ht] with j hjU hjV
    obtain ⟨hjU, hsj⟩ := hjU
    obtain ⟨hjV, htj⟩ := hjV
    exact ⟨⟨hjU, hjV⟩, (congrArg₂ (· + ·) hsj htj).trans (hsum j ⟨hjU, hjV⟩).symm⟩

/-- A fixed scalar preserves continuity of lifts over a common base map. -/
theorem continuous_lift_smul {ι : Type*} [TopologicalSpace ι] {x : ι → X}
    (hx : Continuous x) {a : ∀ i, F.stalk (x i)}
    (ha : Continuous (fun i => (⟨x i, a i⟩ : F.EtaleSpace))) (r : ℚ) :
    Continuous (fun i => (⟨x i, r • a i⟩ : F.EtaleSpace)) := by
  rw [continuous_iff_continuousAt]
  intro i
  obtain ⟨U, _, s, hs⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
    (ha.continuousAt (x := i))
  obtain ⟨hi, hsi⟩ := mem_of_mem_nhds hs
  refine tendsto_of_eventually_germ F (a := fun j => ⟨x j, r • a j⟩)
    (z := ⟨x i, r • a i⟩) hx.continuousAt (U := U) hi (r • s) ?_ ?_
  · exact (map_smul (F.germ U (x i) hi).hom r s).trans (congrArg (r • ·) hsi.symm)
  · filter_upwards [hs] with j hj
    obtain ⟨hj, hsj⟩ := hj
    exact ⟨hj, (congrArg (r • ·) hsj).trans (map_smul (F.germ U (x j) hj).hom r s).symm⟩

#print axioms continuous_lift_add
#print axioms continuous_lift_smul

#print axioms tendsto_of_eventually_germ
#print axioms continuous_germ_section

end CodexAIGC.ModuleEtaleSpace
