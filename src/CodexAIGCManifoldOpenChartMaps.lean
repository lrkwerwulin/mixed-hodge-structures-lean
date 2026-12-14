import CodexAIGCManifoldOpenDifferentialFormSheaf

/-! Extended charts and their inverses as actual smooth maps between
native open submanifolds. Smoothness is derived from the native chart
theorems and open-domain restriction, without coordinate smoothness inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldChartSource (x₀ : M) : Opens M :=
  ⟨(extChartAt I x₀).source,isOpen_extChartAt_source x₀⟩

def manifoldChartTarget (x₀ : M) : Opens E :=
  ⟨(extChartAt I x₀).target,isOpen_extChartAt_target x₀⟩

def manifoldOpenChartMap (x₀ : M) : manifoldChartSource I x₀ → manifoldChartTarget I x₀ :=
  fun x => ⟨extChartAt I x₀ x,(extChartAt I x₀).map_source x.2⟩

def manifoldOpenChartInverse (x₀ : M) : manifoldChartTarget I x₀ → manifoldChartSource I x₀ :=
  fun z => ⟨(extChartAt I x₀).symm z,(extChartAt I x₀).map_target z.2⟩

theorem manifoldOpenChartMap_contMDiff (x₀ : M) :
    ContMDiff I 𝓘(ℝ,E) ∞ (manifoldOpenChartMap I x₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (manifoldChartTarget I x₀) _).mp
  intro x
  change ContMDiffAt I 𝓘(ℝ,E) ∞
    (fun y : manifoldChartSource I x₀ => extChartAt I x₀ (y : M)) x
  apply contMDiffAt_subtype_iff.mpr
  have hx : (x : M) ∈ (extChartAt I x₀).source := x.2
  have hx' : (x : M) ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using hx
  have hn : (chartAt H x₀).source ∈ 𝓝 (x : M) := by
    simpa only [extChartAt_source] using (isOpen_extChartAt_source (I := I) x₀).mem_nhds hx
  exact ((contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)) x
    hx').contMDiffAt hn

theorem manifoldOpenChartInverse_contMDiff (x₀ : M) :
    ContMDiff 𝓘(ℝ,E) I ∞ (manifoldOpenChartInverse I x₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (manifoldChartSource I x₀) _).mp
  intro z
  change ContMDiffAt 𝓘(ℝ,E) I ∞
    (fun y : manifoldChartTarget I x₀ => (extChartAt I x₀).symm (y : E)) z
  apply contMDiffAt_subtype_iff.mpr
  exact ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀) z z.2).contMDiffAt
    ((isOpen_extChartAt_target (I := I) x₀).mem_nhds z.2)

omit [IsManifold I ∞ M] in
theorem manifoldOpenChartInverse_left (x₀ : M) (x : manifoldChartSource I x₀) :
    manifoldOpenChartInverse I x₀ (manifoldOpenChartMap I x₀ x) = x :=
  Subtype.ext ((extChartAt I x₀).left_inv x.2)

omit [IsManifold I ∞ M] in
theorem manifoldOpenChartInverse_right (x₀ : M) (z : manifoldChartTarget I x₀) :
    manifoldOpenChartMap I x₀ (manifoldOpenChartInverse I x₀ z) = z :=
  Subtype.ext ((extChartAt I x₀).right_inv z.2)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
