import CodexAIGCSmoothModuleWeightedExtension
import CodexAIGCSheafLocallyFiniteLift
import CodexAIGCSheafLocallyFiniteSupports

/-! A genuine smooth partition of unity patches local lifts of a morphism
of smooth-function module sheaves into a global lift. The local lift and
subordinate-partition inputs are geometric data; global surjectivity and
acyclicity are not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open CategoryTheory TopCat TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem exists_global_lift_of_smooth_partition {ι : Type}
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)} (f : A ⟶ B)
    (y : B.val.obj (op (⊤ : Opens M))) (U : ι → Opens M)
    (ρ : SmoothPartitionOfUnity ι I M Set.univ)
    (hsub : ρ.IsSubordinate (fun i => (U i : Set M)))
    (hloc : ∀ i, ∃ s : A.val.obj (op (U i)),
      f.val.app (op (U i)) s = B.val.map (homOfLE (le_top : U i ≤ ⊤)).op y) :
    ∃ t : A.val.obj (op (⊤ : Opens M)), f.val.app (op ⊤) t = y := by
  classical
  choose s hs using hloc
  choose t ht hzero using fun i =>
    exists_smooth_weighted_lift I f y (U i) (ρ i) (hsub i) (s i) (hs i)
  let K : ι → Set M := fun i => tsupport (ρ i : M → ℝ)
  have hK : LocallyFinite K := ρ.toPartitionOfUnity.locallyFinite_tsupport
  choose V hx indices hd using
    SheafLocallyFiniteSum.locallyFinite_support_neighborhood (X := TopCat.of M) K hK
  have hcover : (⊤ : Opens (TopCat.of M)) ≤ iSup V := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hx x⟩
  have hz : ∀ x i, i ∉ indices x →
      A.val.map (homOfLE (le_top : V x ≤ ⊤)).op (t i) = 0 := by
    intro x i hi
    let Z : Opens M := ⟨(K i)ᶜ,(isClosed_tsupport (ρ i : M → ℝ)).isOpen_compl⟩
    have hvz : V x ≤ Z := by
      intro z hz
      exact fun hk => Set.disjoint_left.mp (hd x i hi) hz hk
    have hc := SheafLocallyFiniteSum.restriction_comp
      (X := TopCat.of M) ((SheafOfModules.toSheaf _).obj A) hvz le_top (t i)
    change A.val.map (homOfLE hvz).op (A.val.map (homOfLE (le_top : Z ≤ ⊤)).op (t i)) =
      A.val.map (homOfLE (le_top : V x ≤ ⊤)).op (t i) at hc
    rw [← hc]
    rw [hzero i]
    exact map_zero _
  apply SheafLocallyFiniteSum.exists_global_lift_of_locally_finite_sections
    ((SheafOfModules.toSheaf _).map f) y t V hcover indices hz
  intro x
  change (∑ i ∈ indices x,
      f.val.app (op (V x)) (A.val.map (homOfLE (le_top : V x ≤ ⊤)).op (t i))) =
    B.val.map (homOfLE (le_top : V x ≤ ⊤)).op y
  have hterm (i : ι) : f.val.app (op (V x))
      (A.val.map (homOfLE (le_top : V x ≤ ⊤)).op (t i)) =
      (smoothFunctionRingSheaf I).obj.map (homOfLE (le_top : V x ≤ ⊤)).op
        (smoothFunctionOnOpen I ⊤ (ρ i)) •
          B.val.map (homOfLE (le_top : V x ≤ ⊤)).op y := by
    rw [smoothModuleHom_restriction I f le_top, ht i, B.val.map_smul]
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  have hsum : (∑ i ∈ indices x,
      (smoothFunctionRingSheaf (M := M) I).obj.map
        (homOfLE (le_top : V x ≤ ⊤)).op (smoothFunctionOnOpen I ⊤ (ρ i))) = 1 := by
    apply Subtype.ext
    funext z
    let ev : SmoothFunction (M := V x) I →+* ℝ := ContMDiffMap.evalRingHom z
    change ev
      (∑ i ∈ indices x, (show SmoothFunction (M := V x) I from
        (smoothFunctionRingSheaf I).obj.map (homOfLE (le_top : V x ≤ ⊤)).op
          (smoothFunctionOnOpen I ⊤ (ρ i)))) = ev 1
    rw [map_sum, map_one]
    change (∑ i ∈ indices x, ρ i (z : M)) = 1
    apply ρ.sum_finsupport' (z : M) (Set.mem_univ _)
    intro i hi
    by_contra hni
    have hnz : ρ i (z : M) ≠ 0 := (ρ.mem_finsupport _).mp hi
    exact Set.disjoint_left.mp (hd x i hni) z.property
      (subset_tsupport (ρ i : M → ℝ) hnz)
  rw [hsum,one_smul]

theorem global_sections_surjective_of_local_lifts
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)} (f : A ⟶ B)
    (hloc : ∀ (y : B.val.obj (op (⊤ : Opens M))) (x : M),
      ∃ U : Opens M, x ∈ U ∧ ∃ s : A.val.obj (op U),
        f.val.app (op U) s = B.val.map (homOfLE (le_top : U ≤ ⊤)).op y) :
    Function.Surjective (f.val.app (op (⊤ : Opens M))) := by
  intro y
  choose U hx s hs using hloc y
  have hcover : Set.univ ⊆ ⋃ x, (U x : Set M) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    isClosed_univ (fun x => (U x : Set M)) (fun x => (U x).isOpen) hcover
  exact exists_global_lift_of_smooth_partition I f y U ρ hρ (fun x => ⟨s x,hs x⟩)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms







