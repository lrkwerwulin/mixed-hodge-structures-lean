import CodexAIGCStratumImmersionGeometry
import CodexAIGCAnalyticLocalEquivalence
import CodexAIGCHolomorphicMapSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace Topology
open scoped Manifold ContDiff

namespace CodexAIGC.AnalyticOpenImmersionInverse
open MixedHodge.PetersSteenbrink.Ch04

variable {A B : AnalyticManifold} (f : A.space ⟶ B.space)
  (ho : IsOpenEmbedding f.hom) (hf : IsHolomorphicImmersion A B f)
  (hd : A.dimension = B.dimension)

private theorem identity_holomorphic (Y : AnalyticManifold) :
    IsHolomorphicMap Y Y (𝟙 Y.space) := by
  intro e g
  exact Y.analytic_transition e.val e.property g.val g.property

include hf hd in
theorem inverse_analyticAt [Nonempty A.space]
    (e : Chart A) (g : Chart B) (x : A.space)
    (he : x ∈ e.val.source) (hg : f x ∈ g.val.source) :
    AnalyticAt ℂ (fun z => e.val ((ho.toOpenPartialHomeomorph f.hom).symm (g.val.symm z)))
      (g.val (f x)) := by
  let O := ho.toOpenPartialHomeomorph f.hom
  obtain ⟨e₀, g₀, he₀, hg₀, hi₀⟩ := hf.2 x
  let P := e₀.val.symm.trans (O.trans g.val)
  have hO : (O : A.space → B.space) = f.hom := ho.toOpenPartialHomeomorph_apply _
  have hP : (P : Coordinates A → Coordinates B) = (fun z => g.val (f (e₀.val.symm z))) := by
    funext z
    change g.val (O (e₀.val.symm z)) = _
    rw [hO]
  have hs : e₀.val x ∈ P.source := by
    refine ⟨e₀.val.map_source he₀, ?_⟩
    change e₀.val.symm (e₀.val x) ∈ (O.trans g.val).source
    rw [e₀.val.left_inv he₀]
    refine ⟨?_, ?_⟩
    · change x ∈ (ho.toOpenPartialHomeomorph f.hom).source
      rw [ho.toOpenPartialHomeomorph_source]
      exact Set.mem_univ x
    · change O x ∈ g.val.source
      rw [hO]
      exact hg
  have hPg : P (e₀.val x) = g.val (f x) := by
    rw [hP]
    change g.val (f (e₀.val.symm (e₀.val x))) = g.val (f x)
    rw [e₀.val.left_inv he₀]
  have hfact := StratumImmersionGeometry.factor_derivative f (𝟙 B.space) f
    hf.1 (identity_holomorphic B) (fun _ => rfl) x e₀ g g₀ he₀ hg hg₀
  rw [hfact] at hi₀
  have hi : Function.Injective (fderiv ℂ P (e₀.val x)) := by
    rw [hP]
    intro a b hab
    apply hi₀
    exact congrArg (fderiv ℂ (fun z => g₀.val ((𝟙 B.space) (g.val.symm z)))
      (g.val (f x))) hab
  have hdim : Module.finrank ℂ (Coordinates A) = Module.finrank ℂ (Coordinates B) := by
    simpa only [Coordinates, Module.finrank_pi, Fintype.card_fin] using hd
  have hBij : Function.Bijective (fderiv ℂ P (e₀.val x)) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hi⟩
  have ha : AnalyticAt ℂ P (e₀.val x) := by
    rw [hP]
    apply hf.1 e₀ g
    refine ⟨e₀.val.map_source he₀, ?_⟩
    change f (e₀.val.symm (e₀.val x)) ∈ g.val.source
    rw [e₀.val.left_inv he₀]
    exact hg
  have hInv := AnalyticLocalEquivalence.analyticAt_symm P hs ha hBij
  rw [hPg] at hInv
  have hPt : g.val (f x) ∈ P.target := hPg ▸ P.map_source hs
  have heq : P.symm (g.val (f x)) = e₀.val x := by
    rw [← hPg, P.left_inv hs]
  have htran : AnalyticAt ℂ (fun z => e.val (e₀.val.symm z))
      (P.symm (g.val (f x))) := by
    rw [heq]
    apply A.analytic_transition e₀.val e₀.property e.val e.property
    exact ⟨e₀.val.map_source he₀, by
      change e₀.val.symm (e₀.val x) ∈ e.val.source
      rw [e₀.val.left_inv he₀]
      exact he⟩
  apply (htran.comp hInv).congr
  filter_upwards [P.open_target.mem_nhds hPt] with z hz
  have hz' : O.symm (g.val.symm z) ∈ e₀.val.source := hz.2
  exact congrArg e.val (e₀.val.left_inv hz')

include hf hd in
theorem inverse_smooth [Nonempty A.space] :
    letI := atlasChartedSpace A
    letI := atlasChartedSpace B
    ContMDiffOn (𝓘(ℝ, Coordinates B)) (𝓘(ℝ, Coordinates A)) ∞
      (ho.toOpenPartialHomeomorph f.hom).symm (Set.range f.hom) := by
  letI := atlasChartedSpace A
  letI := atlasChartedSpace B
  letI := atlasRealManifold A
  letI := atlasRealManifold B
  let O := ho.toOpenPartialHomeomorph f.hom
  apply contMDiffOn_iff.2
  refine ⟨?_, ?_⟩
  · exact ho.toOpenPartialHomeomorph_target f.hom ▸ O.continuousOn_invFun
  · intro y x
    let g : Chart B := ⟨chartAt (Coordinates B) y, chart_mem_atlas (Coordinates B) y⟩
    let e : Chart A := ⟨chartAt (Coordinates A) x, chart_mem_atlas (Coordinates A) x⟩
    have ha : AnalyticOnNhd ℂ (fun z => e.val (O.symm (g.val.symm z)))
        (g.val.target ∩ g.val.symm ⁻¹' (Set.range f.hom ∩ O.symm ⁻¹' e.val.source)) := by
      intro z hz
      obtain ⟨a, ha⟩ := hz.2.1
      have hg : f a ∈ g.val.source := ha ▸ g.val.map_target hz.1
      have he : a ∈ e.val.source := by
        have hs := hz.2.2
        change O.symm (g.val.symm z) ∈ e.val.source at hs
        rw [← ha, ho.toOpenPartialHomeomorph_left_inv] at hs
        exact hs
      have hgz : g.val (f a) = z := ha ▸ g.val.right_inv hz.1
      rw [← hgz]
      exact inverse_analyticAt f ho hf hd e g a he hg
    have h := (ha.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace (n := ∞)
    simpa [extChartAt, OpenPartialHomeomorph.extend, e, g, Function.comp_def] using h

end CodexAIGC.AnalyticOpenImmersionInverse
