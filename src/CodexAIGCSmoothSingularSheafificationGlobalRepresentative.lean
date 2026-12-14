import CodexAIGCLabelledLocalCochainRestriction
import CodexAIGCOpenCoverLocallyFiniteShrinking
import CodexAIGCRealSheafificationRepresentativeGerms
import CodexAIGCSmoothSingularIntegrationSheafification

/-! A genuine global representative for a section of smooth singular
cochain sheafification, assembled from local representatives and a
locally finite closure-shrunk cover. No global lifting conclusion is input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Topology
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [ParacompactSpace M] [NormalSpace M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma smoothSingularSheafificationUnit_global_surjective (n : ℕ) :
    Function.Surjective
      ((toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((smoothSingularPresheafComplex (M := M) I).X n)).app (op ⊤)) := by
  classical
  let F := (smoothSingularPresheafComplex (M := M) I).X n
  let G : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M) := sheafify (Opens.grothendieckTopology (TopCat.of M)) F
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  intro s
  have hl := fun x : M => realSheafificationSection_localRepresentative F ⊤ s x
    (show x ∈ (⊤ : Opens M) from trivial)
  choose U hUt hxU a ha using hl
  have hUcover : ∀ x : M, ∃ j, x ∈ U j := fun x => ⟨x, hxU x⟩
  obtain ⟨V, hVcover, hVfinite, hVU⟩ := openCover_locallyFinite_closure_shrink U hUcover
  let c := labelledLocalCochain I U V hVcover n a
  let t := (((smoothSingularCochainPullback I I (Subtype.val : (⊤ : Opens M) → M)
    contMDiff_subtype_val).f n).hom) c
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.section_ext
    ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj F)
  intro x hx
  obtain ⟨A, hxA, L, hLf, hLabels⟩ :=
    locallyFinite_shrunk_labels (fun j => (U j : Set M))
      (fun j => (V j : Set M)) hVfinite hVU x
  let T : Set M := {j | j ∈ L ∧ x ∈ U j}
  have hTf : T.Finite := hLf.subset fun j hj => hj.1
  letI : Fintype T := hTf.fintype
  have hSame : ∀ j : T,
      F.germ (U j.1) x j.2.2 (a j.1) = F.germ (U x) x (hxU x) (a x) := by
    intro j
    exact realSheafification_representative_germs F ⊤ (U j.1) (U x)
      (hUt j.1) (hUt x) x j.2.2 (hxU x) s (a j.1) (a x) (ha j.1) (ha x)
  obtain ⟨B, hxB, hBUx, hBU, he⟩ := realPresheaf_finite_germ_comparison F x
    (fun j : T => U j.1) (fun j => j.2.2) (U x) (hxU x)
    (fun j => a j.1) (a x) hSame
  let W := A ⊓ B
  have hxW : x ∈ W := ⟨hxA, hxB⟩
  have hWB : W ≤ B := inf_le_right
  have hWU : ∀ j, j ∈ T → W ≤ U j :=
    fun j hj => hWB.trans (hBU ⟨j, hj⟩)
  let β := F.map (homOfLE (hWB.trans hBUx)).op (a x)
  have hcmp : ∀ j (hj : j ∈ T),
      (((smoothSingularCochainPullback I I (Opens.inclusion (hWU j hj))
        (contMDiff_inclusion (hWU j hj))).f n).hom) (a j) = β := by
    intro j hj
    have hh := congrArg (fun z => F.map (homOfLE hWB).op z) (he ⟨j, hj⟩)
    change ((F.map (homOfLE (hBU ⟨j, hj⟩)).op ≫ F.map (homOfLE hWB).op).hom) (a j) =
      ((F.map (homOfLE hBUx).op ≫ F.map (homOfLE hWB).op).hom) (a x) at hh
    rw [← F.map_comp, ← F.map_comp] at hh
    exact hh
  have hcW := labelledLocalCochain_restriction I U V hVcover n a W
    (fun j => j ∈ T) hWU
    (fun y hy j hyj => hLabels y hy.1 j hyj) β hcmp
  have htW : F.map (homOfLE (show W ≤ ⊤ from le_top)).op t = β := by
    change (((smoothSingularCochainPullback I I
      (Opens.inclusion (show W ≤ ⊤ from le_top))
      (contMDiff_inclusion (show W ≤ ⊤ from le_top))).f n).hom) t = β
    have hf := smoothSingularCochainPullback_comp I I I
      (Opens.inclusion (show W ≤ ⊤ from le_top))
      (contMDiff_inclusion (show W ≤ ⊤ from le_top))
      (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val
    have hh := congrArg (fun f => (f.f n).hom c) hf
    exact hh.symm.trans hcW
  have hunitW : G.map (homOfLE (show W ≤ ⊤ from le_top)).op (η.app (op ⊤) t) =
      G.map (homOfLE (show W ≤ ⊤ from le_top)).op s := by
    have hn := congrArg (fun f => f.hom t)
      (η.naturality (homOfLE (show W ≤ ⊤ from le_top)).op)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    have htTyped : (F.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom t = β := htW
    rw [htTyped] at hn
    have hn' := congrArg (fun f => f.hom (a x))
      (η.naturality (homOfLE (hWB.trans hBUx)).op)
    have hs' := congrArg (fun z => G.map (homOfLE (hWB.trans hBUx)).op z) (ha x)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn hn'
    change (G.map (homOfLE (hWB.trans hBUx)).op).hom ((η.app (op (U x))).hom (a x)) =
      (G.map (homOfLE (hUt x)).op ≫ G.map (homOfLE (hWB.trans hBUx)).op).hom s at hs'
    rw [← G.map_comp] at hs'
    have htop : (homOfLE (hUt x)).op ≫ (homOfLE (hWB.trans hBUx)).op =
        (homOfLE (show W ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
    rw [htop] at hs'
    exact hn.symm.trans (hn'.trans hs')
  have hg := congrArg (fun z => G.germ W x hxW z) hunitW
  change G.germ ⊤ x hx ((η.app (op ⊤)) t) = G.germ ⊤ x hx s
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hg
  exact hg

end CodexAIGC.MixedHodge.SmoothSingular
