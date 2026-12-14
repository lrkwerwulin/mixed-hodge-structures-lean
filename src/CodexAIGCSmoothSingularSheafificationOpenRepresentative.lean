import CodexAIGCRelativeLabelledLocalCochain
import CodexAIGCOpenCoverLocallyFiniteShrinking
import CodexAIGCRealSheafificationRepresentativeGerms
import CodexAIGCSmoothSingularIntegrationSheafification

/-! A genuine representative on every prescribed open domain for a section of smooth singular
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
  (I : ModelWithCorners ℝ E H)

lemma smoothSingularSheafificationUnit_sections_surjective
    (A : Opens M) [ParacompactSpace A] [NormalSpace A] (n : ℕ) :
    Function.Surjective
      ((toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((smoothSingularPresheafComplex (M := M) I).X n)).app (op A)) := by
  classical
  let F := (smoothSingularPresheafComplex (M := M) I).X n
  let G : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M) := sheafify (Opens.grothendieckTopology (TopCat.of M)) F
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  intro s
  have hl := fun x : A => realSheafificationSection_localRepresentative F A s
    (x : M) x.property
  choose U hUt hxU a ha using hl
  have hUcover : ∀ x : A, ∃ j, (x : M) ∈ U j := fun x => ⟨x, hxU x⟩
  obtain ⟨V, hVcover, hVfinite, hVU⟩ := relativeCover_shrink A U hUcover
  let t := relativeLabelledCochain I A U V hVcover n a
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.section_ext
    ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ)).obj F)
  intro x hx
  let xA : A := ⟨x, hx⟩
  obtain ⟨O, hxO, L, hLf, hLabels⟩ :=
    locallyFinite_shrunk_labels (fun j => (openInside A (U j) : Set A))
      (fun j => (V j : Set A)) hVfinite hVU xA
  let T : Set A := {j | j ∈ L ∧ x ∈ U j}
  have hTf : T.Finite := hLf.subset fun j hj => hj.1
  letI : Fintype T := hTf.fintype
  have hSame : ∀ j : T,
      F.germ (U j.1) x j.2.2 (a j.1) = F.germ (U xA) x (hxU xA) (a xA) := by
    intro j
    exact realSheafification_representative_germs F A (U j.1) (U xA)
      (hUt j.1) (hUt xA) x j.2.2 (hxU xA) s (a j.1) (a xA) (ha j.1) (ha xA)
  obtain ⟨B, hxB, hBUx, hBU, he⟩ := realPresheaf_finite_germ_comparison F x
    (fun j : T => U j.1) (fun j => j.2.2) (U xA) (hxU xA)
    (fun j => a j.1) (a xA) hSame
  let W := openImage A O ⊓ B
  have hxW : x ∈ W := ⟨(openImage_mem A O xA).2 hxO, hxB⟩
  have hWA : W ≤ A := inf_le_left.trans (openImage_le A O)
  have hWB : W ≤ B := inf_le_right
  have hWU : ∀ j, j ∈ T → W ≤ U j :=
    fun j hj => hWB.trans (hBU ⟨j, hj⟩)
  let β := F.map (homOfLE (hWB.trans hBUx)).op (a xA)
  have hcmp : ∀ j (hj : j ∈ T),
      (((smoothSingularCochainPullback I I (Opens.inclusion (hWU j hj))
        (contMDiff_inclusion (hWU j hj))).f n).hom) (a j) = β := by
    intro j hj
    have hh := congrArg (fun z => F.map (homOfLE hWB).op z) (he ⟨j, hj⟩)
    change ((F.map (homOfLE (hBU ⟨j, hj⟩)).op ≫ F.map (homOfLE hWB).op).hom) (a j) =
      ((F.map (homOfLE hBUx).op ≫ F.map (homOfLE hWB).op).hom) (a xA) at hh
    rw [← F.map_comp, ← F.map_comp] at hh
    exact hh
  have htW : F.map (homOfLE hWA).op t = β := by
    exact relativeLabelledCochain_restriction I A U V hVcover n a W hWA
      (fun j => j ∈ T) hWU
      (fun y hy j hyj => hLabels y ((openImage_mem A O y).1 hy.1) j hyj)
      β hcmp
  have hunitW : G.map (homOfLE hWA).op (η.app (op A) t) =
      G.map (homOfLE hWA).op s := by
    have hn := congrArg (fun f => f.hom t)
      (η.naturality (homOfLE hWA).op)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    have htTyped : (F.map (homOfLE hWA).op).hom t = β := htW
    rw [htTyped] at hn
    have hn' := congrArg (fun f => f.hom (a xA))
      (η.naturality (homOfLE (hWB.trans hBUx)).op)
    have hs' := congrArg (fun z => G.map (homOfLE (hWB.trans hBUx)).op z) (ha xA)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn hn'
    change (G.map (homOfLE (hWB.trans hBUx)).op).hom ((η.app (op (U xA))).hom (a xA)) =
      (G.map (homOfLE (hUt xA)).op ≫ G.map (homOfLE (hWB.trans hBUx)).op).hom s at hs'
    rw [← G.map_comp] at hs'
    have htop : (homOfLE (hUt xA)).op ≫ (homOfLE (hWB.trans hBUx)).op =
        (homOfLE hWA).op := Subsingleton.elim _ _
    rw [htop] at hs'
    exact hn.symm.trans (hn'.trans hs')
  have hg := congrArg (fun z => G.germ W x hxW z) hunitW
  change G.germ A x hx ((η.app (op A)) t) = G.germ A x hx s
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hg
  exact hg

end CodexAIGC.MixedHodge.SmoothSingular
