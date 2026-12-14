import CodexAIGCRealSheafificationLocalRepresentatives

/-! Finitely many presheaf sections with the same actual germ agree on
one common open neighborhood. No simultaneous restriction equality is input. -/
noncomputable section
open scoped Topology
open CategoryTheory TopologicalSpace Opposite Filter
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M J : Type} [TopologicalSpace M] [Finite J]

lemma realPresheaf_finite_germ_comparison
    (F : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M))
    (x : M) (U : J → Opens M) (hxU : ∀ j, x ∈ U j)
    (V : Opens M) (hxV : x ∈ V)
    (s : ∀ j, F.obj (op (U j))) (t : F.obj (op V))
    (hg : ∀ j, F.germ (U j) x (hxU j) (s j) = F.germ V x hxV t) :
    ∃ (W : Opens M) (_hxW : x ∈ W) (hWV : W ≤ V)
      (hWU : ∀ j, W ≤ U j),
      ∀ j, F.map (homOfLE (hWU j)).op (s j) =
        F.map (homOfLE hWV).op t := by
  classical
  choose A hxA aU aV he using fun j => F.germ_eq x (hxU j) hxV (s j) t (hg j)
  have hall : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ A j :=
    Filter.eventually_all.mpr fun j => (A j).isOpen.mem_nhds (hxA j)
  have hn : {y | y ∈ V ∧ ∀ j, y ∈ A j} ∈ 𝓝 x :=
    Filter.inter_mem ((V.isOpen.mem_nhds hxV)) hall
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.mp hn
  let W : Opens M := ⟨O, hOo⟩
  have hWV : W ≤ V := fun y hy => (hO hy).1
  have hWA : ∀ j, W ≤ A j := fun j y hy => (hO hy).2 j
  have hWU : ∀ j, W ≤ U j := fun j => (hWA j).trans (leOfHom (aU j))
  refine ⟨W, hxO, hWV, hWU, fun j => ?_⟩
  have h := congrArg (fun z => F.map (homOfLE (hWA j)).op z) (he j)
  change ((F.map (aU j).op ≫ F.map (homOfLE (hWA j)).op).hom) (s j) =
    ((F.map (aV j).op ≫ F.map (homOfLE (hWA j)).op).hom) t at h
  rw [← F.map_comp, ← F.map_comp] at h
  have hu : (aU j).op ≫ (homOfLE (hWA j)).op = (homOfLE (hWU j)).op := Subsingleton.elim _ _
  have hv : (aV j).op ≫ (homOfLE (hWA j)).op = (homOfLE hWV).op := Subsingleton.elim _ _
  rw [hu, hv] at h
  exact h

end CodexAIGC.MixedHodge.SmoothSingular
