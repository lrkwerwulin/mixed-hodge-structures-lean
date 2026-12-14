import CodexAIGCRealSheafificationLocalRepresentatives
import Mathlib.Topology.Sheaves.Stalks

/-! The actual real-module sheafification unit has precisely the
locally-zero kernel: its section is zero exactly when every point has
an open restriction on which the original presheaf section is zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma realSheafificationUnit_zero_iff_local_restrictions
    (F : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) (U : Opens M)
    (s : F.obj (op U)) :
    ((toSheafify (Opens.grothendieckTopology (TopCat.of M)) F).app (op U)) s = 0 ↔
      ∀ x : M, x ∈ U → ∃ (V : Opens M) (hVU : V ≤ U),
        x ∈ V ∧ F.map (homOfLE hVU).op s = 0 := by
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  let G : TopCat.Sheaf (ModuleCat ℝ) (TopCat.of M) :=
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat ℝ)).obj F
  constructor
  · intro hs x hx
    letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      (X := TopCat.of M) x (ModuleCat ℝ) F
    have hinj := (ModuleCat.mono_iff_injective
      ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map η)).mp
        inferInstance
    have hg : F.germ U x hx s = F.germ U x hx 0 := by
      apply hinj
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply,hs,map_zero]
      simp only [map_zero]
    obtain ⟨V,hxV,iVU,iVU',he⟩ := F.germ_eq x hx hx s 0 hg
    refine ⟨V,leOfHom iVU,hxV,?_⟩
    have hi : iVU = homOfLE (leOfHom iVU) := Subsingleton.elim _ _
    rw [←hi]
    simpa only [map_zero] using he
  · intro hs
    apply TopCat.Presheaf.section_ext G
    intro x hx
    obtain ⟨V,hVU,hxV,hv⟩ := hs x hx
    have he := ConcreteCategory.congr_hom (η.naturality (homOfLE hVU).op) s
    change (η.app (op V)) (F.map (homOfLE hVU).op s) =
      G.presheaf.map (homOfLE hVU).op ((η.app (op U)) s) at he
    rw [hv,map_zero] at he
    calc
      G.presheaf.germ U x hx ((η.app (op U)) s) =
          G.presheaf.germ V x hxV
            (G.presheaf.map (homOfLE hVU).op ((η.app (op U)) s)) :=
        (G.presheaf.germ_res_apply (homOfLE hVU) x hxV _).symm
      _ = G.presheaf.germ V x hxV 0 := congrArg (G.presheaf.germ V x hxV) he.symm
      _ = G.presheaf.germ U x hx 0 := by rw [map_zero,map_zero]

end CodexAIGC.MixedHodge.SmoothSingular
