import CodexAIGCKoszulOpenStalkHomology
import CodexAIGCPetersSteenbrinkCh04Sec04Infinity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex

namespace CodexAIGC.KoszulOpenStages

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open KoszulOpenStalkHomology SheafFilteredQuasiIsoDetection

variable {X : AnalyticManifold}

private theorem rankOne_mono_isIso {A B : ModuleCat ℚ} (f : A ⟶ B) [Mono f]
    (a : A ≅ ModuleCat.of ℚ ℚ) (b : B ≅ ModuleCat.of ℚ ℚ) : IsIso f := by
  let g := a.inv ≫ f ≫ b.hom
  have hg : Function.Injective g := (ModuleCat.mono_iff_injective g).1 inferInstance
  have h1 : g (1 : ℚ) ≠ 0 := by
    intro h
    exact one_ne_zero (hg (h.trans (map_zero g.hom).symm))
  have hs : Function.Surjective g := by
    intro y
    change ℚ at y
    refine ⟨y / g (1 : ℚ), ?_⟩
    change g.hom (y / g.hom (1 : ℚ)) = y
    calc
      _ = g.hom ((y / g.hom (1 : ℚ)) • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
      _ = y := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1]
  haveI : Epi g := (ModuleCat.epi_iff_surjective g).2 hs
  haveI : IsIso g := isIso_of_mono_of_epi g
  have he : f = a.hom ≫ g ≫ b.inv := by simp [g, Category.assoc]
  rw [he]
  infer_instance

private theorem stage_mono (D : SimpleNormalCrossingDivisor X) {p q : ℕ} (j : p ⟶ q) :
    Mono ((koszulDiagram D).map j) := by
  letI : Mono (colimit.ι (koszulDiagram D) p) := koszulToInfinity_mono D p
  exact mono_of_mono_fac (colimit.w (koszulDiagram D) j)

private theorem homologyπ_isIso (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    IsIso ((koszulComplex D p).homologyπ 0) := by
  apply ((koszulComplex D p).sc 0).isIso_homologyπ
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  change (koszulComplex D p).d _ 0 = 0
  rw [hprev]
  exact (negative_term_isZero D p (-1) (by decide)).eq_of_src _ _

private theorem bottom_homology_mono (D : SimpleNormalCrossingDivisor X)
    {p q : ℕ} (j : p ⟶ q) :
    Mono (homologyMap ((koszulDiagram D).map j) 0) := by
  let f := (koszulDiagram D).map j
  letI : Mono f := stage_mono D j
  letI : IsIso ((koszulComplex D p).homologyπ 0) := homologyπ_isIso D p
  letI : IsIso ((koszulComplex D q).homologyπ 0) := homologyπ_isIso D q
  haveI : Mono ((koszulComplex D p).homologyπ 0 ≫ homologyMap f 0) := by
    rw [homologyπ_naturality]
    change Mono (cyclesMap f 0 ≫ (koszulComplex D q).homologyπ 0)
    infer_instance
  change Mono (homologyMap f 0)
  have h := IsIso.inv_hom_id_assoc ((koszulComplex D p).homologyπ 0) (homologyMap f 0)
  rw [← h]
  infer_instance

/-- At every point of the complement the original finite-stage transition induces
an isomorphism on every homology stalk. -/
theorem transition_homology_isIso (D : SimpleNormalCrossingDivisor X)
    (x : X.space) (hx : x ∈ D.openComplement) {p q : ℕ} (j : p ⟶ q) (i : ℤ) :
    IsIso ((stalk ℚ X.space x).map (homologyMap ((koszulDiagram D).map j) i)) := by
  let G := stalk ℚ X.space x
  by_cases h : i = 0
  · subst i
    letI := bottom_homology_mono D j
    exact rankOne_mono_isIso (G.map (homologyMap ((koszulDiagram D).map j) 0))
      (bottomIso D p x) (bottomIso D q x)
  · let a := nonzero_isZero D p x hx i h
    let b := nonzero_isZero D q x hx i h
    have he := a.eq_of_src (G.map (homologyMap ((koszulDiagram D).map j) i)) (a.iso b).hom
    rw [he]
    infer_instance

#print axioms transition_homology_isIso

end CodexAIGC.KoszulOpenStages
