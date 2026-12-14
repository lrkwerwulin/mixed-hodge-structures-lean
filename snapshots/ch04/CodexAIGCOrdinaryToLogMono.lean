import CodexAIGCOrdinaryToLogComplex
import CodexAIGCSNCComplementDense
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Category.ModuleCat.EpiMono

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Filter Set TopologicalSpace Opposite
open scoped Topology

namespace CodexAIGC.OrdinaryToLogMono

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)

private theorem chart_complement_dense (c : Chart X) :
    chartDomain X V c ⊆ closure (chartDomain X (V ⊓ D.openComplement : Opens X.space) c) := by
  intro z hz
  apply mem_closure_iff.mpr
  intro W hW hzW
  let A := (c.val.source ∩ c.val ⁻¹' W) ∩ (V : Set X.space)
  have hA : IsOpen A := (c.val.isOpen_inter_preimage hW).inter V.isOpen
  have hne : A.Nonempty := by
    refine ⟨c.val.symm z, ⟨c.val.map_target hz.1, ?_⟩, interior_subset hz.2⟩
    change c.val (c.val.symm z) ∈ W
    rw [c.val.right_inv hz.1]
    exact hzW
  obtain ⟨y, hy, hyD⟩ := (SNCComplementDense.complement D).inter_open_nonempty A hA hne
  refine ⟨c.val y, hy.1.2, c.val.map_source hy.1.1, ?_⟩
  change c.val.symm (c.val y) ∈ interior ((V ⊓ D.openComplement : Opens X.space) : Set X.space)
  rw [c.val.left_inv hy.1.1, (V ⊓ D.openComplement).isOpen.interior_eq]
  exact ⟨hy.2, hyD⟩

/-- Restricting a regular form to the complement determines it throughout the
original open set. -/
theorem sections_injective (p : ℕ) : Function.Injective (ordinaryToLogSections D V p) := by
  classical
  intro a b hab
  apply Subtype.ext
  funext c z
  by_cases hz : z ∈ chartDomain X V c
  · let U := chartDomain X (V ⊓ D.openComplement : Opens X.space) c
    haveI : (𝓝[U] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (chart_complement_dense D V c hz)
    have hEq : a.val c =ᶠ[𝓝[U] z] b.val c := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have h := congrArg (fun x : LogarithmicForm D V p => x.val.val c w) hab
      change (if w ∈ U then a.val c w else 0) = (if w ∈ U then b.val c w else 0) at h
      simpa only [if_pos hw] using h
    exact tendsto_nhds_unique_of_eventuallyEq
      (a.property.2 c z hz).continuousAt.continuousWithinAt
      (b.property.2 c z hz).continuousAt.continuousWithinAt hEq
  · rw [a.property.1.1 c z hz, b.property.1.1 c z hz]

private abbrev sheafify :=
  presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)

private theorem sheafified_mono (p : ℕ)
    (u : holomorphicFormPresheaf X p ⟶ logFormPresheaf D p)
    {S T : ModuleSheaf ℂ X.space}
    (i : S ≅ (sheafify (X := X)).obj (holomorphicFormPresheaf X p))
    (j : T ≅ (sheafify (X := X)).obj (logFormPresheaf D p))
    (h : ∀ V, u.app V = ModuleCat.ofHom (ordinaryToLogSections D V.unop p)) :
    Mono (i.hom ≫ (sheafify (X := X)).map u ≫ j.inv) := by
  haveI : Mono u := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro V
    rw [h V]
    exact (ModuleCat.mono_iff_injective _).mpr (sections_injective D V.unop p)
  infer_instance

set_option maxHeartbeats 625000 in
theorem ordinaryToLog_mono : Mono (ordinaryToLog D) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hi : ComplexShape.embeddingUpNat.f p = (p : ℤ) := rfl
    simp only [ordinaryToLog, ComplexShape.Embedding.extendFunctor_map,
      HomologicalComplex.extendMap_f _ _ hi]
    refine sheafified_mono D p _ _ _ ?_
    intro V
    rfl
  · have hzero : IsZero ((holomorphicDeRham X).X n) :=
      (holomorphicDeRhamNat X).isZero_extend_X ComplexShape.embeddingUpNat n (by
        intro p hp
        change (p : ℤ) = n at hp
        exact hn (hp ▸ Int.natCast_nonneg p))
    exact hzero.mono _

#print axioms sections_injective
#print axioms ordinaryToLog_mono

end CodexAIGC.OrdinaryToLogMono

