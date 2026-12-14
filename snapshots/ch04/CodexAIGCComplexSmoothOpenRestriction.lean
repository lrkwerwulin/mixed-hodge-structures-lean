import CodexAIGCComplexSmoothGammaAcyclic
import Mathlib.Topology.Sheaves.Functors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.ComplexSmoothOpenRestriction

open MixedHodge.ManifoldDifferentialForms MixedHodge.NativeModuleSheaves

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

private abbrev image (U : Opens M) (W : Opens U) : Opens M :=
  (Opens.isOpenEmbedding (X := TopCat.of M) U).functor.obj W

private def toImage (U : Opens M) (W : Opens U) (x : W) : image U W :=
  ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩

private theorem mem_parent (U : Opens M) (W : Opens U) (x : image U W) :
    x.val ∈ U := by
  obtain ⟨y, _, hy⟩ := x.property
  exact hy ▸ y.property

private def fromImage (U : Opens M) (W : Opens U) (x : image U W) : W :=
  ⟨⟨x.val, mem_parent U W x⟩, by
    obtain ⟨y, hy, he⟩ := x.property
    exact (Subtype.ext he : y = ⟨x.val, mem_parent U W x⟩) ▸ hy⟩

private theorem toImage_smooth (U : Opens M) (W : Opens U) :
    ContMDiff I I ∞ (toImage U W) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) (image U W) (toImage U W)).mp
  change ContMDiff I I ∞ (fun x : W => x.val.val)
  exact (contMDiff_subtype_val (I := I) (U := U)).comp
    (contMDiff_subtype_val (I := I) (U := W))

private theorem fromImage_smooth (U : Opens M) (W : Opens U) :
    ContMDiff I I ∞ (fromImage U W) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) W (fromImage U W)).mp
  apply (ContMDiff.subtypeVal_comp_iff (I := I) (I' := I) U
    (Subtype.val ∘ fromImage U W)).mp
  exact contMDiff_subtype_val (I := I) (U := image U W)

private theorem pullback_congr {N Q : Type} [TopologicalSpace N] [TopologicalSpace Q]
    [ChartedSpace H N] [ChartedSpace H Q] [IsManifold I ∞ N] [IsManifold I ∞ Q]
    {p : ℕ} {f g : N → Q} (h : f = g) (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (a : SmoothComplexForm (M := Q) I p) :
    complexPullback I I f hf a = complexPullback I I g hg a := by
  subst g
  rfl

private def termIso (U : Opens M) (W : Opens U) (p : ℕ) :
    ModuleCat.of ℂ (SmoothComplexForm (M := image U W) I p) ≅
      ModuleCat.of ℂ (SmoothComplexForm (M := W) I p) where
  hom := ModuleCat.ofHom (complexPullbackLinear I I p (toImage U W) (toImage_smooth I U W))
  inv := ModuleCat.ofHom (complexPullbackLinear I I p (fromImage U W) (fromImage_smooth I U W))
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change complexPullback I I (fromImage U W) (fromImage_smooth I U W)
      (complexPullback I I (toImage U W) (toImage_smooth I U W) a) = a
    rw [← complexPullback_comp]
    trans complexPullback I I id contMDiff_id a
    · apply pullback_congr
      exact funext (fun x => Subtype.ext rfl)
    · exact complexPullback_id I a
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change complexPullback I I (toImage U W) (toImage_smooth I U W)
      (complexPullback I I (fromImage U W) (fromImage_smooth I U W) a) = a
    rw [← complexPullback_comp]
    trans complexPullback I I id contMDiff_id a
    · apply pullback_congr
      exact funext (fun x => Subtype.ext (Subtype.ext rfl))
    · exact complexPullback_id I a

set_option maxHeartbeats 900000 in
def presheafIso (U : Opens M) (p : ℕ) :
    (Opens.isOpenEmbedding (X := TopCat.of M) U).functor.op ⋙ ComplexSmoothPresheafResolution.presheaf (M := M) I p ≅
      ComplexSmoothPresheafResolution.presheaf (M := U) I p :=
  NatIso.ofComponents (fun W => termIso I U W.unop p) (by
    intro W V f
    let V' : Opens U := V.unop
    let W' : Opens U := W.unop
    let h : V' ≤ W' := leOfHom f.unop
    let hImage : image U V' ≤ image U W' :=
      leOfHom ((Opens.isOpenEmbedding (X := TopCat.of M) U).functor.map f.unop)
    have hI : ContMDiff I I ∞ (Opens.inclusion h : V' → W') :=
      contMDiff_inclusion (I := I) h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change complexPullback I I (toImage U V') (toImage_smooth I U V')
      (complexPullback I I (Opens.inclusion hImage) (contMDiff_inclusion hImage) a) =
      complexPullback I I (Opens.inclusion h : V' → W') hI
        (complexPullback I I (toImage U W') (toImage_smooth I U W') a)
    rw [← complexPullback_comp, ← complexPullback_comp]
    apply pullback_congr
    exact funext (fun x => Subtype.ext rfl))

/-- Pulling back the sheaf of smooth forms to an open submanifold gives
the sheaf of smooth forms on that submanifold. -/
def rawIso (U : Opens M) (p : ℕ) :
    (TopCat.Sheaf.pullback (ModuleCat ℂ) (Opens.inclusion' (X := TopCat.of M) U)).obj
        (ComplexSmoothGammaAcyclic.rawSheaf (M := M) I p) ≅
      ComplexSmoothGammaAcyclic.rawSheaf (M := U) I p :=
  ((Opens.isOpenEmbedding (X := TopCat.of M) U).sheafPullbackIso (ModuleCat ℂ)).app _ ≪≫
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat ℂ)).preimageIso
      (presheafIso I U p)

#print axioms rawIso

end CodexAIGC.ComplexSmoothOpenRestriction
