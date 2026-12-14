import CodexAIGCAnalyticOpenImmersionInverse
import CodexAIGCPetersSteenbrinkCh04GysinFoundations

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Topology TopologicalSpace
open scoped Manifold ContDiff

namespace CodexAIGC.SmoothOpenImmersionPullback
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms

variable {A B : AnalyticManifold} (f : A.space ⟶ B.space)
  (hf : IsHolomorphicMap A B f)

def toOpen (W : Opens B.space) : Opens.comap f.hom W → W :=
  fun x => ⟨f x.val, x.property⟩

include hf in
theorem smooth_toOpen (W : Opens B.space) :
    letI := atlasChartedSpace A
    letI := atlasChartedSpace B
    ContMDiff (𝓘(ℝ, Coordinates A)) (𝓘(ℝ, Coordinates B)) ∞ (toOpen f W) := by
  letI := atlasChartedSpace A
  letI := atlasChartedSpace B
  letI := atlasRealManifold A
  letI := atlasRealManifold B
  apply (ContMDiff.subtypeVal_comp_iff W _).1
  exact (MixedHodge.HolomorphicMapSmooth.smooth A B f hf).comp contMDiff_subtype_val

def linear (W : Opens B.space) (p : ℕ) :
    SmoothForms B W p →ₗ[ℂ] SmoothForms A (Opens.comap f.hom W) p := by
  letI := atlasChartedSpace A
  letI := atlasChartedSpace B
  letI := atlasRealManifold A
  letI := atlasRealManifold B
  exact complexPullbackLinear (𝓘(ℝ, Coordinates A)) (𝓘(ℝ, Coordinates B)) p
    (toOpen f W) (smooth_toOpen f hf W)

theorem restriction {V W : Opens B.space} (h : W ≤ V) (p : ℕ) (a : SmoothForms B V p) :
    linear f hf W p (smoothRestrict B h p a) =
      smoothRestrict A (show Opens.comap f.hom W ≤ Opens.comap f.hom V from fun _ hx => h hx)
        p (linear f hf V p a) := by
  letI := atlasChartedSpace A
  letI := atlasChartedSpace B
  letI := atlasRealManifold A
  letI := atlasRealManifold B
  let I := 𝓘(ℝ, Coordinates A)
  let J := 𝓘(ℝ, Coordinates B)
  let h' : Opens.comap f.hom W ≤ Opens.comap f.hom V := fun _ hx => h hx
  exact (complexPullback_comp I J J (toOpen f W) (smooth_toOpen f hf W)
    (Opens.inclusion h) (contMDiff_inclusion h) a).symm.trans
    (complexPullback_comp I I J (Opens.inclusion h') (contMDiff_inclusion h')
      (toOpen f V) (smooth_toOpen f hf V) a)

variable (ho : IsOpenEmbedding f.hom) (hi : IsHolomorphicImmersion A B f)
  (hd : A.dimension = B.dimension)

def openHomeomorph (W : Opens B.space) (hW : (W : Set B.space) ⊆ Set.range f.hom) :
    Opens.comap f.hom W ≃ₜ W :=
  ho.isEmbedding.homeomorphOfSubsetRange hW

theorem openHomeomorph_apply (W : Opens B.space) (hW : (W : Set B.space) ⊆ Set.range f.hom) :
    (openHomeomorph f ho W hW : Opens.comap f.hom W → W) = toOpen f W := rfl

include hi hd in
theorem smooth_inv (W : Opens B.space) (hW : (W : Set B.space) ⊆ Set.range f.hom) :
    letI := atlasChartedSpace A
    letI := atlasChartedSpace B
    ContMDiff (𝓘(ℝ, Coordinates B)) (𝓘(ℝ, Coordinates A)) ∞ (openHomeomorph f ho W hW).symm := by
  letI := atlasChartedSpace A
  letI := atlasChartedSpace B
  letI := atlasRealManifold A
  letI := atlasRealManifold B
  let V := Opens.comap f.hom W
  rcases isEmpty_or_nonempty W with hempty | hnonempty
  · exact fun x => (hempty.false x).elim
  letI : Nonempty A.space := ⟨((openHomeomorph f ho W hW).symm (Classical.choice hnonempty)).val⟩
  let O := ho.toOpenPartialHomeomorph f.hom
  let e := openHomeomorph f ho W hW
  apply (ContMDiff.subtypeVal_comp_iff V _).1
  have hSmooth := AnalyticOpenImmersionInverse.inverse_smooth f ho hi hd
  have hComp := hSmooth.comp_contMDiff
    (contMDiff_subtype_val (I := 𝓘(ℝ, Coordinates B)) (U := W)) (fun x => hW x.property)
  apply hComp.congr
  intro x
  apply ho.injective
  have h := congrArg Subtype.val (e.apply_symm_apply x)
  change f (e.symm x).val = x.val at h
  exact h.trans (ho.toOpenPartialHomeomorph_right_inv f.hom (hW x.property)).symm

include ho hd in
theorem bijective_linear (W : Opens B.space) (hW : (W : Set B.space) ⊆ Set.range f.hom) (p : ℕ) :
    Function.Bijective (linear f hi.1 W p) := by
  letI := atlasChartedSpace A
  letI := atlasChartedSpace B
  letI := atlasRealManifold A
  letI := atlasRealManifold B
  let I := 𝓘(ℝ, Coordinates A)
  let J := 𝓘(ℝ, Coordinates B)
  let e := openHomeomorph f ho W hW
  let k := complexPullback J I (n := p) e.symm (smooth_inv f ho hi hd W hW)
  let L := linear f hi.1 W p
  have hfE : (toOpen f W : Opens.comap f.hom W → W) = e := (openHomeomorph_apply f ho W hW).symm
  have hLeft : Function.LeftInverse k L := by
    intro a
    have hc := (complexPullback_comp J I J e.symm (smooth_inv f ho hi hd W hW)
      (toOpen f W) (smooth_toOpen f hi.1 W) a).symm
    refine hc.trans ?_
    have heq : (toOpen f W) ∘ e.symm = id := funext fun x =>
      (congrFun hfE _).trans (e.apply_symm_apply x)
    suffices ∀ (t : W → W) (ht : ContMDiff J J ∞ t), t = id →
        complexPullback J J t ht a = a from this _ _ heq
    intro t ht h
    subst t
    exact complexPullback_id J a
  have hRight : Function.RightInverse k L := by
    intro a
    have hc := (complexPullback_comp I J I (toOpen f W) (smooth_toOpen f hi.1 W)
      e.symm (smooth_inv f ho hi hd W hW) a).symm
    refine hc.trans ?_
    have heq : (e.symm : W → Opens.comap f.hom W) ∘ toOpen f W = id := funext fun x =>
      (congrArg e.symm (congrFun hfE x)).trans (e.symm_apply_apply x)
    let V := Opens.comap f.hom W
    suffices ∀ (t : V → V) (ht : ContMDiff I I ∞ t), t = id →
        complexPullback I I t ht a = a from this _ _ heq
    intro t ht h
    subst t
    exact complexPullback_id I a
  exact ⟨hLeft.injective, hRight.surjective⟩

end CodexAIGC.SmoothOpenImmersionPullback
