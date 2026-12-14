import CodexAIGCManifoldConstantZeroForms
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! The actual constant-coefficient map to the native degree-zero kernel
is locally bijective. Local surjectivity is obtained from the proved
closed-zero/locally-constant dictionary, without a constant-sheaf or
Poincare-resolution equivalence assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

theorem manifoldConstantClosedZero_component_fac (U : Opens M) (c : ULift ℝ) :
    (kernel.ι (manifoldFormSheafDifferential (M := M) I 0)).hom.app (op U)
      ((manifoldConstantPresheafToClosedZero (M := M) I).app (op U) c) =
        manifoldConstantZeroSection I U c := by
  have h := congrArg (fun f => f.app (op U) c) (manifoldConstantPresheafToClosedZero_fac I)
  change (kernel.ι (manifoldFormSheafDifferential (M := M) I 0)).hom.app (op U) ((manifoldConstantPresheafToClosedZero (M := M) I).app (op U) c) = manifoldConstantZeroSection I U c at h
  exact h

instance manifoldConstantClosedZero_isLocallyInjective :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of M))
      (manifoldConstantPresheafToClosedZero (M := M) I) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    have hc := congrArg
      ((kernel.ι (manifoldFormSheafDifferential (M := M) I 0)).hom.app U) h
    rw [manifoldConstantClosedZero_component_fac,manifoldConstantClosedZero_component_fac] at hc
    have hab : a = b := by
      apply ULift.ext
      exact congrArg (fun α => manifoldZeroFormValue I α ⟨x,hx⟩) hc
    refine ⟨unop U,𝟙 (unop U),?_,hx⟩
    exact hab

instance manifoldConstantClosedZero_isLocallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M))
      (manifoldConstantPresheafToClosedZero (M := M) I) where
  imageSieve_mem {U} a := by
    intro x hx
    let d := manifoldFormSheafDifferential (M := M) I 0
    let ι := kernel.ι d
    let α : SmoothForm (M := U) I 0 := ι.hom.app (op U) a
    have hc : exteriorDerivative I α = 0 := by
      have hm := congrArg (TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of M)).map
        (kernel.condition d)
      rw [Functor.map_comp,Functor.map_zero] at hm
      have h := congrArg (fun f => f.app (op U) a) hm
      exact h
    let g : LocallyConstant U ℝ :=
      ⟨manifoldZeroFormValue I α,closedZeroForm_isLocallyConstant I α hc⟩
    let V : Opens M := ⟨Subtype.val '' {z : U | g z = g ⟨x,hx⟩},
      U.isOpen.isOpenMap_subtype_val _ (g.isLocallyConstant.isOpen_fiber _)⟩
    have hVU : V ≤ U := by
      rintro z ⟨w,_,rfl⟩
      exact w.property
    have hxV : x ∈ V := ⟨⟨x,hx⟩,rfl,rfl⟩
    refine ⟨V,homOfLE hVU,?_,hxV⟩
    refine ⟨ULift.up (g ⟨x,hx⟩),?_⟩
    letI : Mono ι.hom :=
      (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono
        (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat ℝ) ι).mp inferInstance
    have hi := (ModuleCat.mono_iff_injective (ι.hom.app (op V))).mp inferInstance
    apply hi
    rw [manifoldConstantClosedZero_component_fac]
    have hn := congrArg (fun f => f a) (ι.hom.naturality (homOfLE hVU).op)
    simp only [ConcreteCategory.comp_apply] at hn
    change ι.hom.app (op V) ((kernel d).obj.map (homOfLE hVU).op a) = openFormRestriction I hVU 0 α at hn
    rw [hn]
    apply manifoldZeroFormValue_injective I
    funext z
    rw [manifoldConstantZeroSection_value,manifoldZeroFormValue_restriction]
    obtain ⟨w,hw,hzw⟩ := z.property
    have he : Opens.inclusion hVU z = w := Subtype.ext hzw.symm
    change g ⟨x,hx⟩ = g (Opens.inclusion hVU z)
    rw [he]
    exact hw.symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms


