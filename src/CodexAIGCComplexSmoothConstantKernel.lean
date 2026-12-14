import CodexAIGCComplexSmoothPresheafResolution

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace CodexAIGC.ComplexSmoothConstantKernel
open CodexAIGC.MixedHodge.ManifoldDifferentialForms ComplexSmoothPresheafResolution
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def constantForm (U : Opens M) (c : ℂ) : SmoothComplexForm (M := U) I 0 :=
  manifoldLocallyConstantComplexZeroForm I (LocallyConstant.const U c)

theorem constantForm_apply (U : Opens M) (c : ℂ) (x : U)
    (v : Fin 0 → TangentSpace I x) : constantForm I U c x v = c := by
  have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hv]
  exact manifoldLocallyConstantComplexZeroForm_value I (LocallyConstant.const U c) x

theorem constantForm_value (U : Opens M) (c : ℂ) (x : U) :
    manifoldComplexZeroFormValue I (constantForm I U c) x = c :=
  constantForm_apply I U c x _

def constantMap : (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (ModuleCat.of ℂ ℂ) ⟶
    presheaf (M := M) I 0 where
  app U := ModuleCat.ofHom
    { toFun := constantForm I U.unop
      map_add' := by
        intro c d
        apply ContMDiffSection.ext
        intro x
        ext v
        change constantForm I U.unop (c+d) x v =
          constantForm I U.unop c x v + constantForm I U.unop d x v
        rw [constantForm_apply,constantForm_apply,constantForm_apply]
      map_smul' := by
        intro r c
        apply ContMDiffSection.ext
        intro x
        ext v
        change constantForm I U.unop (r*c) x v = r * constantForm I U.unop c x v
        rw [constantForm_apply,constantForm_apply] }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change constantForm I V.unop c = complexPullback I I
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop))
        (constantForm I U.unop c)
    apply ContMDiffSection.ext
    intro x
    ext v
    rw [complexPullback_apply,constantForm_apply,constantForm_apply]

theorem constantMap_closed : constantMap (M := M) I ≫ differential I 0 = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact manifoldLocallyConstantComplexZeroForm_closed I (LocallyConstant.const U.unop c)

def constantToKernel : (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (ModuleCat.of ℂ ℂ) ⟶
    kernel (differential (M := M) I 0) :=
  kernel.lift (differential I 0) (constantMap I) (constantMap_closed I)

theorem constantToKernel_fac (U : Opens M) (c : ℂ) :
    (kernel.ι (differential (M := M) I 0)).app (op U)
      ((constantToKernel I).app (op U) c) = constantForm I U c :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (kernel.lift_ι (differential I 0) (constantMap I) (constantMap_closed I)) (op U)) c

instance constantToKernel_locallyInjective :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of M))
      (constantToKernel (M := M) I) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    have hc := congrArg ((kernel.ι (differential (M := M) I 0)).app U) h
    rw [constantToKernel_fac,constantToKernel_fac] at hc
    have hab : a = b := by
      have he := congrArg (fun c : SmoothComplexForm (M := U.unop) I 0 =>
        c ⟨x,hx⟩ (fun i : Fin 0 => Fin.elim0 i)) hc
      rw [constantForm_apply,constantForm_apply] at he
      exact he
    exact ⟨U.unop,𝟙 U.unop,hab,hx⟩

instance constantToKernel_locallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M))
      (constantToKernel (M := M) I) where
  imageSieve_mem {U} a := by
    intro x hx
    let d := differential (M := M) I 0
    let inc := kernel.ι d
    let alpha : SmoothComplexForm (M := U) I 0 := inc.app (op U) a
    have hc : complexExteriorDerivative I alpha = 0 := by
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition d) (op U)) a
    let g : LocallyConstant U ℂ :=
      ⟨manifoldComplexZeroFormValue I alpha,complexClosedZeroForm_isLocallyConstant I alpha hc⟩
    let V : Opens M := ⟨Subtype.val '' {z : U | g z = g ⟨x,hx⟩},
      U.isOpen.isOpenMap_subtype_val _ (g.isLocallyConstant.isOpen_fiber _)⟩
    have hVU : V ≤ U := by
      rintro z ⟨w,_,rfl⟩
      exact w.property
    have hxV : x ∈ V := ⟨⟨x,hx⟩,rfl,rfl⟩
    refine ⟨V,homOfLE hVU,?_,hxV⟩
    refine ⟨g ⟨x,hx⟩,?_⟩
    have hinj := (ModuleCat.mono_iff_injective (inc.app (op V))).mp inferInstance
    apply hinj
    rw [constantToKernel_fac]
    have hnat := ConcreteCategory.congr_hom (inc.naturality (homOfLE hVU).op) a
    change inc.app (op V) ((kernel d).map (homOfLE hVU).op a) =
      complexPullback I I (Opens.inclusion hVU) (contMDiff_inclusion hVU) alpha at hnat
    rw [hnat]
    apply manifoldComplexZeroFormValue_injective I
    funext z
    have hv : manifoldComplexZeroFormValue I
        (complexPullback I I (Opens.inclusion hVU) (contMDiff_inclusion hVU) alpha) z =
        g (Opens.inclusion hVU z) := by
      change complexPullback I I (Opens.inclusion hVU) (contMDiff_inclusion hVU) alpha z
          (fun i : Fin 0 => Fin.elim0 i) =
        alpha (Opens.inclusion hVU z) (fun i : Fin 0 => Fin.elim0 i)
      rw [complexPullback_apply]
      exact congrArg (alpha (Opens.inclusion hVU z)) (Subsingleton.elim _ _)
    rw [constantForm_value,hv]
    obtain ⟨w,hw,hzw⟩ := z.property
    have he : Opens.inclusion hVU z = w := Subtype.ext hzw.symm
    rw [he]
    exact hw.symm

local instance sheafify_zeroMorphisms :
    (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).PreservesZeroMorphisms := by
  letI : (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).Additive :=
    SheafifiedLocalExactness.additive ℂ (TopCat.of M)
  infer_instance

def kernel_isLimit : IsLimit (KernelFork.ofι
    ((SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (constantMap I)) (by
      rw [← CategoryTheory.Functor.map_comp,constantMap_closed,CategoryTheory.Functor.map_zero])) := by
  letI : Presheaf.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of M))
      (kernel.lift (differential I 0) (constantMap I) (constantMap_closed I)) :=
    constantToKernel_locallyInjective I
  letI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M))
      (kernel.lift (differential I 0) (constantMap I) (constantMap_closed I)) :=
    constantToKernel_locallySurjective I
  exact SheafifiedLocalExactness.kernel_of_local_bijectivity ℂ (TopCat.of M)
    (constantMap I) (differential I 0) (constantMap_closed I)

end CodexAIGC.ComplexSmoothConstantKernel
