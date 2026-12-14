import CodexAIGCSmallSmoothSingularCochainKernels
import CodexAIGCSmoothSingularCochainComplex

/-! Locally zero smooth cochains: vanishing on the actual small chains of
some open cover. Intersection refinement proves the genuine submodule
laws, and the actual cochain map proves differential stability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeModuleCochainSubcomplex
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- A cochain vanishes on all simplices small for some actual open cover. -/
def IsLocallyZeroSmoothCochain (n : ℕ)
    (x : (smoothSingularCochainComplex (M := M) I).X n) : Prop :=
  ∃ (J : Type) (U : J → Opens M),
    (∀ y : M, ∃ j, y ∈ U j) ∧
      x ∈ kernelTerms (smallSmoothSingularCochainRestriction I U) n

def locallyZeroSmoothCochains (n : ℕ) :
    Submodule ℝ ((smoothSingularCochainComplex (M := M) I).X n) where
  carrier := {x | IsLocallyZeroSmoothCochain I n x}
  zero_mem' := by
    refine ⟨PUnit,fun _ => ⊤,?_,?_⟩
    · intro y
      exact ⟨PUnit.unit,trivial⟩
    · exact (kernelTerms (smallSmoothSingularCochainRestriction I (fun _ : PUnit => ⊤)) n).zero_mem
  add_mem' := by
    rintro x y ⟨J,U,hU,hx⟩ ⟨K,V,hV,hy⟩
    let W : J × K → Opens M := fun p => U p.1 ⊓ V p.2
    have hUW : CoverRefines U W := fun p => ⟨p.1,inf_le_left⟩
    have hVW : CoverRefines V W := fun p => ⟨p.2,inf_le_right⟩
    refine ⟨J × K,W,?_,?_⟩
    · intro z
      obtain ⟨j,hj⟩ := hU z
      obtain ⟨k,hk⟩ := hV z
      exact ⟨(j,k),hj,hk⟩
    · exact (kernelTerms (smallSmoothSingularCochainRestriction I W) n).add_mem
        (smallSmoothSingularCochainKernel_refinement I U W hUW n hx)
        (smallSmoothSingularCochainKernel_refinement I V W hVW n hy)
  smul_mem' := by
    rintro a x ⟨J,U,hU,hx⟩
    exact ⟨J,U,hU,(kernelTerms (smallSmoothSingularCochainRestriction I U) n).smul_mem a hx⟩

lemma locallyZeroSmoothCochains_differential (i j : ℕ)
    (x : (smoothSingularCochainComplex (M := M) I).X i)
    (hx : x ∈ locallyZeroSmoothCochains (M := M) I i) :
    ((smoothSingularCochainComplex (M := M) I).d i j) x ∈
      locallyZeroSmoothCochains (M := M) I j := by
  obtain ⟨J,U,hU,hx⟩ := hx
  exact ⟨J,U,hU,kernelTerms_differential (smallSmoothSingularCochainRestriction I U) i j x hx⟩

def locallyZeroSmoothCochainComplex : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  complex (smoothSingularCochainComplex (M := M) I)
    (locallyZeroSmoothCochains I) (locallyZeroSmoothCochains_differential I)

def locallyZeroSmoothCochainInclusion :
    locallyZeroSmoothCochainComplex (M := M) I ⟶
      smoothSingularCochainComplex (M := M) I :=
  inclusion (smoothSingularCochainComplex I)
    (locallyZeroSmoothCochains I) (locallyZeroSmoothCochains_differential I)

lemma locallyZeroSmoothCochainComplex_acyclic :
    (locallyZeroSmoothCochainComplex (M := M) I).Acyclic := by
  intro n
  rw [exactAt_iff]
  apply ModuleCat.shortComplex_exact
  change Function.Exact ((locallyZeroSmoothCochainComplex I).dTo n)
    ((locallyZeroSmoothCochainComplex I).dFrom n)
  intro x
  constructor
  · intro hx
    obtain ⟨J,U,hU,hxU⟩ := x.2
    let K := kernelComplex (smallSmoothSingularCochainRestriction I U)
    let xK : K.X n := ⟨x.val,hxU⟩
    have hxK : (K.dFrom n) xK = 0 := by
      apply Subtype.ext
      have hfull := congrArg
        (fun z : (locallyZeroSmoothCochainComplex (M := M) I).xNext n => z.val) hx
      exact hfull
    have hKE : Function.Exact (K.dTo n) (K.dFrom n) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (K.sc n)).mp
        ((exactAt_iff K n).mp (smallSmoothSingularCochainKernel_acyclic I U hU n))
    obtain ⟨y,hy⟩ := (hKE xK).mp hxK
    refine ⟨⟨y.val,⟨J,U,hU,y.2⟩⟩,?_⟩
    apply Subtype.ext
    exact congrArg (fun z : K.X n => z.val) hy
  · rintro ⟨y,rfl⟩
    exact ConcreteCategory.congr_hom
      ((locallyZeroSmoothCochainComplex I).dTo_comp_dFrom n) y

end CodexAIGC.MixedHodge.SmoothSingular
