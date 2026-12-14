import CodexAIGCSmallContinuousSingularCochainKernels
import CodexAIGCSmallContinuousSingularCoverRefinement

/-! Locally zero continuous cochains: vanishing on the actual small chains of
some open cover. Intersection refinement proves the genuine submodule
laws, and the actual cochain map proves differential stability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeModuleCochainSubcomplex
variable {M : Type} [TopologicalSpace M]

/-- A cochain vanishes on all simplices small for some actual open cover. -/
def IsLocallyZeroContinuousCochain (n : ℕ)
    (x : (continuousSingularCochainComplex (M := M)).X n) : Prop :=
  ∃ (J : Type) (U : J → Opens M),
    (∀ y : M, ∃ j, y ∈ U j) ∧
      x ∈ kernelTerms (smallContinuousSingularCochainRestriction U) n

def locallyZeroContinuousCochains (n : ℕ) :
    Submodule ℝ ((continuousSingularCochainComplex (M := M)).X n) where
  carrier := {x |IsLocallyZeroContinuousCochain n x}
  zero_mem' := by
    refine ⟨PUnit,fun _ => ⊤,?_,?_⟩
    · intro y
      exact ⟨PUnit.unit,trivial⟩
    · exact (kernelTerms (smallContinuousSingularCochainRestriction (fun _ : PUnit => ⊤)) n).zero_mem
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
    · exact (kernelTerms (smallContinuousSingularCochainRestriction W) n).add_mem
        (smallContinuousSingularCochainKernel_refinement U W hUW n hx)
        (smallContinuousSingularCochainKernel_refinement V W hVW n hy)
  smul_mem' := by
    rintro a x ⟨J,U,hU,hx⟩
    exact ⟨J,U,hU,(kernelTerms (smallContinuousSingularCochainRestriction U) n).smul_mem a hx⟩

lemma locallyZeroContinuousCochains_differential (i j : ℕ)
    (x : (continuousSingularCochainComplex (M := M)).X i)
    (hx : x ∈ locallyZeroContinuousCochains (M := M) i) :
    ((continuousSingularCochainComplex (M := M)).d i j) x ∈
      locallyZeroContinuousCochains (M := M) j := by
  obtain ⟨J,U,hU,hx⟩ := hx
  exact ⟨J,U,hU,kernelTerms_differential (smallContinuousSingularCochainRestriction U) i j x hx⟩

def locallyZeroContinuousCochainComplex : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  complex (continuousSingularCochainComplex (M := M))
    (locallyZeroContinuousCochains) (locallyZeroContinuousCochains_differential)

def locallyZeroContinuousCochainInclusion :
    locallyZeroContinuousCochainComplex (M := M) ⟶
      continuousSingularCochainComplex (M := M) :=
  inclusion (continuousSingularCochainComplex)
    (locallyZeroContinuousCochains) (locallyZeroContinuousCochains_differential)

lemma locallyZeroContinuousCochainComplex_acyclic :
    (locallyZeroContinuousCochainComplex (M := M)).Acyclic := by
  intro n
  rw [exactAt_iff]
  apply ModuleCat.shortComplex_exact
  change Function.Exact ((locallyZeroContinuousCochainComplex).dTo n)
    ((locallyZeroContinuousCochainComplex).dFrom n)
  intro x
  constructor
  · intro hx
    obtain ⟨J,U,hU,hxU⟩ := x.2
    let K := kernelComplex (smallContinuousSingularCochainRestriction U)
    let xK : K.X n := ⟨x.val,hxU⟩
    have hxK : (K.dFrom n) xK = 0 := by
      apply Subtype.ext
      have hfull := congrArg
        (fun z : (locallyZeroContinuousCochainComplex (M := M)).xNext n => z.val) hx
      exact hfull
    have hKE : Function.Exact (K.dTo n) (K.dFrom n) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (K.sc n)).mp
        ((exactAt_iff K n).mp (smallContinuousSingularCochainKernel_acyclic U hU n))
    obtain ⟨y,hy⟩ := (hKE xK).mp hxK
    refine ⟨⟨y.val,⟨J,U,hU,y.2⟩⟩,?_⟩
    apply Subtype.ext
    exact congrArg (fun z : K.X n => z.val) hy
  · rintro ⟨y,rfl⟩
    exact ConcreteCategory.congr_hom
      ((locallyZeroContinuousCochainComplex).dTo_comp_dFrom n) y

end CodexAIGC.MixedHodge.ContinuousSingular
