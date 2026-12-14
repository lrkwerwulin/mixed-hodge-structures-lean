import CodexAIGCVoisinCh03ProjectiveManifold
import CodexAIGCVoisinCh11IntrinsicRegularDictionaryDraftV5
import CodexAIGCNativeChainDualCochains
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Barth and weak Lefschetz statement targets. The ambient space is the
actual projective quotient with its natural topology and complex charts.
Cohomology and restriction come from continuous singular chains, duality,
and the actual inclusion of the original subset. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open CategoryTheory
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open CodexAIGC.Voisin.Ch03
open CodexAIGC.Voisin.Ch11.IntrinsicRegularDictionary
open CodexAIGC.MixedHodge.NativeSingularCochains

abbrev singularCohomology (R : Type) [CommRing R] (X : Type)
    [TopologicalSpace X] (k : ℕ) : ModuleCat R :=
  (dualChainCochainComplex
    ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R))).obj (TopCat.of X))).homology k

def singularCohomologyPullback (R : Type) [CommRing R]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (k : ℕ) :
    singularCohomology R Y k →ₗ[R] singularCohomology R X k :=
  (HomologicalComplex.homologyMap (dualChainMap
    ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R))).map (TopCat.ofHom ⟨f,hf⟩))) k).hom

def projectiveRestriction (R : Type) [CommRing R] {N : ℕ}
    (Y : Set (ComplexProjectiveSpace N)) (k : ℕ) :
    singularCohomology R (ComplexProjectiveSpace N) k →ₗ[R]
      singularCohomology R Y k :=
  singularCohomologyPullback R Subtype.val continuous_subtype_val k

/-- Smoothness is intrinsic local biholomorphic flattening of the
original closed subset, in the stated complex codimension. -/
def isSmoothProjectiveSubvariety {N : ℕ}
    (Y : Set (ComplexProjectiveSpace N)) (n : ℕ) : Prop :=
  n≤N ∧ Y.Nonempty ∧ IsClosed Y ∧
    ∀ y ∈ Y, IsIntrinsicRegularAt (n := N) Y y (N-n)

/-- Original Theorem 1.34, including the signed bound 2n-N. Using
natural-number subtraction here would incorrectly add degree zero
when the range of the theorem is empty. -/
def statement_1_34 {N : ℕ} (Y : Set (ComplexProjectiveSpace N)) (n : ℕ) : Prop :=
  isSmoothProjectiveSubvariety Y n →
  ∀ k : ℕ, (k : ℤ)≤2*(n : ℤ)-(N : ℤ) →
    Function.Bijective (projectiveRestriction ℂ Y k)

/-- Remark 1.35(1): the same canonical restriction with rational
coefficients, without replacing it by a map of abstract equal ranks. -/
def statement_1_35_1 {N : ℕ} (Y : Set (ComplexProjectiveSpace N)) (n : ℕ) : Prop :=
  isSmoothProjectiveSubvariety Y n →
  ∀ k : ℕ, (k : ℤ)≤2*(n : ℤ)-(N : ℤ) →
    Function.Bijective (projectiveRestriction ℚ Y k)

/-- Remark 1.35(2), in the range of degrees of the hypersurface. The
middle-degree restriction is injective, and the remaining restrictions
are isomorphisms. -/
def statement_1_35_2 {n : ℕ} (Y : Set (ComplexProjectiveSpace (n+1))) : Prop :=
  isSmoothProjectiveSubvariety Y n →
  (∀ k : ℕ, k≤2*n → k≠n → Function.Bijective (projectiveRestriction ℂ Y k)) ∧
    Function.Injective (projectiveRestriction ℂ Y n) ∧
    (∀ k : ℕ, k<n → Function.Bijective (projectiveRestriction ℤ Y k)) ∧
    Function.Injective (projectiveRestriction ℤ Y n)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
