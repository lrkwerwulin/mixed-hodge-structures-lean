import CodexAIGCPetersSteenbrinkCh02SmoothTypes
import CodexAIGCPetersSteenbrinkCh02DeRhamBetti
import CodexAIGCPetersSteenbrinkCh02DeRhamDegeneration
import CodexAIGCPetersSteenbrinkCh02AlmostKahler

/-! Definition 2.24. Bott–Chern and Dolbeault cohomology are quotients of
the actual smooth complexes, and the comparison conditions use their
actual class maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Ch04

variable (X : AnalyticManifold)

/-- Image of ∂∂̄ in the d-closed forms. The witness for its input has
total degree n−2 and first bidegree p−1. At the two edges there is no input. -/
def bottChernBoundaries (n : ℕ) (p : Fin (n+1)) : Submodule ℂ (smoothClosedBidegree X n p) :=
  Submodule.span ℂ {a | ∃ (m : ℕ) (i : Fin (m+1)) (hm : m+2=n), (i : ℕ)+1=p ∧
    ∃ b : smoothBidegree X m i,
      a.val.val = (eqToHom (congrArg (smoothDeRham X).X hm)).hom
        ((smoothDprime X (m+1) i.castSucc (smoothDbar X m i b)).val)}

/-- The actual Bott–Chern quotient in bidegree (p,n−p). -/
abbrev BottChern (n : ℕ) (p : Fin (n+1)) :=
  (smoothClosedBidegree X n p) ⧸ bottChernBoundaries X n p

def bottChernToDeRham (n : ℕ) (p : Fin (n+1)) :
    BottChern X n p →ₗ[ℂ] (smoothDeRham X).homology n :=
  (bottChernBoundaries X n p).liftQ (smoothBidegreeClass X n p) (by sorry)

def smoothDolbeaultCycles (n : ℕ) (p : Fin (n+1)) : Submodule ℂ (smoothBidegree X n p) :=
  LinearMap.ker (smoothDbar X n p)

/-- The Dolbeault denominator is the image from the preceding q-degree. -/
def smoothDolbeaultBoundaries (n : ℕ) (p : Fin (n+1)) :
    Submodule ℂ (smoothDolbeaultCycles X n p) :=
  Submodule.span ℂ {a | ∃ (m : ℕ) (i : Fin (m+1)) (hm : m+1=n), (i : ℕ)=p ∧
    ∃ b : smoothBidegree X m i,
      a.val.val = (eqToHom (congrArg (smoothDeRham X).X hm)).hom (smoothDbar X m i b).val}

abbrev SmoothDolbeault (n : ℕ) (p : Fin (n+1)) :=
  (smoothDolbeaultCycles X n p) ⧸ smoothDolbeaultBoundaries X n p

/-- A d-closed form is ∂̄-closed, via the actual (0,1) component of d. -/
def closedTypeToDolbeaultCycles (n : ℕ) (p : Fin (n+1)) :
    smoothClosedBidegree X n p →ₗ[ℂ] smoothDolbeaultCycles X n p :=
  (smoothClosedBidegree X n p).subtype.codRestrict (smoothDolbeaultCycles X n p) (by
    intro a
    change smoothBidegreeProjection X (n+1) p.castSucc
      (((smoothDeRham X).d n (n+1)).hom a.val.val) = 0
    rw [show ((smoothDeRham X).d n (n+1)).hom a.val.val = 0 from a.property, map_zero])

set_option synthInstance.maxHeartbeats 100000 in
def bottChernToDolbeault (n : ℕ) (p : Fin (n+1)) :
    BottChern X n p →ₗ[ℂ] SmoothDolbeault X n p := by
  let Q : smoothDolbeaultCycles X n p →ₗ[ℂ] SmoothDolbeault X n p :=
    (smoothDolbeaultBoundaries X n p).mkQ
  let f : smoothClosedBidegree X n p →ₗ[ℂ] SmoothDolbeault X n p :=
    Q.comp (closedTypeToDolbeaultCycles X n p)
  exact (bottChernBoundaries X n p).liftQ f (by sorry)

/-- The standard smooth comparison is to holomorphic de Rham
hypercohomology. Its geometrical normalization is a separate construction. -/
abbrev SmoothHolomorphicComparison (n : ℕ) :=
  (smoothDeRham X).homology n ≃ₗ[ℂ]
    hypercohomology ℂ X.space (holomorphicDeRhamPlus X) n

private abbrev smoothCycles (n : ℕ) := LinearMap.ker ((smoothDeRham X).d n (n+1)).hom

private def smoothCycleClass (n : ℕ) : smoothCycles X n →ₗ[ℂ] (smoothDeRham X).homology n :=
  (((smoothDeRham X).liftCycles (ModuleCat.ofHom (smoothCycles X n).subtype)
    (n+1) ((ComplexShape.up ℕ).next_eq' (by rfl)) (by
      apply ModuleCat.hom_ext
      ext a
      exact a.property) ≫ (smoothDeRham X).homologyπ n)).hom

private def classesOfSmoothForms (n : ℕ) (P : Submodule ℂ ((smoothDeRham X).X n)) :=
  (P.comap (smoothCycles X n).subtype).map (smoothCycleClass X n)

/-- The comparison identifies both filtered de Rham models. The second
filtration consists of forms with antiholomorphic degree at least q. -/
def IsSmoothComparisonCompatible (n : ℕ) (e : SmoothHolomorphicComparison X n) : Prop :=
  let r := canonicalRealDeRhamComparison X n
  let F := bettiPutativeHodgeFiltration X n r
  (∀ p : ℤ, (classesOfSmoothForms X n
    (⨆ i : {i : Fin (n+1) // p ≤ ((i : Fin (n+1)).val : ℤ)}, smoothBidegree X n i.val)).map
      e.toLinearMap = (putativeHodgeFiltration X n).step p) ∧
  (∀ q : ℤ, (classesOfSmoothForms X n
    (⨆ i : {i : Fin (n+1) // q ≤ (n : ℤ)-((i : Fin (n+1)).val : ℤ)}, smoothBidegree X n i.val)).map
      e.toLinearMap = (RealComplexification.conjSubmodule (F.step q)).map r.toLinearMap)

/-- The two filtrations are realized by the smooth Dolbeault resolutions. -/
theorem exists_smoothHolomorphicComparison (n : ℕ) :
    ∃ e : SmoothHolomorphicComparison X n, IsSmoothComparisonCompatible X n e := by
  sorry

def smoothHolomorphicComparison (n : ℕ) : SmoothHolomorphicComparison X n :=
  Classical.choose (exists_smoothHolomorphicComparison X n)

/-- The (p,n−p) Hodge component, with its ambient degree fixed. -/
def componentInTotalDegree (n : ℕ) (p : Fin (n+1)) :
    Submodule ℂ (hypercohomology ℂ X.space (holomorphicDeRhamPlus X) n) :=
  let e := canonicalRealDeRhamComparison X n
  let F := bettiPutativeHodgeFiltration X n e
  (F.step (p.val : ℤ) ⊓ RealComplexification.conjSubmodule (F.step ((n : ℤ)-(p.val : ℤ)))).map e.toLinearMap

/-- Definition 2.24 in the smooth model, once the standard comparison is
fixed. The Dolbeault assertion uses the map out of the same closed forms. -/
def HasStrongHodgeDecomposition (n : ℕ) : Prop :=
  let e := smoothHolomorphicComparison X n
  (∀ p : Fin (n+1),
    LinearMap.range (e.toLinearMap.comp (smoothBidegreeClass X n p)) = componentInTotalDegree X n p) ∧
  DirectSum.IsInternal (componentInTotalDegree X n) ∧
  (∀ p : Fin (n+1), Function.Injective (bottChernToDeRham X n p)) ∧
  (∀ p : Fin (n+1), Function.Bijective (bottChernToDolbeault X n p))

/-- For a closed form of pure type these are the three notions of exactness
in Corollary 2.28(2), using the defining quotients and class maps. -/
def ClosedTypeExactnessAgrees (n : ℕ) : Prop :=
  ∀ (p : Fin (n+1)) (a : smoothClosedBidegree X n p),
    (smoothBidegreeClass X n p a = 0 ↔
      closedTypeToDolbeaultCycles X n p a ∈ smoothDolbeaultBoundaries X n p) ∧
    (smoothBidegreeClass X n p a = 0 ↔ a ∈ bottChernBoundaries X n p)

/-- Corollary 2.28 in the cohomological range 0 ≤ n ≤ 2 dim X. -/
theorem corollary_2_28 [CompactSpace X.space] (n : ℕ) (hn : n ≤ 2*X.dimension)
    (h : DeRhamDegeneratesAtEOne X)
    (t : IsPutativeHodgeTransverse X n (canonicalRealDeRhamComparison X n))
    (t' : IsPutativeHodgeTransverse X (↑(2*X.dimension-n) : ℤ)
      (canonicalRealDeRhamComparison X (↑(2*X.dimension-n) : ℤ))) :
    HasStrongHodgeDecomposition X n ∧ HasStrongHodgeDecomposition X (2*X.dimension-n) ∧
    ClosedTypeExactnessAgrees X n ∧ ClosedTypeExactnessAgrees X (2*X.dimension-n) := by
  sorry

/-- Example 2.25. -/
theorem example_2_25 [CompactSpace X.space] (_ : KahlerForm X) (n : ℕ) :
    HasStrongHodgeDecomposition X n := by
  sorry

/-- The strong-decomposition clause of Theorem 2.29 for a surjective
holomorphic map of the specified actual analytic manifolds. -/
theorem theorem_2_29_strong (Y : AnalyticManifold) [CompactSpace X.space] [CompactSpace Y.space]
    (_ : KahlerForm X) (f : C(X.space, Y.space)) (hs : Function.Surjective f)
    (hf : (manifoldAsVManifold X).IsHolomorphicOn (manifoldAsVManifold Y) ⊤
      (fun z : (⊤ : TopologicalSpace.Opens X.space) => f z)) (n : ℕ) :
    HasStrongHodgeDecomposition Y n := by
  sorry

/-- Corollary 2.30 in the common-proper-modification model of bimeromorphism. -/
theorem corollary_2_30 [CompactSpace X.space] (Y : AnalyticManifold)
    (_ : KahlerForm Y) (h : BimeromorphicManifolds X Y) (n : ℕ) :
    HasStrongHodgeDecomposition X n := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
