import CodexAIGCPetersSteenbrinkCh02AlgebraicVManifold
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.Convex.Hull

/-! The toric clause of Example 2.42. The affine charts are actual
spectra of dual-cone monoid algebras, glued along the original face maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory AlgebraicGeometry Opposite Ch04

abbrev ToricLattice (n : ℕ) := Fin n → ℤ
private abbrev RealLattice (n : ℕ) := Fin n → ℝ

private def realLatticeVector {n : ℕ} (m : ToricLattice n) : RealLattice n := fun i => m i

private def latticePairing {n : ℕ} (m : ToricLattice n) (x : RealLattice n) : ℝ :=
  ∑ i : Fin n, (m i : ℝ) * x i

private def generatedCone {n : ℕ} (rays : Finset (ToricLattice n)) : Set (RealLattice n) :=
  {x | ∃ c : ToricLattice n → ℝ, (∀ v ∈ rays, 0 ≤ c v) ∧
    x = ∑ v ∈ rays, c v • realLatticeVector v}

structure RationalToricCone (n : ℕ) where
  generators : Finset (ToricLattice n)
  pointed : ∀ x ∈ generatedCone generators, -x ∈ generatedCone generators → x = 0

namespace RationalToricCone

variable {n : ℕ} (σ τ : RationalToricCone n)

def carrier : Set (RealLattice n) := generatedCone σ.generators

def IsFace : Prop :=
  ∃ m : ToricLattice n, (∀ x ∈ σ.carrier, 0 ≤ latticePairing m x) ∧
    τ.carrier = {x | x ∈ σ.carrier ∧ latticePairing m x = 0}

def IsSimplicial : Prop :=
  ∃ T : Finset (ToricLattice n), σ.carrier = generatedCone T ∧
    LinearIndependent ℝ (fun v : T => realLatticeVector v.val)

/-- The actual monoid of integral characters in the dual cone. -/
def dualMonoid : AddSubmonoid (ToricLattice n) where
  carrier := {m | ∀ x ∈ σ.carrier, 0 ≤ latticePairing m x}
  zero_mem' := by intro x hx; simp [latticePairing]
  add_mem' := by
    intro a b ha hb x hx
    have h : latticePairing (a+b) x = latticePairing a x + latticePairing b x := by
      simp [latticePairing, add_mul, Finset.sum_add_distrib]
    rw [h]
    exact add_nonneg (ha x hx) (hb x hx)

def faceMonoidMap (h : τ.carrier ⊆ σ.carrier) : σ.dualMonoid →+ τ.dualMonoid where
  toFun m := ⟨m.val, fun x hx => m.property x (h hx)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev chartRing := AddMonoidAlgebra ℂ σ.dualMonoid

abbrev chartScheme := Spec (CommRingCat.of σ.chartRing)

def faceChartMap (h : τ.carrier ⊆ σ.carrier) : τ.chartScheme ⟶ σ.chartScheme :=
  Scheme.Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainRingHom ℂ (σ.faceMonoidMap τ h))).op

end RationalToricCone

/-- Finite rational fans, with actual face and intersection relations. -/
structure RationalToricFan (n : ℕ) where
  cones : Set (RationalToricCone n)
  finite : cones.Finite
  nonempty : cones.Nonempty
  faces : ∀ σ ∈ cones, ∀ τ : RationalToricCone n, σ.IsFace τ → ∃ ρ ∈ cones, ρ.carrier = τ.carrier
  intersections : ∀ σ ∈ cones, ∀ τ ∈ cones,
    ∃ ρ ∈ cones, σ.IsFace ρ ∧ τ.IsFace ρ ∧ ρ.carrier = σ.carrier ∩ τ.carrier

/-- The actual scheme assembled from a fan, with the given cone maps
and cover of the underlying scheme fixed. -/
structure FanToricScheme {n : ℕ} (F : RationalToricFan n) where
  scheme : Scheme.{0}
  toBase : scheme ⟶ complexBase
  chart : ∀ (σ : RationalToricCone n) (_ : σ ∈ F.cones), σ.chartScheme ⟶ scheme
  openImmersion : ∀ (σ : RationalToricCone n) (h : σ ∈ F.cones), IsOpenImmersion (chart σ h)
  over_base : ∀ (σ : RationalToricCone n) (h : σ ∈ F.cones), chart σ h ≫ toBase =
    Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℂ σ.chartRing)).op
  covers : ∀ x : scheme, ∃ σ, ∃ h : σ ∈ F.cones, x ∈ Set.range (chart σ h)
  face_compatibility : ∀ (σ τ : RationalToricCone n) (hσ : σ ∈ F.cones) (hτ : τ ∈ F.cones)
      (h : τ.carrier ⊆ σ.carrier),
    σ.faceChartMap τ h ≫ chart σ hσ = chart τ hτ
  overlap : ∀ (σ τ : RationalToricCone n) (hσ : σ ∈ F.cones) (hτ : τ ∈ F.cones),
    ∃ ρ, ∃ hρ : ρ ∈ F.cones,
    ρ.carrier = σ.carrier ∩ τ.carrier ∧
      Set.range (chart ρ hρ) = Set.range (chart σ hσ) ∩ Set.range (chart τ hτ)

theorem exists_fanToricScheme {n : ℕ} (F : RationalToricFan n) : Nonempty (FanToricScheme F) := by
  sorry

/-- The simplicial criterion uses the cones of the fan. The output
analytic structure belongs to the same toric scheme over ℂ. -/
theorem example_2_42_simplicialToric {n : ℕ} {F : RationalToricFan n} (S : FanToricScheme F)
    (_ : ∀ σ ∈ F.cones, σ.IsSimplicial) :
    ∃ (X : VManifold) (A : AlgebraicVManifold X) (e : A.scheme ≅ S.scheme),
      X.dimension = n ∧ e.hom ≫ S.toBase = A.toBase := by
  sorry

/-- The vertex set affinely spans the ambient space, and it consists
of actual vertices of its convex hull. -/
structure ToricLatticePolytope (n : ℕ) where
  vertices : Finset (ToricLattice n)
  nonempty : vertices.Nonempty
  full_dimension : affineSpan ℝ (realLatticeVector '' (vertices : Set (ToricLattice n))) = ⊤
  extreme : ∀ v ∈ vertices, realLatticeVector v ∉
    convexHull ℝ (realLatticeVector '' (↑(vertices.erase v) : Set (ToricLattice n)))

namespace ToricLatticePolytope

variable {n : ℕ} (P : ToricLatticePolytope n)

def tangentCone (v : ToricLattice n) : Set (RealLattice n) :=
  generatedCone (P.vertices.image (fun w => w-v))

def normalCone (v : ToricLattice n) : Set (RealLattice n) :=
  {ξ | ∀ w ∈ P.vertices, 0 ≤ latticePairing (v-w) ξ}

/-- This is the book's condition on the edge cones at the vertices.
In polytope terminology it is simplicity. -/
def IsSimple : Prop :=
  ∀ v ∈ P.vertices, ∃ T : Finset (ToricLattice n), T.card = n ∧ P.tangentCone v = generatedCone T ∧
    LinearIndependent ℝ (fun w : T => realLatticeVector w.val)

/-- The normal fan is fixed by the actual vertex normal cones and
all their faces. Simpliciality of this fan is equivalent to simplicity
of the full-dimensional polytope. -/
theorem exists_normalFan : ∃ F : RationalToricFan n,
    (∀ v ∈ P.vertices, ∃ σ ∈ F.cones, σ.carrier = P.normalCone v) ∧
    (∀ σ ∈ F.cones, ∃ v ∈ P.vertices, ∃ τ ∈ F.cones,
      τ.carrier = P.normalCone v ∧ τ.IsFace σ) ∧
    (P.IsSimple ↔ ∀ σ ∈ F.cones, σ.IsSimplicial) := by
  sorry

end ToricLatticePolytope

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
