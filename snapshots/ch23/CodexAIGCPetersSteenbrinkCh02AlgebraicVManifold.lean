import CodexAIGCPetersSteenbrinkCh02AlmostKahler
import CodexAIGCPetersSteenbrinkCh02AlgebraicDegeneration

/-! The complete algebraic example in 2.42. The quotient atlas and
the complex points of the actual scheme have the same analytic sheaf. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Ch04

private abbrev chartAlgebra (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℂ)) :=
  MvPolynomial (Fin m) ℂ ⧸ I

/-- A marked affine chart. Its point topology is the actual pointwise
evaluation topology and its points are the original scheme morphisms. -/
structure AffineVAnalyticChart {S : Scheme.{0}} (s : S ⟶ complexBase)
    (X : VManifold) (points : X.space ≃ ComplexPoint s) where
  ambient : ℕ
  relations : Ideal (MvPolynomial (Fin ambient) ℂ)
  embedding : Spec (CommRingCat.of (chartAlgebra ambient relations)) ⟶ S
  openImmersion : IsOpenImmersion embedding
  domain : Opens X.space
  evaluation : domain → (chartAlgebra ambient relations →ₐ[ℂ] ℂ)
  evaluation_bijective : Function.Bijective evaluation
  point_topology : Topology.IsEmbedding (fun x : domain =>
    fun r : chartAlgebra ambient relations => evaluation x r)
  point_compatibility : ∀ x : domain, (points x.val).val =
    Scheme.Spec.map (CommRingCat.ofHom (evaluation x).toRingHom).op ≫ embedding

namespace AffineVAnalyticChart

variable {S : Scheme.{0}} {s : S ⟶ complexBase}
  {X : VManifold} {points : X.space ≃ ComplexPoint s} (A : AffineVAnalyticChart s X points)

private def coordinates (x : A.domain) : Fin A.ambient → ℂ :=
  fun i => A.evaluation x (Ideal.Quotient.mk A.relations (MvPolynomial.X i))

/-- On an affine piece, holomorphic means locally the restriction of
an ambient holomorphic function to the points of the equations. -/
def HasLocalHolomorphicExtensions (U : Opens X.space) (hU : U ≤ A.domain) (u : U → ℂ) : Prop :=
  ∀ x : U, ∃ (V : Opens X.space) (hV : V ≤ U), x.val ∈ V ∧
    ∃ f : (Fin A.ambient → ℂ) → ℂ,
      AnalyticAt ℂ f (A.coordinates ⟨x.val, hU x.property⟩) ∧
      ∀ y : V, u ⟨y.val, hV y.property⟩ = f (A.coordinates ⟨y.val, hU (hV y.property)⟩)

end AffineVAnalyticChart

/-- A finite-type separated complex scheme whose marked analytification
is a V-manifold, using the actual affine analytic structure. -/
structure AlgebraicVManifold (X : VManifold) where
  scheme : Scheme.{0}
  toBase : scheme ⟶ complexBase
  finiteType : LocallyOfFiniteType toBase
  separated : IsSeparated toBase
  points : X.space ≃ ComplexPoint toBase
  chart : Set (AffineVAnalyticChart toBase X points)
  covers : ∀ x : X.space, ∃ A ∈ chart, x ∈ A.domain
  holomorphic : ∀ A ∈ chart, ∀ (U : Opens X.space) (hU : U ≤ A.domain) (u : U → ℂ),
    X.IsHolomorphic U u ↔ A.HasLocalHolomorphicExtensions U hU u

/-- Resolution and Chow's lemma give the almost Kähler condition
for a proper algebraic V-manifold in Example 2.42. -/
theorem example_2_42_completeAlgebraic (X : VManifold) (A : AlgebraicVManifold X)
    (_ : IsProper A.toBase) : CompactSpace X.space ∧ Nonempty (AlmostKahlerVManifold X) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
