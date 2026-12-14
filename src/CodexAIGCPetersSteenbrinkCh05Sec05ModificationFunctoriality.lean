import CodexAIGCPetersSteenbrinkCh05Sec05CanonicalModificationMHS

/-!
# Peters–Steenbrink V, 5.52–5.54: functoriality of specified modifications

The identity and composition below use the existing algebraic/analytic
maps. For modifications C <- D and D <- E, the composite is C <- E;
its geometric map is the second map followed by the first. Relative
cohomology therefore pulls back from C to D and then from D to E.

The boundary squares agree with the existing identity and composition
of RelativeSquares.Square. The cohomology laws are consequences of that
already established functoriality. No comparison-isomorphism theorem is
used in these constructions or proofs.

Compilation and transitive proof status are recorded in the accompanying
validation receipts, separately from the source-level proof terms.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace ProperCompactificationModification

variable {U : ComplexVariety} {AU : Analytification U}
  {C D E : AlgebraicCompactification U AU}

/-- The identity modification of the same compactification and its boundary. -/
def identity (C : AlgebraicCompactification U AU) :
    ProperCompactificationModification C C where
  modification := AlgebraicAnalyticMap.identity C.ambient C.ambientAn
  proper := by
    change AlgebraicGeometry.IsProper (𝟙 C.ambient.scheme)
    infer_instance
  identity_on_U := by
    change C.openInclusion.algebraic ≫ 𝟙 C.ambient.scheme = C.openInclusion.algebraic
    exact Category.comp_id _
  boundaryMap := AlgebraicAnalyticMap.identity C.boundary C.boundaryAn
  boundary_comm := by
    change (𝟙 C.boundary.scheme) ≫ C.boundaryInclusion.algebraic =
      C.boundaryInclusion.algebraic ≫ 𝟙 C.ambient.scheme
    simp only [Category.id_comp, Category.comp_id]

/-- Compose C <- D and D <- E to obtain C <- E. Both the ambient and
boundary scheme maps have geometric order g followed by f. -/
def comp (f : ProperCompactificationModification C D)
    (g : ProperCompactificationModification D E) :
    ProperCompactificationModification C E where
  modification := g.modification.compose f.modification
  proper := by
    letI := g.proper
    letI := f.proper
    change AlgebraicGeometry.IsProper
      (g.modification.algebraic ≫ f.modification.algebraic)
    infer_instance
  identity_on_U := by
    change E.openInclusion.algebraic ≫
        (g.modification.algebraic ≫ f.modification.algebraic) = C.openInclusion.algebraic
    rw [← Category.assoc, g.identity_on_U, f.identity_on_U]
  boundaryMap := g.boundaryMap.compose f.boundaryMap
  boundary_comm := by
    change (g.boundaryMap.algebraic ≫ f.boundaryMap.algebraic) ≫
        C.boundaryInclusion.algebraic =
      E.boundaryInclusion.algebraic ≫
        (g.modification.algebraic ≫ f.modification.algebraic)
    rw [Category.assoc, f.boundary_comm, ← Category.assoc,
      g.boundary_comm, Category.assoc]

/-- The identity modification gives the existing identity topological square. -/
@[simp] theorem boundarySquare_topological_identity (C : AlgebraicCompactification U AU) :
    (identity C).boundarySquare.topological =
      RelativeSquares.Square.id C.boundaryInclusion.analytic := by
  rfl

/-- The square of the composite is the existing composite of the two
geometric squares, with order g then f. -/
theorem boundarySquare_topological_comp
    (f : ProperCompactificationModification C D)
    (g : ProperCompactificationModification D E) :
    (f.comp g).boundarySquare.topological =
      g.boundarySquare.topological.comp f.boundarySquare.topological := by
  rfl

/-- The prescribed cohomology map of the identity modification is identity. -/
@[simp] theorem canonicalBettiMap_identity (C : AlgebraicCompactification U AU) (n : ℤ) :
    (identity C).canonicalBettiMap n = 𝟙 (compactSupportBetti C n) := by
  simpa only [canonicalBettiMap_eq_square, AlgebraicRelativeSquare.relativePullback,
    boundarySquare_topological_identity] using
      (RelativeSquares.Square.bettiMap_id C.boundaryInclusion.analytic n)

/-- For C <- D <- E, the prescribed pullback is f* followed by g*.
This is the existing contravariant square law applied to the actual maps. -/
theorem canonicalBettiMap_comp
    (f : ProperCompactificationModification C D)
    (g : ProperCompactificationModification D E) (n : ℤ) :
    (f.comp g).canonicalBettiMap n = f.canonicalBettiMap n ≫ g.canonicalBettiMap n := by
  simpa only [canonicalBettiMap_eq_square, AlgebraicRelativeSquare.relativePullback,
    boundarySquare_topological_comp] using
      (RelativeSquares.Square.bettiMap_comp
        g.boundarySquare.topological f.boundarySquare.topological n)

/-- The specified cohomology map depends only on the two actual continuous
maps in the boundary square. Equality of algebraic maps is not required. -/
theorem canonicalBettiMap_congr
    (f g : ProperCompactificationModification C D)
    (hambient : f.modification.analytic = g.modification.analytic)
    (hboundary : f.boundaryMap.analytic = g.boundaryMap.analytic)
    (n : ℤ) : f.canonicalBettiMap n = g.canonicalBettiMap n := by
  have hs : f.boundarySquare.topological = g.boundarySquare.topological := by
    have hext :
        ∀ S T : RelativeSquares.Square D.boundaryInclusion.analytic C.boundaryInclusion.analytic,
          S.left = T.left → S.right = T.right → S = T := by
      intro S T hleft hright
      cases S
      cases T
      cases hleft
      cases hright
      rfl
    exact hext _ _ hboundary hambient
  simpa only [canonicalBettiMap_eq_square, AlgebraicRelativeSquare.relativePullback] using
    congrArg
      (fun S : RelativeSquares.Square D.boundaryInclusion.analytic C.boundaryInclusion.analytic =>
        S.bettiMap n) hs

end ProperCompactificationModification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
