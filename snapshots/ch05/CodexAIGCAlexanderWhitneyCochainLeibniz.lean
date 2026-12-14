import CodexAIGCAlexanderWhitneySimplicialFaces

/-! The canonical cup's actual coboundary is its actual Leibniz cochain.
This is an equality of native linear functionals, proved on generators. -/
noncomputable section
open CategoryTheory Opposite
open scoped BigOperators Simplicial
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R]

lemma aw_boundary_scalar_identity (p q : ℕ)
    (f : Fin (p+2) → R) (g : Fin (q+2) → R) :
    (∑ j : Fin (p+1), (-1 : R)^j.val * f j.castSucc * g 0) +
      (∑ j : Fin (q+1), (-1 : R)^(p+1+j.val) * f (Fin.last (p+1)) * g j.succ) =
    (∑ j : Fin (p+2), (-1 : R)^j.val * f j) * g 0 +
      (-1 : R)^p * f (Fin.last (p+1)) *
        (∑ j : Fin (q+2), (-1 : R)^j.val * g j) := by
  calc
    _ = (∑ j : Fin (p+1), (-1 : R)^j.val * f j.castSucc) * g 0 +
        (-1 : R)^(p+1) * f (Fin.last (p+1)) *
          (∑ j : Fin (q+1), (-1 : R)^j.val * g j.succ) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = _ := aw_shared_vertex_cancellation p q f g

lemma alexanderWhitneyCup_leibniz_generator (S : SSet.{0}) (p q : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q))
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    (((S.chainComplex (ModuleCat.of R R)).d (p+q+1) (p+q)).hom.dualMap
      (alexanderWhitneyCup S p q α β)) (simplexGenerator S (p+q+1) σ) =
      awLeibnizCochain S p q α β (simplexGenerator S (p+q+1) σ) := by
  rw [alexanderWhitneyCup_coboundary_generator]
  rw [awLeibnizCochain, assignmentCochain_generator]
  rw [simplicialCochain_coboundary_generator, simplicialCochain_coboundary_generator]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [aw_sum_split]
  simp_rw [aw_simplicial_front_left, aw_simplicial_back_left,
    aw_simplicial_front_right, aw_simplicial_back_right]
  let f : Fin (p+2) → R := fun j => α (simplexGenerator S p
    (S.δ j (S.map (awEnlargedFront p q).op σ)))
  let g : Fin (q+2) → R := fun j => β (simplexGenerator S q
    (S.δ j (S.map (alexanderWhitneyBack p (q+1)).op σ)))
  have hf : f (Fin.last (p+1)) = α (simplexGenerator S p
      (S.map (alexanderWhitneyFront p (q+1)).op σ)) := by
    dsimp [f]
    rw [aw_simplicial_front_shared]
  have hg : g 0 = β (simplexGenerator S q (S.map (awEnlargedBack p q).op σ)) := by
    dsimp [g]
    rw [aw_simplicial_back_shared]
  simpa only [f, g, hf, hg, awLeftFaceIndex, awRightFaceIndex, mul_assoc] using
    aw_boundary_scalar_identity p q f g

lemma alexanderWhitneyCup_leibniz (S : SSet.{0}) (p q : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q)) :
    ((S.chainComplex (ModuleCat.of R R)).d (p+q+1) (p+q)).hom.dualMap
      (alexanderWhitneyCup S p q α β) = awLeibnizCochain S p q α β := by
  apply simplicialCochain_ext S (p+q+1)
  intro σ
  exact alexanderWhitneyCup_leibniz_generator S p q α β σ
end CodexAIGC.MixedHodge.NativeSingularCochains
