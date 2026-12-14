import CodexAIGCAlexanderWhitneyFaces
import Mathlib.Algebra.BigOperators.Fin

/-! The shared-vertex cancellation underlying canonical cup Leibniz.
All signs below are genuine alternating boundary signs. -/
noncomputable section
open CategoryTheory Opposite
open scoped BigOperators Simplicial
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R]

lemma aw_sum_split (p q : ℕ) {A : Type*} [AddCommMonoid A]
    (f : Fin (p+q+2) → A) :
    ∑ i : Fin (p+q+2), f i =
      (∑ j : Fin (p+1), f (awLeftFaceIndex p q j)) +
        ∑ j : Fin (q+1), f (awRightFaceIndex p q j) := by
  let e : Fin ((p+1)+(q+1)) ≃ Fin (p+q+2) := finCongr (by omega)
  rw [← e.sum_comp f]
  rw [Fin.sum_univ_add]
  rfl

lemma aw_shared_vertex_cancellation (p q : ℕ)
    (f : Fin (p+2) → R) (g : Fin (q+2) → R) :
    (∑ j : Fin (p+1), (-1 : R)^j.val * f j.castSucc) * g 0 +
      (-1 : R)^(p+1) * f (Fin.last (p+1)) *
        (∑ j : Fin (q+1), (-1 : R)^j.val * g j.succ) =
    (∑ j : Fin (p+2), (-1 : R)^j.val * f j) * g 0 +
      (-1 : R)^p * f (Fin.last (p+1)) *
        (∑ j : Fin (q+2), (-1 : R)^j.val * g j) := by
  rw [Fin.sum_univ_castSucc (fun j : Fin (p+2) => (-1 : R)^j.val * f j),
    Fin.sum_univ_succ (fun j : Fin (q+2) => (-1 : R)^j.val * g j)]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
    pow_zero, one_mul, pow_succ]
  simp_rw [mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The canonical right side of Leibniz, expressed on the common actual
degree p+q+1. The front enlargement includes the explicit degree cast. -/
def awLeibnizCochain (S : SSet.{0}) (p q : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X p))
    (β : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X q)) :
    Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X (p+q+1)) :=
  assignmentCochain S (p+q+1) fun σ =>
    (((S.chainComplex (ModuleCat.of R R)).d (p+1) p).hom.dualMap α)
        (simplexGenerator S (p+1) (S.map (awEnlargedFront p q).op σ)) *
      β (simplexGenerator S q (S.map (awEnlargedBack p q).op σ)) +
    (-1 : R)^p *
      α (simplexGenerator S p (S.map (alexanderWhitneyFront p (q+1)).op σ)) *
      (((S.chainComplex (ModuleCat.of R R)).d (q+1) q).hom.dualMap β)
        (simplexGenerator S (q+1) (S.map (alexanderWhitneyBack p (q+1)).op σ))

lemma simplicialCochain_coboundary_generator (S : SSet.{0}) (n : ℕ)
    (α : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n))
    (σ : S.obj (op (SimplexCategory.mk (n+1)))) :
    (((S.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap α)
      (simplexGenerator S (n+1) σ) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • α (simplexGenerator S n (S.δ i σ)) := by
  have he : assignmentCochain S n (fun τ => α (simplexGenerator S n τ)) = α := by
    apply simplicialCochain_ext S n
    intro τ
    exact assignmentCochain_generator S n _ τ
  rw [← he]
  simpa only [assignmentCochain_generator] using
    assignmentCochain_coboundary S n (fun τ => α (simplexGenerator S n τ)) σ

end CodexAIGC.MixedHodge.NativeSingularCochains

