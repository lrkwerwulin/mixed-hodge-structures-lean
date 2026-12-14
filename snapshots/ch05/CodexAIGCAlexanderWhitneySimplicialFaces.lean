import CodexAIGCAlexanderWhitneyLeibniz

/-! Actual simplicial-set pullback identities for Alexander--Whitney
front/back faces, obtained from the simplex-category equalities. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable (S : SSet.{0}) (p q : ℕ)

lemma aw_simplicial_front_left (j : Fin (p+1))
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    S.map (alexanderWhitneyFront p q).op (S.δ (awLeftFaceIndex p q j) σ) =
      S.δ j.castSucc (S.map (awEnlargedFront p q).op σ) := by
  have h := congrArg (fun f => S.map f.op σ) (aw_front_left p q j)
  simpa only [op_comp, Functor.map_comp, types_comp_apply, SimplicialObject.δ] using h

lemma aw_simplicial_back_left (j : Fin (p+1))
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    S.map (alexanderWhitneyBack p q).op (S.δ (awLeftFaceIndex p q j) σ) =
      S.map (awEnlargedBack p q).op σ := by
  have h := congrArg (fun f => S.map f.op σ) (aw_back_left p q j)
  simpa only [op_comp, Functor.map_comp, types_comp_apply, SimplicialObject.δ] using h

lemma aw_simplicial_front_right (j : Fin (q+1))
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    S.map (alexanderWhitneyFront p q).op (S.δ (awRightFaceIndex p q j) σ) =
      S.map (alexanderWhitneyFront p (q+1)).op σ := by
  have h := congrArg (fun f => S.map f.op σ) (aw_front_right p q j)
  simpa only [op_comp, Functor.map_comp, types_comp_apply, SimplicialObject.δ] using h

lemma aw_simplicial_back_right (j : Fin (q+1))
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    S.map (alexanderWhitneyBack p q).op (S.δ (awRightFaceIndex p q j) σ) =
      S.δ j.succ (S.map (alexanderWhitneyBack p (q+1)).op σ) := by
  have h := congrArg (fun f => S.map f.op σ) (aw_back_right p q j)
  simpa only [op_comp, Functor.map_comp, types_comp_apply, SimplicialObject.δ] using h

lemma aw_simplicial_front_shared
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    S.δ (Fin.last (p+1)) (S.map (awEnlargedFront p q).op σ) =
      S.map (alexanderWhitneyFront p (q+1)).op σ := by
  have h := congrArg (fun f => S.map f.op σ) (aw_front_shared p q)
  simpa only [op_comp, Functor.map_comp, types_comp_apply, SimplicialObject.δ] using h

lemma aw_simplicial_back_shared
    (σ : S.obj (op (SimplexCategory.mk (p+q+1)))) :
    S.δ (0 : Fin (q+2)) (S.map (alexanderWhitneyBack p (q+1)).op σ) =
      S.map (awEnlargedBack p q).op σ := by
  have h := congrArg (fun f => S.map f.op σ) (aw_back_shared p q)
  simpa only [op_comp, Functor.map_comp, types_comp_apply, SimplicialObject.δ] using h
end CodexAIGC.MixedHodge.NativeSingularCochains

