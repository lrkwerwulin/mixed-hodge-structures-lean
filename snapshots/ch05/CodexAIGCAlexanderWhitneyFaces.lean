import CodexAIGCSimplicialAlexanderWhitneyCup

/-! Actual simplex-category identities for the front/back restrictions.
The two shared-vertex identities isolate the terms cancelled in Leibniz. -/
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeSingularCochains

def awLeftFaceIndex (p q : ℕ) (j : Fin (p+1)) : Fin (p+q+2) :=
  ⟨j.val, by omega⟩
def awRightFaceIndex (p q : ℕ) (j : Fin (q+1)) : Fin (p+q+2) :=
  ⟨p+1+j.val, by omega⟩

def awEnlargedFront (p q : ℕ) :
    SimplexCategory.mk (p+1) ⟶ SimplexCategory.mk (p+q+1) :=
  alexanderWhitneyFront (p+1) q ≫
    eqToHom (congrArg SimplexCategory.mk (by omega : (p+1)+q = p+q+1))

def awEnlargedBack (p q : ℕ) :
    SimplexCategory.mk q ⟶ SimplexCategory.mk (p+q+1) :=
  alexanderWhitneyBack (p+1) q ≫
    eqToHom (congrArg SimplexCategory.mk (by omega : (p+1)+q = p+q+1))

lemma aw_front_left (p q : ℕ) (j : Fin (p+1)) :
    alexanderWhitneyFront p q ≫ SimplexCategory.δ (awLeftFaceIndex p q j) =
      SimplexCategory.δ j.castSucc ≫ awEnlargedFront p q := by
  ext k
  simp only [alexanderWhitneyFront, awLeftFaceIndex, SimplexCategory.δ,
    SimplexCategory.mkHom, SimplexCategory.comp_toOrderHom,
    SimplexCategory.Hom.toOrderHom_mk, OrderHom.comp_coe,
    OrderEmbedding.toOrderHom_coe, Function.comp_apply,
    Fin.succAboveOrderEmb_apply, Fin.succAbove, awEnlargedFront,
    SimplexCategory.eqToHom_toOrderHom]
  split_ifs <;> simp_all
  all_goals omega

lemma aw_back_left (p q : ℕ) (j : Fin (p+1)) :
    alexanderWhitneyBack p q ≫ SimplexCategory.δ (awLeftFaceIndex p q j) =
      awEnlargedBack p q := by
  ext k
  simp only [alexanderWhitneyBack, awLeftFaceIndex, SimplexCategory.δ,
    SimplexCategory.mkHom, SimplexCategory.comp_toOrderHom,
    SimplexCategory.Hom.toOrderHom_mk, OrderHom.comp_coe,
    OrderEmbedding.toOrderHom_coe, Function.comp_apply,
    Fin.succAboveOrderEmb_apply, Fin.succAbove, awEnlargedBack,
    SimplexCategory.eqToHom_toOrderHom]
  split_ifs <;> simp_all
  all_goals omega

lemma aw_front_right (p q : ℕ) (j : Fin (q+1)) :
    alexanderWhitneyFront p q ≫ SimplexCategory.δ (awRightFaceIndex p q j) =
      alexanderWhitneyFront p (q+1) := by
  ext k
  simp only [alexanderWhitneyFront, awRightFaceIndex, SimplexCategory.δ,
    SimplexCategory.mkHom, SimplexCategory.comp_toOrderHom,
    SimplexCategory.Hom.toOrderHom_mk, OrderHom.comp_coe,
    OrderEmbedding.toOrderHom_coe, Function.comp_apply,
    Fin.succAboveOrderEmb_apply, Fin.succAbove]
  split_ifs <;> simp_all
  all_goals omega

lemma aw_back_right (p q : ℕ) (j : Fin (q+1)) :
    alexanderWhitneyBack p q ≫ SimplexCategory.δ (awRightFaceIndex p q j) =
      SimplexCategory.δ j.succ ≫ alexanderWhitneyBack p (q+1) := by
  ext k
  simp only [alexanderWhitneyBack, awRightFaceIndex, SimplexCategory.δ,
    SimplexCategory.mkHom, SimplexCategory.comp_toOrderHom,
    SimplexCategory.Hom.toOrderHom_mk, OrderHom.comp_coe,
    OrderEmbedding.toOrderHom_coe, Function.comp_apply,
    Fin.succAboveOrderEmb_apply, Fin.succAbove]
  split_ifs <;> simp_all
  all_goals omega

lemma aw_front_shared (p q : ℕ) :
    SimplexCategory.δ (Fin.last (p+1)) ≫ awEnlargedFront p q =
      alexanderWhitneyFront p (q+1) := by
  ext k
  simp [awEnlargedFront, alexanderWhitneyFront, SimplexCategory.δ,
    SimplexCategory.eqToHom_toOrderHom, Fin.succAbove_last]

lemma aw_back_shared (p q : ℕ) :
    SimplexCategory.δ (0 : Fin (q+2)) ≫ alexanderWhitneyBack p (q+1) =
      awEnlargedBack p q := by
  ext k
  simp [awEnlargedBack, alexanderWhitneyBack, SimplexCategory.δ,
    SimplexCategory.eqToHom_toOrderHom]
  omega
end CodexAIGC.MixedHodge.NativeSingularCochains


