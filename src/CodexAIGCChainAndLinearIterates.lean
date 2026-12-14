import CodexAIGCChainLocalNilpotence
import CodexAIGCGeneratorEventualSubspace

/-! Dictionary between actual native chain-map iterates and the actual linear
term recursion, with genuine iterate naturality from a proved chain square. -/
noncomputable section
open CategoryTheory
namespace CodexAIGC.MixedHodge.ChainLocalNilpotence
variable {R : Type} [Ring R] {C D : ChainComplex (ModuleCat.{0} R) ℕ}

lemma iterate_f_eq_linear_iterate (S : C ⟶ C) (n k : ℕ) :
    ((iterate S k).f n).hom = GeneratorEventualSubspace.iterate (S.f n).hom k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (S.f n).hom.comp ((iterate S k).f n).hom =
      (S.f n).hom.comp (GeneratorEventualSubspace.iterate (S.f n).hom k)
    rw [ih]

lemma iterate_naturality (S : C ⟶ C) (T : D ⟶ D) (p : C ⟶ D)
    (hp : p ≫ T = S ≫ p) (k : ℕ) : p ≫ iterate T k = iterate S k ≫ p := by
  induction k with
  | zero => simp only [iterate,Category.id_comp,Category.comp_id]
  | succ k ih =>
    change p ≫ (iterate T k ≫ T) = (iterate S k ≫ S) ≫ p
    calc
      p ≫ (iterate T k ≫ T) = (p ≫ iterate T k) ≫ T := (Category.assoc _ _ _).symm
      _ = (iterate S k ≫ p) ≫ T := by rw [ih]
      _ = iterate S k ≫ (p ≫ T) := Category.assoc _ _ _
      _ = iterate S k ≫ (S ≫ p) := by rw [hp]
      _ = (iterate S k ≫ S) ≫ p := (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.ChainLocalNilpotence
