import Mathlib.LinearAlgebra.Span.Basic

/-! Finite linear combinations inherit eventual membership in an invariant
subspace. This algebraic helper is intended for actual subdivision maps:
generation and generator support shrinking are intermediate inputs. -/
noncomputable section
namespace CodexAIGC.MixedHodge.GeneratorEventualSubspace
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

def iterate (S : V →ₗ[R] V) : ℕ → (V →ₗ[R] V)
  | 0 => LinearMap.id
  | n+1 => S.comp (iterate S n)

lemma iterate_add (S : V →ₗ[R] V) (a b : ℕ) (x : V) :
    iterate S (a+b) x = iterate S b (iterate S a x) := by
  induction b with
  | zero => simp only [Nat.add_zero, iterate, LinearMap.id_apply]
  | succ b ih =>
    change S (iterate S (a+b) x) = S (iterate S b (iterate S a x))
    exact congrArg S ih

lemma iterate_mem (S : V →ₗ[R] V) (P : Submodule R V)
    (hP : ∀ x ∈ P, S x ∈ P) {x : V} (hx : x ∈ P) (n : ℕ) :
    iterate S n x ∈ P := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hP _ ih

lemma eventual_of_mem_iterate (S : V →ₗ[R] V) (P : Submodule R V)
    (hP : ∀ x ∈ P, S x ∈ P) {x : V} {k : ℕ} (hk : iterate S k x ∈ P) :
    ∀ n, k ≤ n → iterate S n x ∈ P := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [iterate_add]
  exact iterate_mem S P hP hk d

lemma eventual_of_span (S : V →ₗ[R] V) (P : Submodule R V)
    (hP : ∀ x ∈ P, S x ∈ P) (G : Set V)
    (hG : ∀ x ∈ G, ∃ k, iterate S k x ∈ P)
    {x : V} (hx : x ∈ Submodule.span R G) :
    ∃ k, iterate S k x ∈ P := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨0, P.zero_mem⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    refine ⟨max a b, ?_⟩
    rw [map_add]
    exact P.add_mem (eventual_of_mem_iterate S P hP ha _ (le_max_left _ _))
      (eventual_of_mem_iterate S P hP hb _ (le_max_right _ _))
  | smul r x hx ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a, ?_⟩
    rw [map_smul]
    exact P.smul_mem r ha

lemma eventual_of_generators (S : V →ₗ[R] V) (P : Submodule R V)
    (hP : ∀ x ∈ P, S x ∈ P) (G : Set V)
    (hspan : Submodule.span R G = ⊤)
    (hG : ∀ x ∈ G, ∃ k, iterate S k x ∈ P) (x : V) :
    ∃ k, iterate S k x ∈ P :=
  eventual_of_span S P hP G hG (by rw [hspan]; trivial)

end CodexAIGC.MixedHodge.GeneratorEventualSubspace
