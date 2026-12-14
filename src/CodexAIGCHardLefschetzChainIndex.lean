import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Module

/-! Reindex primitive chains by their integer degree and their distance
from the nearer end of the chain. These are actual indexing equivalences. -/
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

def hardChainDegreeIndex (i : Σ m : ℕ, Fin (m + 1)) : ℤ × ℕ :=
  (-(i.1 : ℤ) + 2 * (i.2.val : ℤ), min i.2.val (i.1 - i.2.val))

theorem hardChainDegreeIndex_injective : Function.Injective hardChainDegreeIndex := by
  rintro ⟨m, a⟩ ⟨n, b⟩ h
  have hk := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change -(m : ℤ) + 2 * (a.val : ℤ) = -(n : ℤ) + 2 * (b.val : ℤ) at hk
  change min a.val (m - a.val) = min b.val (n - b.val) at hr
  have ha := a.isLt
  have hb := b.isLt
  have hm : m = n := by omega
  subst n
  have hab : a = b := Fin.ext (by omega)
  subst b
  rfl

theorem hardChainDegreeIndex_surjective : Function.Surjective hardChainDegreeIndex := by
  rintro ⟨k, r⟩
  cases k with
  | ofNat n =>
    refine ⟨⟨n + 2 * r, ⟨n + r, by omega⟩⟩, ?_⟩
    apply Prod.ext
    · change -((n + 2 * r : ℕ) : ℤ) + 2 * ((n + r : ℕ) : ℤ) = (n : ℤ)
      push_cast; omega
    · change min (n + r) (n + 2 * r - (n + r)) = r
      omega
  | negSucc n =>
    refine ⟨⟨n + 1 + 2 * r, ⟨r, by omega⟩⟩, ?_⟩
    apply Prod.ext
    · change -((n + 1 + 2 * r : ℕ) : ℤ) + 2 * (r : ℤ) = Int.negSucc n
      omega
    · change min r (n + 1 + 2 * r - r) = r
      omega

noncomputable def hardChainDegreeEquiv : (Σ m : ℕ, Fin (m + 1)) ≃ ℤ × ℕ :=
  Equiv.ofBijective hardChainDegreeIndex
    ⟨hardChainDegreeIndex_injective, hardChainDegreeIndex_surjective⟩

end CodexAIGC.MixedHodge.Sl2Lefschetz

