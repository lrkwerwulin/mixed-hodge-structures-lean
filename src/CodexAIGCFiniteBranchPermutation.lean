import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Embedding

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.FiniteBranchPermutation
variable {r d : ℕ} (h : r ≤ d) (s : Equiv.Perm (Fin r))

def ambient : Equiv.Perm (Fin d) :=
  s.extendDomain (Fin.castLEEmb h).toEquivRange

theorem ambient_apply (j : Fin r) : ambient h s (Fin.castLE h j) = Fin.castLE h (s j) := by
  exact Equiv.Perm.extendDomain_apply_image s (Fin.castLEEmb h).toEquivRange j

theorem exists_ordered {k : ℕ} (hk : k ≤ r) (f : Fin k ↪ Fin r) :
    ∃ s : Equiv.Perm (Fin r), ∀ j, s (Fin.castLE hk j) = f j :=
  Equiv.Perm.exists_extending_pair (Fin.castLE hk) f
    (Fin.castLE_injective hk) f.injective

end CodexAIGC.FiniteBranchPermutation
