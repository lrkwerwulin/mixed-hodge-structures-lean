import CodexAIGCPuncturedPolydiskProduct
import Mathlib.Topology.Homotopy.Contractible

/-! The actual punctured coordinate neighbourhood retracts up to homotopy
to its compact normal torus, with the fixed angular projection as forward map. -/
noncomputable section
set_option autoImplicit false
open ContinuousMap
namespace CodexAIGC.PuncturedPolydiskNormalHomotopy
open PuncturedPolydiskProduct
variable {d : ℕ}

abbrev NormalTorus (K : Finset (Fin d)) := ↥K → AddCircle (1 : ℝ)

def equiv (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ∀ i ∈ K, c i = 0) :
    ↥(domain K c r) ≃ₕ NormalTorus K := by
  letI : ContractibleSpace (Parameter K c r) := contractible K c r hr
  let e := Classical.choice (ContractibleSpace.hequiv_unit (Parameter K c r))
  exact (model K c r hc).toHomotopyEquiv.trans
    ((e.prodCongr (HomotopyEquiv.refl (NormalTorus K))).trans
      (Homeomorph.uniqueProd Unit (NormalTorus K)).toHomotopyEquiv)

/-- The selected equivalence uses the original polar model's normal angles. -/
theorem equiv_apply (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ∀ i ∈ K, c i = 0) (x : ↥(domain K c r)) :
    equiv K c r hr hc x = (model K c r hc x).2 := by
  rfl

theorem normal_compact (K : Finset (Fin d)) : CompactSpace (NormalTorus K) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  infer_instance

theorem normal_t2 (K : Finset (Fin d)) : T2Space (NormalTorus K) := by
  infer_instance

end CodexAIGC.PuncturedPolydiskNormalHomotopy
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.equiv
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.equiv_apply
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.normal_compact
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.normal_t2
