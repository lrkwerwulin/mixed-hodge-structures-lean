import CodexAIGCLogarithmicFactorDerivative

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicNormalTuple

open AlternatingCoordinateExpansion ComplexAlternatingWedge LogarithmicFactorDerivative
  RightWedgeAlternatize

variable {d p : ℕ}

def extendTuple (v : Fin p → E d) : (m : ℕ) → (Fin m → Fin d) → Fin (p+m) → E d
  | 0, _ => v
  | m+1, K => Fin.snoc (extendTuple v m (Fin.init K)) (Pi.single (K (Fin.last m)) 1)

private theorem values_zero (v : Fin p → E d) (j : Fin d) (hv : ∀ i, v i j = 0) :
    ∀ (m : ℕ) (K : Fin m → Fin d), (∀ i, K i ≠ j) →
      ∀ i, extendTuple v m K i j = 0 := by
  intro m
  induction m with
  | zero => intro _ _ i; exact hv i
  | succ m ih =>
      intro K hK i
      refine Fin.lastCases ?_ (fun r => ?_) i
      · simp only [extendTuple, Fin.snoc_last]
        simp [Pi.single_apply, Ne.symm (hK (Fin.last m))]
      · rw [extendTuple, Fin.snoc_castSucc]
        exact ih (Fin.init K) (fun q => hK q.castSucc) r

/-- Evaluating on tangent vectors followed by the ordered normal unit
vectors extracts the original coefficient with its precise denominator. -/
theorem evaluate (a : E d → Form d p) (z : E d) (v : Fin p → E d) :
    ∀ (m : ℕ) (K : Fin m → Fin d), Function.Injective K → (∀ i j, v i (K j) = 0) →
      append a m K z (extendTuple v m K) = (∏ j, (z (K j))⁻¹) * a z v := by
  intro m
  induction m with
  | zero => intro K _ _; simp [append, extendTuple]
  | succ m ih =>
      intro K hK hv
      let j := K (Fin.last m)
      let l : E d →L[ℂ] ℂ := ContinuousLinearMap.proj j
      let u := extendTuple v m (Fin.init K)
      let b := append a m (Fin.init K) z
      let w : E d := Pi.single j 1
      have hw : l w = 1 := by simp [l, w]
      have hu : ∀ i, l (u i) = 0 := by
        apply values_zero v j (fun i => hv i (Fin.last m)) m (Fin.init K)
        intro i h
        exact Fin.castSucc_ne_last i (hK h)
      have hnorm := RightAlternatingWedge.wedge_snoc (p+m) b (one l) l
        (fun _ => rfl) u w hu (wedge b (one l)) (wedge_apply b (one l))
      have hb : b u = (∏ i : Fin m, (z ((Fin.init K) i))⁻¹) * a z v :=
        ih (Fin.init K) (fun _ _ h => Fin.castSucc_injective _ (hK h))
          (fun i j => hv i j.castSucc)
      change wedge b ((z j)⁻¹ • one l) (Fin.snoc u w) = _
      rw [wedge_smul_right, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hnorm, hw,
        mul_one, hb, Fin.prod_univ_castSucc]
      change (z j)⁻¹ * ((∏ i : Fin m, (z (K i.castSucc))⁻¹) * a z v) =
        ((∏ i : Fin m, (z (K i.castSucc))⁻¹) * (z j)⁻¹) * a z v
      ring

#print axioms evaluate

end CodexAIGC.LogarithmicNormalTuple
