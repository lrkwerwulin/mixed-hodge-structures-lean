import CodexAIGCAlternatingCoordinateExpansion
import CodexAIGCRightWedgeAlternatize

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.AlternatingCoordinateWedgeCoefficient

open AlternatingCoordinateExpansion ComplexAlternatingWedge ContinuousAlternatingMap

variable {d p : ℕ}

/-- The standard coordinate vectors indexed by an ordered tuple. -/
def coordinateTuple (J : Fin p → Fin d) : Fin p → E d :=
  fun r => Pi.single (J r) 1

def coordinateSet (J : Fin p → Fin d) : Finset (Fin d) :=
  Finset.univ.image J

theorem coordinateSet_remove (J : Fin (p+1) → Fin d) (hJ : Function.Injective J)
    (r : Fin (p+1)) :
    coordinateSet (J ∘ r.succAbove) = (coordinateSet J).erase (J r) := by
  ext j
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := Finset.mem_image.1 h
    have hne : j ≠ J r := fun e => r.succAbove_ne t (hJ (ht.trans e))
    exact Finset.mem_erase.2 ⟨hne, Finset.mem_image.2 ⟨r.succAbove t, Finset.mem_univ _, ht⟩⟩
  · intro h
    obtain ⟨hne, hj⟩ := Finset.mem_erase.1 h
    obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hj
    have htr : t ≠ r := fun e => hne (ht.symm.trans (congrArg J e))
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq htr
    exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, (congrArg J hu).trans ht⟩

theorem wedge_zero (a : Alt p (E d)) (i : Fin d) (J : Fin (p+1) → Fin d)
    (h : ∀ r, J r ≠ i) :
    wedge a (RightWedgeAlternatize.one (ContinuousLinearMap.proj i)) (coordinateTuple J) = 0 := by
  apply RightWedgeAlternatize.wedge_kernel
  intro r
  change (Pi.single (J r) (1 : ℂ) : E d) i = 0
  simp [Ne.symm (h r)]

/-- Appending a coordinate covector extracts exactly the coefficient on
the tuple with that coordinate removed, with the right-wedge sign. -/
theorem wedge_at (a : Alt p (E d)) (i : Fin d) (J : Fin (p+1) → Fin d)
    (hJ : Function.Injective J) (r : Fin (p+1)) (h : J r = i) :
    wedge a (RightWedgeAlternatize.one (ContinuousLinearMap.proj i)) (coordinateTuple J) =
      (-1 : ℂ)^p * ((-1 : ℂ)^r.val * a (r.removeNth (coordinateTuple J))) := by
  let l : E d →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let v := coordinateTuple J
  have h1 : l (v r) = 1 := by
    change (Pi.single (J r) (1 : ℂ) : E d) i = 1
    simp [h]
  have h0 (s : Fin (p+1)) (hs : s ≠ r) : l (v s) = 0 := by
    have hsi : J s ≠ i := fun e => hs (hJ (e.trans h.symm))
    change (Pi.single (J s) (1 : ℂ) : E d) i = 0
    simp [Ne.symm hsi]
  have hsum : (∑ s : Fin (p+1), (-1 : ℤ)^s.val •
      (l.smulRight a) (v s) (s.removeNth v)) =
        (-1 : ℤ)^r.val • (l.smulRight a) (v r) (r.removeNth v) := by
    apply Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
    intro s _ hs
    change (-1 : ℤ)^s.val • (l (v s) * a (s.removeNth v)) = 0
    rw [h0 s hs, zero_mul, smul_zero]
  change wedge a (RightWedgeAlternatize.one l) v =
    (-1 : ℂ)^p * ((-1 : ℂ)^r.val * a (r.removeNth v))
  rw [RightWedgeAlternatize.wedge_eq, ContinuousAlternatingMap.smul_apply,
    alternatizeUncurryFin_apply, hsum]
  change (-1 : ℂ)^p * ((-1 : ℤ)^r.val • (l (v r) * a (r.removeNth v))) = _
  simp only [h1, one_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

#print axioms coordinateSet_remove
#print axioms wedge_at
#print axioms wedge_zero

end CodexAIGC.AlternatingCoordinateWedgeCoefficient
