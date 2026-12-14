import CodexAIGCPuncturedDiscEulerOperator

noncomputable section
set_option autoImplicit false

open Set

namespace CodexAIGC.PuncturedDiscEulerOperator

open PuncturedDiscDescent PuncturedDiscEulerSplit

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {r : ℝ} {P : Set E} {Q : Set F} {z₀ : ℂ}

/-- The two parts of the normalized splitting on an arbitrary fibre depend
only on the restriction of the coefficient to that fibre. -/
theorem split_fibre_congr (hP : IsOpen P) (hQ : IsOpen Q)
    (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (P ×ˢ puncturedDisc r)) (g : functions (Q ×ˢ puncturedDisc r))
    {p : E} (hp : p ∈ P) {q : F} (hq : q ∈ Q)
    (h : ∀ z ∈ puncturedDisc r, f.val (p,z) = g.val (q,z)) :
    (split hP hr hz₀ f).1.val p = (split hQ hr hz₀ g).1.val q ∧
      ∀ z ∈ puncturedDisc r,
        (split hP hr hz₀ f).2.val (p,z) = (split hQ hr hz₀ g).2.val (q,z) := by
  obtain ⟨S⟩ := Data.nonempty hr hP f.property.1 hz₀
  obtain ⟨T⟩ := Data.nonempty hr hQ g.property.1 hz₀
  have hT (z : ℂ) (hz : z ∈ puncturedDisc r) :
      HasDerivAt (fun w => T.primitive (q,w)) ((f.val (p,z) - T.coefficient q) / z) z := by
    rw [h z hz]
    exact T.hasDerivAt hq hz
  have hBase := (S.based p hp).trans (T.based q hq).symm
  obtain ⟨hConst,hPrimitive⟩ := PuncturedDiscEulerUniqueness.unique
    hr (fun _ hz => S.hasDerivAt hp hz) hT hz₀ hBase
  have hSval := split_values hP hr hz₀ f S
  have hTval := split_values hQ hr hz₀ g T
  constructor
  · exact (hSval.1 hp).trans (hConst.trans (hTval.1 hq).symm)
  · intro z hz
    exact (hSval.2 ⟨hp,hz⟩).trans ((hPrimitive hz).trans (hTval.2 ⟨hq,hz⟩).symm)

#print axioms split_fibre_congr

end CodexAIGC.PuncturedDiscEulerOperator
