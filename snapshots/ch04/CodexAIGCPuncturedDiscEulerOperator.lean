import CodexAIGCPuncturedDiscEulerLinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CodexAIGC.PuncturedDiscEulerOperator

open PuncturedDiscDescent PuncturedDiscEulerSplit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic functions on an open set are represented by zero
extensions to the coordinate space. -/
def functions (U : Set E) : Submodule ℂ (E → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f U ∧ ∀ x ∉ U, f x = 0}
  zero_mem' := ⟨fun _ _ => analyticAt_const, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf0⟩ ⟨hg,hg0⟩
    exact ⟨fun x hx => (hf x hx).add (hg x hx), fun x hx => by simp [hf0 x hx,hg0 x hx]⟩
  smul_mem' := by
    rintro c f ⟨hf,hf0⟩
    exact ⟨fun x hx => analyticAt_const.mul (hf x hx), fun x hx => by simp [hf0 x hx]⟩

private def zeroExtension {U : Set E} (hU : IsOpen U) (f : E → ℂ)
    (hf : AnalyticOnNhd ℂ f U) : functions U where
  val := U.indicator f
  property := ⟨fun x hx => (hf x hx).congr ((hU.eventually_mem hx).mono
    (fun _ hy => (indicator_of_mem hy f).symm)), fun _ hx => indicator_of_notMem hx _⟩

private theorem extension_value {U : Set E} (hU : IsOpen U) (f : E → ℂ)
    (hf : AnalyticOnNhd ℂ f U) {x : E} (hx : x ∈ U) :
    (zeroExtension hU f hf).val x = f x :=
  indicator_of_mem hx f

private theorem ext_of_eqOn {U : Set E} {a b : functions U}
    (h : EqOn a.val b.val U) : a = b := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · exact h hx
  · exact (a.property.2 x hx).trans (b.property.2 x hx).symm

variable {r : ℝ} {P : Set E} {z₀ : ℂ}

private theorem isOpen_punctured : IsOpen (puncturedDisc r) := by
  change IsOpen ({0}ᶜ ∩ {z : ℂ | ‖z‖ < r})
  exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)

private def pack {f : E × ℂ → ℂ} (hP : IsOpen P) (S : Data r P z₀ f) :
    functions P × functions (P ×ˢ puncturedDisc r) :=
  (zeroExtension hP S.coefficient S.coefficient_analytic,
    zeroExtension (hP.prod isOpen_punctured) S.primitive S.primitive_analytic)

private theorem pack_unique {f : E × ℂ → ℂ} (hP : IsOpen P) (hr : 0 < r)
    (hz₀ : z₀ ∈ puncturedDisc r) (S T : Data r P z₀ f) :
    pack hP S = pack hP T := by
  apply Prod.ext
  · apply ext_of_eqOn
    intro p hp
    exact (extension_value hP S.coefficient S.coefficient_analytic hp).trans
      ((S.unique T hr hz₀ hp).1.trans (extension_value hP T.coefficient T.coefficient_analytic hp).symm)
  · apply ext_of_eqOn
    rintro ⟨p,z⟩ hpz
    exact (extension_value (hP.prod isOpen_punctured) S.primitive S.primitive_analytic hpz).trans
      (((S.unique T hr hz₀ hpz.1).2 hpz.2).trans
        (extension_value (hP.prod isOpen_punctured) T.primitive T.primitive_analytic hpz).symm)

private def chosen (hP : IsOpen P) (hr : 0 < r)
    (hz₀ : z₀ ∈ puncturedDisc r) (f : functions (P ×ˢ puncturedDisc r)) : Data r P z₀ f.val :=
  Classical.choice (Data.nonempty hr hP f.property.1 hz₀)

/-- The constant coefficient and the primitive with prescribed zero
value constitute a linear operator on the holomorphic sections. -/
def split (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r) :
    functions (P ×ˢ puncturedDisc r) →ₗ[ℂ] functions P × functions (P ×ˢ puncturedDisc r) where
  toFun f := pack hP (chosen hP hr hz₀ f)
  map_add' := by
    intro f g
    let S := chosen hP hr hz₀ f
    let T := chosen hP hr hz₀ g
    have h := pack_unique hP hr hz₀ (chosen hP hr hz₀ (f+g)) (S.add T)
    refine h.trans ?_
    apply Prod.ext
    · apply ext_of_eqOn
      intro p hp
      change (zeroExtension hP (S.add T).coefficient (S.add T).coefficient_analytic).val p =
        (zeroExtension hP S.coefficient S.coefficient_analytic).val p +
          (zeroExtension hP T.coefficient T.coefficient_analytic).val p
      simp only [extension_value hP _ _ hp, Data.add]
    · apply ext_of_eqOn
      intro x hx
      change (zeroExtension (hP.prod isOpen_punctured) (S.add T).primitive (S.add T).primitive_analytic).val x =
        (zeroExtension (hP.prod isOpen_punctured) S.primitive S.primitive_analytic).val x +
          (zeroExtension (hP.prod isOpen_punctured) T.primitive T.primitive_analytic).val x
      simp only [extension_value (hP.prod isOpen_punctured) _ _ hx, Data.add]
  map_smul' := by
    intro c f
    let S := chosen hP hr hz₀ f
    have h := pack_unique hP hr hz₀ (chosen hP hr hz₀ (c • f)) (S.scale c)
    refine h.trans ?_
    apply Prod.ext
    · apply ext_of_eqOn
      intro p hp
      change (zeroExtension hP (S.scale c).coefficient (S.scale c).coefficient_analytic).val p =
        c * (zeroExtension hP S.coefficient S.coefficient_analytic).val p
      simp only [extension_value hP _ _ hp, Data.scale, Data.mulParameter]
    · apply ext_of_eqOn
      intro x hx
      change (zeroExtension (hP.prod isOpen_punctured) (S.scale c).primitive (S.scale c).primitive_analytic).val x =
        c * (zeroExtension (hP.prod isOpen_punctured) S.primitive S.primitive_analytic).val x
      simp only [extension_value (hP.prod isOpen_punctured) _ _ hx, Data.scale, Data.mulParameter]

/-- The bundled operator agrees pointwise with any normalized Euler
splitting of the same coefficient. -/
theorem split_values (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (f : functions (P ×ˢ puncturedDisc r)) (S : Data r P z₀ f.val) :
    EqOn (split hP hr hz₀ f).1.val S.coefficient P ∧
      EqOn (split hP hr hz₀ f).2.val S.primitive (P ×ˢ puncturedDisc r) := by
  have h : split hP hr hz₀ f = pack hP S :=
    pack_unique hP hr hz₀ (chosen hP hr hz₀ f) S
  rw [h]
  exact ⟨fun _ hp => extension_value hP S.coefficient S.coefficient_analytic hp,
    fun _ hx => extension_value (hP.prod isOpen_punctured) S.primitive S.primitive_analytic hx⟩

#print axioms split
#print axioms split_values

end CodexAIGC.PuncturedDiscEulerOperator
