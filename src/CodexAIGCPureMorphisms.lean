import CodexAIGCPureHodge
import CodexAIGCFilteredLinearMap
import CodexAIGCPureDecomposition

/-! Same-weight pure Hodge morphisms preserve the derived components and are
strict for the Hodge filtration. Strictness is proved from opposedness, rather
than required in the morphism definition. -/

noncomputable section

namespace CodexAIGC.FilteredLinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Preservation of complementary pairs implies strictness for the first steps. -/
theorem strict_of_isCompl (f : M →ₗ[R] N)
    (P P' : Submodule R M) (Q Q' : Submodule R N)
    (hP : IsCompl P P') (hQ : IsCompl Q Q')
    (hf : ∀ x ∈ P, f x ∈ Q) (hf' : ∀ x ∈ P', f x ∈ Q') :
    Strict f P Q := by
  apply (strict_iff_preserves_and_lift f P Q).mpr
  refine ⟨hf, ?_⟩
  intro y hy hqy
  obtain ⟨x, hx⟩ := hy
  have hxs : x ∈ P ⊔ P' := by rw [hP.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxs
  have hsum : f a + f b = y := by rw [← map_add, hab, hx]
  have hbq : f b ∈ Q := by
    have heq : f b = y - f a := by rw [← hsum]; abel
    rw [heq]
    exact Q.sub_mem hqy (hf a ha)
  have hzero : f b = 0 := Submodule.disjoint_def.mp hQ.disjoint (f b) hbq (hf' b hb)
  exact ⟨a, ha, by simpa [hzero] using hsum⟩

end CodexAIGC.FilteredLinearMap

namespace CodexAIGC.MixedHodge

open Complexification

variable {V V' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  {k : ℤ} {H : PureHodgeStructure V k} {H' : PureHodgeStructure V' k}

namespace PureHodgeMorphism

theorem preserves_step (f : PureHodgeMorphism H H') (p : ℤ)
    {x : Carrier V} (hx : x ∈ H.hodge.step p) :
    f.linear.baseChange ℂ x ∈ H'.hodge.step p :=
  f.preserves p (Submodule.mem_map_of_mem hx)

/-- Actual scalar extension of a rational map preserves conjugate filtration steps. -/
theorem preserves_conj_step (f : PureHodgeMorphism H H') (p : ℤ)
    {x : Carrier V} (hx : x ∈ conjSubmodule (H.hodge.step p)) :
    f.linear.baseChange ℂ x ∈ conjSubmodule (H'.hodge.step p) := by
  rw [mem_conjSubmodule] at hx ⊢
  rw [← baseChange_conj]
  exact f.preserves_step p hx

theorem preserves_component (f : PureHodgeMorphism H H') (p q : ℤ)
    {x : Carrier V} (hx : x ∈ H.component p q) :
    f.linear.baseChange ℂ x ∈ H'.component p q := by
  by_cases hpq : p + q = k
  · rw [PureHodgeStructure.component_on_weight H p q hpq] at hx
    rw [PureHodgeStructure.component_on_weight H' p q hpq]
    exact ⟨f.preserves_step p hx.1, f.preserves_conj_step q hx.2⟩
  · rw [PureHodgeStructure.component_off_weight H p q hpq] at hx
    have hxzero : x = 0 := hx
    simp [hxzero]

theorem component_map_le (f : PureHodgeMorphism H H') (p q : ℤ) :
    (H.component p q).map (f.linear.baseChange ℂ) ≤ H'.component p q := by
  rintro y ⟨x, hx, rfl⟩
  exact f.preserves_component p q hx

/-- Proposition 2.4, for the implemented rational fixed-weight presentation. -/
theorem strict_hodge_step (f : PureHodgeMorphism H H') (p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p) (H'.hodge.step p) :=
  CodexAIGC.FilteredLinearMap.strict_of_isCompl (f.linear.baseChange ℂ)
    (H.hodge.step p) (conjSubmodule (H.hodge.step (k - p + 1)))
    (H'.hodge.step p) (conjSubmodule (H'.hodge.step (k - p + 1)))
    (H.opposed p) (H'.opposed p)
    (fun _ hx => f.preserves_step p hx)
    (fun _ hx => f.preserves_conj_step (k - p + 1) hx)

theorem hodge_step_map_eq (f : PureHodgeMorphism H H') (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.hodge.step p :=
  f.strict_hodge_step p

theorem lift_hodge_step (f : PureHodgeMorphism H H') (p : ℤ)
    {y : Carrier V'} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hF : y ∈ H'.hodge.step p) :
    ∃ x, x ∈ H.hodge.step p ∧ f.linear.baseChange ℂ x = y :=
  (f.strict_hodge_step p).lift hy hF

/-- The derived component presentation gives the same preservation condition. -/
theorem preserves_iff_component_map_le (linear : V →ₗ[ℚ] V') :
    H.hodge.Preserves H'.hodge (linear.baseChange ℂ) ↔
      ∀ p q, (H.component p q).map (linear.baseChange ℂ) ≤ H'.component p q := by
  constructor
  · intro hp
    exact (PureHodgeMorphism.mk linear hp).component_map_le
  · intro hc p
    rw [H.step_eq_iSup_components p, Submodule.map_iSup]
    apply iSup_le
    intro r
    exact (hc r (k - r)).trans
      ((H'.component_le_step r (k - r)).trans (H'.hodge.antitone r.property))

/-- Every derived Hodge component also has the correct image inside the range. -/
theorem strict_component (f : PureHodgeMorphism H H') (p q : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.component p q) (H'.component p q) := by
  by_cases hpq : p + q = k
  · have hq : q = k - p := by omega
    subst q
    apply (CodexAIGC.FilteredLinearMap.strict_iff_preserves_and_lift _ _ _).mpr
    refine ⟨fun _ hx => f.preserves_component p (k - p) hx, ?_⟩
    intro y hyr hyc
    obtain ⟨x, hx, hfx⟩ := f.lift_hodge_step p hyr (H'.component_le_step p (k - p) hyc)
    rw [H.step_split p] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    have hsum : f.linear.baseChange ℂ a + f.linear.baseChange ℂ b = y := by
      rw [← map_add, hab, hfx]
    have hac : f.linear.baseChange ℂ a ∈ H'.component p (k - p) := by
      have heq : f.linear.baseChange ℂ a = y - f.linear.baseChange ℂ b := by
        rw [← hsum]; abel
      rw [heq]
      exact (H'.component p (k - p)).sub_mem hyc (f.preserves_component p (k - p) hb)
    have hzero : f.linear.baseChange ℂ a = 0 :=
      Submodule.disjoint_def.mp (H'.step_component_disjoint p) _
        (f.preserves_step (p + 1) ha) hac
    exact ⟨b, hb, by simpa [hzero] using hsum⟩
  · unfold CodexAIGC.FilteredLinearMap.Strict
    rw [H.component_off_weight p q hpq, H'.component_off_weight p q hpq]
    simp

theorem component_map_eq (f : PureHodgeMorphism H H') (p q : ℤ) :
    (H.component p q).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.component p q :=
  f.strict_component p q

end PureHodgeMorphism

end CodexAIGC.MixedHodge
