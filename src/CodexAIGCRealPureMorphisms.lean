import CodexAIGCRealPureDecomposition
import CodexAIGCPureMorphisms

/-! Actual real pure morphisms, with strictness derived from opposedness. -/
noncomputable section
namespace CodexAIGC.MixedHodge
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {k : ℤ}
structure RealPureHodgeMorphism (H : RealPureHodgeStructure V k)
    (G : RealPureHodgeStructure U k) where
  linear : V →ₗ[ℝ] U
  preserves : H.hodge.Preserves G.hodge (linear.baseChange ℂ)
namespace RealPureHodgeMorphism
variable {H : RealPureHodgeStructure V k} {G : RealPureHodgeStructure U k}
@[ext] theorem linear_ext {f g : RealPureHodgeMorphism H G} (h : f.linear=g.linear) : f=g := by
  cases f
  cases g
  cases h
  rfl

def id (H : RealPureHodgeStructure V k) : RealPureHodgeMorphism H H where
  linear := LinearMap.id
  preserves := by intro p; simp

def comp {T : Type*} [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    {J : RealPureHodgeStructure T k} (g : RealPureHodgeMorphism G J)
    (f : RealPureHodgeMorphism H G) : RealPureHodgeMorphism H J where
  linear := g.linear.comp f.linear
  preserves := by
    intro p
    rw [LinearMap.baseChange_comp,Submodule.map_comp]
    exact (Submodule.map_mono (f.preserves p)).trans (g.preserves p)
end RealPureHodgeMorphism
end CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge

open RealComplexification

variable {V V' : Type*}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
  {k : ℤ} {H : RealPureHodgeStructure V k} {H' : RealPureHodgeStructure V' k}

namespace RealPureHodgeMorphism

theorem preserves_step (f : RealPureHodgeMorphism H H') (p : ℤ)
    {x : Carrier V} (hx : x ∈ H.hodge.step p) :
    f.linear.baseChange ℂ x ∈ H'.hodge.step p :=
  f.preserves p (Submodule.mem_map_of_mem hx)

/-- Actual scalar extension of a rational map preserves conjugate filtration steps. -/
theorem preserves_conj_step (f : RealPureHodgeMorphism H H') (p : ℤ)
    {x : Carrier V} (hx : x ∈ conjSubmodule (H.hodge.step p)) :
    f.linear.baseChange ℂ x ∈ conjSubmodule (H'.hodge.step p) := by
  rw [mem_conjSubmodule] at hx ⊢
  rw [← baseChange_conj]
  exact f.preserves_step p hx

theorem preserves_component (f : RealPureHodgeMorphism H H') (p q : ℤ)
    {x : Carrier V} (hx : x ∈ H.component p q) :
    f.linear.baseChange ℂ x ∈ H'.component p q := by
  by_cases hpq : p + q = k
  · rw [RealPureHodgeStructure.component_on_weight H p q hpq] at hx
    rw [RealPureHodgeStructure.component_on_weight H' p q hpq]
    exact ⟨f.preserves_step p hx.1, f.preserves_conj_step q hx.2⟩
  · rw [RealPureHodgeStructure.component_off_weight H p q hpq] at hx
    have hxzero : x = 0 := hx
    simp [hxzero]

theorem component_map_le (f : RealPureHodgeMorphism H H') (p q : ℤ) :
    (H.component p q).map (f.linear.baseChange ℂ) ≤ H'.component p q := by
  rintro y ⟨x, hx, rfl⟩
  exact f.preserves_component p q hx

/-- Proposition 2.4, for the implemented rational fixed-weight presentation. -/
theorem strict_hodge_step (f : RealPureHodgeMorphism H H') (p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p) (H'.hodge.step p) :=
  CodexAIGC.FilteredLinearMap.strict_of_isCompl (f.linear.baseChange ℂ)
    (H.hodge.step p) (conjSubmodule (H.hodge.step (k - p + 1)))
    (H'.hodge.step p) (conjSubmodule (H'.hodge.step (k - p + 1)))
    (H.opposed p) (H'.opposed p)
    (fun _ hx => f.preserves_step p hx)
    (fun _ hx => f.preserves_conj_step (k - p + 1) hx)

theorem hodge_step_map_eq (f : RealPureHodgeMorphism H H') (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.hodge.step p :=
  f.strict_hodge_step p

theorem lift_hodge_step (f : RealPureHodgeMorphism H H') (p : ℤ)
    {y : Carrier V'} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hF : y ∈ H'.hodge.step p) :
    ∃ x, x ∈ H.hodge.step p ∧ f.linear.baseChange ℂ x = y :=
  (f.strict_hodge_step p).lift hy hF

/-- The derived component presentation gives the same preservation condition. -/
theorem preserves_iff_component_map_le (linear : V →ₗ[ℝ] V') :
    H.hodge.Preserves H'.hodge (linear.baseChange ℂ) ↔
      ∀ p q, (H.component p q).map (linear.baseChange ℂ) ≤ H'.component p q := by
  constructor
  · intro hp
    exact (RealPureHodgeMorphism.mk linear hp).component_map_le
  · intro hc p
    rw [H.step_eq_iSup_components p, Submodule.map_iSup]
    apply iSup_le
    intro r
    exact (hc r (k - r)).trans
      ((H'.component_le_step r (k - r)).trans (H'.hodge.antitone r.property))

/-- Every derived Hodge component also has the correct image inside the range. -/
theorem strict_component (f : RealPureHodgeMorphism H H') (p q : ℤ) :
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

theorem component_map_eq (f : RealPureHodgeMorphism H H') (p q : ℤ) :
    (H.component p q).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.component p q :=
  f.strict_component p q

end RealPureHodgeMorphism

end CodexAIGC.MixedHodge
