import CodexAIGCFieldPureDecomposition
import CodexAIGCPureMorphisms
import CodexAIGCFieldMixedGradedMorphisms
noncomputable section
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K V V' V'' : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup V''] [Module K V''] [FiniteDimensional K V'']/-- A rational linear map whose actual complexification preserves the filtration. -/
structure FieldPureHodgeMorphism {k : ℤ} (H : FieldPureHodgeStructure K V k)
    (H' : FieldPureHodgeStructure K V' k) where
  linear : V →ₗ[K] V'
  preserves : H.hodge.Preserves H'.hodge (linear.baseChange ℂ)

namespace FieldPureHodgeMorphism

variable {k : ℤ} {H : FieldPureHodgeStructure K V k}
  {H' : FieldPureHodgeStructure K V' k} {H'' : FieldPureHodgeStructure K V'' k}

def id (H : FieldPureHodgeStructure K V k) : FieldPureHodgeMorphism H H where
  linear := LinearMap.id
  preserves := by
    rw [LinearMap.baseChange_id]
    exact H.hodge.preserves_id

def comp (g : FieldPureHodgeMorphism H' H'') (f : FieldPureHodgeMorphism H H') :
    FieldPureHodgeMorphism H H'' where
  linear := g.linear.comp f.linear
  preserves := by
    rw [LinearMap.baseChange_comp]
    exact H.hodge.preserves_comp H'.hodge H''.hodge _ _ f.preserves g.preserves

end FieldPureHodgeMorphism

end CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge

open FieldComplexification

variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {k : ℤ} {H : FieldPureHodgeStructure K V k} {H' : FieldPureHodgeStructure K V' k}

namespace FieldPureHodgeMorphism

theorem preserves_step (f : FieldPureHodgeMorphism H H') (p : ℤ)
    {x : FieldComplexification.Carrier (K:=K) V} (hx : x ∈ H.hodge.step p) :
    f.linear.baseChange ℂ x ∈ H'.hodge.step p :=
  f.preserves p (Submodule.mem_map_of_mem hx)

/-- Actual scalar extension of a rational map preserves conjugate filtration steps. -/
theorem preserves_conj_step (f : FieldPureHodgeMorphism H H') (p : ℤ)
    {x : FieldComplexification.Carrier (K:=K) V} (hx : x ∈ conjSubmodule (H.hodge.step p)) :
    f.linear.baseChange ℂ x ∈ conjSubmodule (H'.hodge.step p) := by
  rw [mem_conjSubmodule] at hx ⊢
  rw [← baseChange_conj]
  exact f.preserves_step p hx

theorem preserves_component (f : FieldPureHodgeMorphism H H') (p q : ℤ)
    {x : FieldComplexification.Carrier (K:=K) V} (hx : x ∈ H.component p q) :
    f.linear.baseChange ℂ x ∈ H'.component p q := by
  by_cases hpq : p + q = k
  · rw [FieldPureHodgeStructure.component_on_weight H p q hpq] at hx
    rw [FieldPureHodgeStructure.component_on_weight H' p q hpq]
    exact ⟨f.preserves_step p hx.1, f.preserves_conj_step q hx.2⟩
  · rw [FieldPureHodgeStructure.component_off_weight H p q hpq] at hx
    have hxzero : x = 0 := hx
    simp [hxzero]

theorem component_map_le (f : FieldPureHodgeMorphism H H') (p q : ℤ) :
    (H.component p q).map (f.linear.baseChange ℂ) ≤ H'.component p q := by
  rintro y ⟨x, hx, rfl⟩
  exact f.preserves_component p q hx

/-- Proposition 2.4, for the implemented rational fixed-weight presentation. -/
theorem strict_hodge_step (f : FieldPureHodgeMorphism H H') (p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p) (H'.hodge.step p) :=
  CodexAIGC.FilteredLinearMap.strict_of_isCompl (f.linear.baseChange ℂ)
    (H.hodge.step p) (conjSubmodule (H.hodge.step (k - p + 1)))
    (H'.hodge.step p) (conjSubmodule (H'.hodge.step (k - p + 1)))
    (H.opposed p) (H'.opposed p)
    (fun _ hx => f.preserves_step p hx)
    (fun _ hx => f.preserves_conj_step (k - p + 1) hx)

theorem hodge_step_map_eq (f : FieldPureHodgeMorphism H H') (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.hodge.step p :=
  f.strict_hodge_step p

theorem lift_hodge_step (f : FieldPureHodgeMorphism H H') (p : ℤ)
    {y : FieldComplexification.Carrier (K:=K) V'} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hF : y ∈ H'.hodge.step p) :
    ∃ x, x ∈ H.hodge.step p ∧ f.linear.baseChange ℂ x = y :=
  (f.strict_hodge_step p).lift hy hF

/-- The derived component presentation gives the same preservation condition. -/
theorem preserves_iff_component_map_le (linear : V →ₗ[K] V') :
    H.hodge.Preserves H'.hodge (linear.baseChange ℂ) ↔
      ∀ p q, (H.component p q).map (linear.baseChange ℂ) ≤ H'.component p q := by
  constructor
  · intro hp
    exact (FieldPureHodgeMorphism.mk linear hp).component_map_le
  · intro hc p
    rw [H.step_eq_iSup_components p, Submodule.map_iSup]
    apply iSup_le
    intro r
    exact (hc r (k - r)).trans
      ((H'.component_le_step r (k - r)).trans (H'.hodge.antitone r.property))

/-- Every derived Hodge component also has the correct image inside the range. -/
theorem strict_component (f : FieldPureHodgeMorphism H H') (p q : ℤ) :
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

theorem component_map_eq (f : FieldPureHodgeMorphism H H') (p q : ℤ) :
    (H.component p q).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.component p q :=
  f.strict_component p q

end FieldPureHodgeMorphism

end CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
namespace FieldPureHodgeStructure

def realify {k : ℤ} (H : FieldPureHodgeStructure K V k) :
    RealPureHodgeStructure (CoefficientRealification.Carrier K V) k where
  hodge := H.hodge.comap CoefficientRealification.complexEquiv.toLinearMap
    CoefficientRealification.complexEquiv.injective
  opposed := by
    intro p
    change IsCompl ((H.hodge.step p).comap CoefficientRealification.complexEquiv.toLinearMap)
      (RealComplexification.conjSubmodule ((H.hodge.step (k-p+1)).comap CoefficientRealification.complexEquiv.toLinearMap))
    rw [FieldComplexification.realConjSubmodule_comap_complexEquiv]
    exact (Submodule.orderIsoMapComap CoefficientRealification.complexEquiv).symm.isCompl_iff.mp (H.opposed p)

theorem isRealPure_of_isFieldPure {k : ℤ} (F : DecreasingFiltration ℂ (Carrier (K:=K) V))
    (h : IsFieldPure k F) :
    IsRealPure k (F.comap CoefficientRealification.complexEquiv.toLinearMap
      CoefficientRealification.complexEquiv.injective) :=
  (realify (⟨F,h⟩ : FieldPureHodgeStructure K V k)).opposed
end FieldPureHodgeStructure
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}
def gradedPureMorphism (f : FieldMixedHodgeMorphism H G) (n : ℤ) :
    FieldPureHodgeMorphism (H.gradedPure n) (G.gradedPure n) where
  linear := f.gradedLinear n
  preserves := by
    intro p
    have h := f.gradedLinear_hodge_preserves n p
    rw [H.graded_hodge_step,G.graded_hodge_step] at h
    exact h
end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge