import CodexAIGCFieldMixedTensor
import CodexAIGCFieldMixedDualHelpers
import CodexAIGCMixedDual
noncomputable section
open scoped TensorProduct DirectSum
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
namespace FieldDual
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem dualAnnihilator_baseChange (P : Submodule K V) :
    P.dualAnnihilator.baseChange ℂ = fieldDualAnnihilator (P.baseChange ℂ) := by
  rw [← P.dualRestrict_ker_eq_dualAnnihilator]
  change LinearMap.range ((LinearMap.ker P.dualRestrict).subtype.baseChange ℂ) = _
  rw [field_kernel_embedding_range]
  ext a
  rw [LinearMap.mem_ker, mem_fieldDualAnnihilator]
  constructor
  · intro ha x hx
    obtain ⟨t, rfl⟩ := hx
    have h := dualComplexificationEquiv_naturality P.subtype a t
    change dualComplexificationEquiv (P.dualRestrict.baseChange ℂ a) t = _ at h
    rw [ha, map_zero, LinearMap.zero_apply] at h
    exact h.symm
  · intro ha
    apply dualComplexificationEquiv.injective
    rw [map_zero]
    apply LinearMap.ext
    intro t
    change dualComplexificationEquiv (P.subtype.dualMap.baseChange ℂ a) t = 0
    rw [dualComplexificationEquiv_naturality]
    exact ha _ ⟨t, rfl⟩

/-- Reverse-index annihilator weight filtration on the actual rational dual. -/
def _root_.CodexAIGC.MixedHodge.IncreasingFiltration.fieldDualWeight (W : IncreasingFiltration K V) :
    IncreasingFiltration K (Module.Dual K V) where
  step n := (W.step (-n-1)).dualAnnihilator
  monotone := by
    intro n m hnm
    exact Submodule.dualAnnihilator_anti (W.monotone (by omega))
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := W.bounded
    refine ⟨-b-1,-a-1,?_,?_⟩
    · simp only [show -(-b-1)-1=b by omega, hb, Submodule.dualAnnihilator_top]
    · simp only [show -(-a-1)-1=a by omega, ha, Submodule.dualAnnihilator_bot]

/-- Hodge annihilator filtration on the actual complexified rational dual. -/
def _root_.CodexAIGC.MixedHodge.DecreasingFiltration.fieldDualHodge (F : DecreasingFiltration ℂ (Carrier (K:=K) V)) :
    DecreasingFiltration ℂ (Carrier (K:=K) (Module.Dual K V)) where
  step p := fieldDualAnnihilator (F.step (1-p))
  antitone := by
    intro p q hpq
    exact Submodule.comap_mono (Submodule.dualAnnihilator_anti (F.antitone (by omega)))
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := F.bounded
    refine ⟨1-b,1-a,?_,?_⟩
    · simp [fieldDualAnnihilator, hb]
    · simp [fieldDualAnnihilator, ha, LinearEquiv.ker]

omit [FiniteDimensional K V] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem _root_.CodexAIGC.MixedHodge.IncreasingFiltration.fieldDualWeight_step (W : IncreasingFiltration K V) (n : ℤ) :
    W.fieldDualWeight.step n = (W.step (-n-1)).dualAnnihilator := rfl

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem _root_.CodexAIGC.MixedHodge.IncreasingFiltration.fieldDualWeight_complex_step (W : IncreasingFiltration K V) (n : ℤ) :
    W.fieldDualWeight.fieldComplexify.step n = fieldDualAnnihilator (W.fieldComplexify.step (-n-1)) :=
  dualAnnihilator_baseChange _

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem _root_.CodexAIGC.MixedHodge.DecreasingFiltration.fieldDualHodge_step (F : DecreasingFiltration ℂ (Carrier (K:=K) V)) (p : ℤ) :
    F.fieldDualHodge.step p = fieldDualAnnihilator (F.step (1-p)) := rfl

def _root_.CodexAIGC.MixedHodge.IncreasingFiltration.fieldDualGradedEquiv (W : IncreasingFiltration K V) (n : ℤ) :
    W.fieldDualWeight.Graded n ≃ₗ[K] Module.Dual K (W.Graded (-n)) := by
  change GradedQuotient (W.step (-n-1)).dualAnnihilator
    (W.step (-(n-1)-1)).dualAnnihilator ≃ₗ[K]
      Module.Dual K (GradedQuotient (W.step (-n)) (W.step (-n-1)))
  rw [show -(n-1)-1 = -n by omega]
  exact annihilatorGradedEquiv _ _ (W.monotone (by omega))

omit [FiniteDimensional K V] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldProjection_surjective (P Q : Submodule K V) :
    Function.Surjective (fieldGradedProjection P Q) := by
  exact LinearMap.baseChange_surjective ℂ (Submodule.mkQ_surjective (relativeSubspace P Q))
def complexDualGradedComparison (P Q : Submodule K V) (hQP : Q ≤ P) :=
  ((annihilatorGradedEquiv P Q hQP).baseChange K ℂ _ _).trans dualComplexificationEquiv

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexDualGradedComparison_pairing (P Q : Submodule K V) (hQP : Q ≤ P)
    (a : Carrier (K:=K) Q.dualAnnihilator) (y : Carrier (K:=K) P) :
    complexDualGradedComparison P Q hQP
      (fieldGradedProjection Q.dualAnnihilator P.dualAnnihilator a)
      (fieldGradedProjection P Q y) =
      dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a)
        (P.subtype.baseChange ℂ y) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul z a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w y =>
      simp [complexDualGradedComparison, fieldGradedProjection, LinearMap.baseChange_tmul,
        LinearEquiv.baseChange_tmul, dualComplexificationEquiv_tmul_apply]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexDualGradedComparison_filtration (P Q : Submodule K V) (hQP : Q ≤ P)
    (F : Submodule ℂ (Carrier (K:=K) V)) :
    (((fieldDualAnnihilator F).comap (Q.dualAnnihilator.subtype.baseChange ℂ)).map
      (fieldGradedProjection Q.dualAnnihilator P.dualAnnihilator)).map
        (complexDualGradedComparison P Q hQP).toLinearMap =
      ((F.comap (P.subtype.baseChange ℂ)).map (fieldGradedProjection P Q)).dualAnnihilator := by
  ext b
  constructor
  · intro hb
    rcases Submodule.mem_map.mp hb with ⟨z, hz, rfl⟩
    rcases Submodule.mem_map.mp hz with ⟨a, ha, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
    change complexDualGradedComparison P Q hQP
      (fieldGradedProjection Q.dualAnnihilator P.dualAnnihilator a)
      (fieldGradedProjection P Q y) = 0
    rw [complexDualGradedComparison_pairing]
    exact (mem_fieldDualAnnihilator _ _).mp ha _ hy
  · intro hb
    obtain ⟨z, rfl⟩ := (complexDualGradedComparison P Q hQP).surjective b
    obtain ⟨a, rfl⟩ := fieldProjection_surjective Q.dualAnnihilator P.dualAnnihilator z
    let v := dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a)
    have hvQ : v ∈ (Q.baseChange ℂ).dualAnnihilator := by
      have ha : Q.dualAnnihilator.subtype.baseChange ℂ a ∈ Q.dualAnnihilator.baseChange ℂ := ⟨a, rfl⟩
      rw [dualAnnihilator_baseChange] at ha
      exact ha
    have hv : v ∈ (F ⊓ P.baseChange ℂ).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      obtain ⟨y, rfl⟩ := hx.2
      have h := (Submodule.mem_dualAnnihilator _).mp hb (fieldGradedProjection P Q y)
        (Submodule.mem_map.mpr ⟨y, hx.1, rfl⟩)
      simpa only [complexDualGradedComparison_pairing] using h
    rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at hv
    rcases hv with ⟨c, hc, d, hd, hcd⟩
    have hcQ : c ∈ (Q.baseChange ℂ).dualAnnihilator := by
      have hdQ := Submodule.dualAnnihilator_anti (Submodule.baseChange_mono ℂ hQP) hd
      have h : c = v - d := by rw [← hcd]; abel
      rw [h]
      exact (Q.baseChange ℂ).dualAnnihilator.sub_mem hvQ hdQ
    have hcR : dualComplexificationEquiv.symm c ∈ Q.dualAnnihilator.baseChange ℂ := by
      rw [dualAnnihilator_baseChange]
      change dualComplexificationEquiv (dualComplexificationEquiv.symm c) ∈ (Q.baseChange ℂ).dualAnnihilator
      simpa only [LinearEquiv.apply_symm_apply] using hcQ
    obtain ⟨a', ha'⟩ := hcR
    have he : dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a') = c := by
      rw [ha', LinearEquiv.apply_symm_apply]
    refine Submodule.mem_map.mpr ⟨fieldGradedProjection Q.dualAnnihilator P.dualAnnihilator a',
      Submodule.mem_map.mpr ⟨a', ?_, rfl⟩, ?_⟩
    · change dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a') ∈ F.dualAnnihilator
      rw [he]
      exact hc
    · apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := fieldProjection_surjective P Q x
      change complexDualGradedComparison P Q hQP
        (fieldGradedProjection Q.dualAnnihilator P.dualAnnihilator a')
        (fieldGradedProjection P Q y) =
          complexDualGradedComparison P Q hQP
        (fieldGradedProjection Q.dualAnnihilator P.dualAnnihilator a)
        (fieldGradedProjection P Q y)
      rw [complexDualGradedComparison_pairing, complexDualGradedComparison_pairing, he]
      change c (P.subtype.baseChange ℂ y) = v (P.subtype.baseChange ℂ y)
      rw [← hcd, LinearMap.add_apply]
      have hz := (Submodule.mem_dualAnnihilator d).mp hd (P.subtype.baseChange ℂ y) ⟨y, rfl⟩
      rw [hz, add_zero]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem complexDualGradedComparison_filtration_comap (P Q : Submodule K V) (hQP : Q ≤ P)
    (F : Submodule ℂ (Carrier (K:=K) V)) :
    ((fieldDualAnnihilator F).comap (Q.dualAnnihilator.subtype.baseChange ℂ)).map
      (fieldGradedProjection Q.dualAnnihilator P.dualAnnihilator) =
    (fieldDualAnnihilator ((F.comap (P.subtype.baseChange ℂ)).map
      (fieldGradedProjection P Q))).comap
        ((annihilatorGradedEquiv P Q hQP).baseChange K ℂ _ _).toLinearMap := by
  apply Submodule.map_injective_of_injective (complexDualGradedComparison P Q hQP).injective
  rw [complexDualGradedComparison_filtration]
  change _ = (((((F.comap (P.subtype.baseChange ℂ)).map
    (fieldGradedProjection P Q)).dualAnnihilator).comap
      (complexDualGradedComparison P Q hQP).toLinearMap).map
        (complexDualGradedComparison P Q hQP).toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective (complexDualGradedComparison P Q hQP).surjective]

theorem mixedDual_graded_pure (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    IsFieldPure n (inducedFieldGradedHodge H.weight.fieldDualWeight H.hodge.fieldDualHodge n) := by
  let P := H.weight.step (-n)
  let Q := H.weight.step (-n-1)
  have hQP : Q ≤ P := H.weight.monotone (by omega)
  let G := ((H.gradedPure (-n)).dual.transport (annihilatorGradedEquiv P Q hQP)).reweight (show -(-n)=n by omega)
  have hpred : -(n-1)-1 = -n := by omega
  intro p
  have hg := G.opposed p
  change IsCompl
    (((fieldDualAnnihilator (H.hodge.step (1-p))).comap
      ((H.weight.step (-n-1)).dualAnnihilator.subtype.baseChange ℂ)).map
        (fieldGradedProjection (H.weight.step (-n-1)).dualAnnihilator
          (H.weight.step (-(n-1)-1)).dualAnnihilator))
    (conjSubmodule (((fieldDualAnnihilator (H.hodge.step (1-(n-p+1)))).comap
      ((H.weight.step (-n-1)).dualAnnihilator.subtype.baseChange ℂ)).map
        (fieldGradedProjection (H.weight.step (-n-1)).dualAnnihilator
          (H.weight.step (-(n-1)-1)).dualAnnihilator)))
  rw [hpred]
  rw [complexDualGradedComparison_filtration_comap _ _ hQP,
    complexDualGradedComparison_filtration_comap _ _ hQP]
  dsimp [P, Q] at *
  simpa only [G, P, Q, IncreasingFiltration.Graded, IncreasingFiltration.gradedDenominator,
    Carrier, LinearEquiv.coe_baseChange, FieldPureHodgeStructure.reweight_hodge_step,
    FieldPureHodgeStructure.transport_hodge_step, FieldPureHodgeStructure.dual_hodge_step,
    FieldMixedHodgeStructure.gradedPure, inducedFieldGradedHodge_step, fieldGradedProjection, gradedClass] using hg

def _root_.CodexAIGC.MixedHodge.FieldMixedHodgeStructure.dual (H : FieldMixedHodgeStructure K V) :
    FieldMixedHodgeStructure K (Module.Dual K V) where
  weight := H.weight.fieldDualWeight
  hodge := H.hodge.fieldDualHodge
  graded_pure := by
    intro n
    exact FieldPureHodgeStructure.isRealPure_of_isFieldPure _ (mixedDual_graded_pure H n)

end FieldDual
open FieldDual
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}

/-- The actual rational transpose, preserving the annihilator filtrations. -/
def dual (f : FieldMixedHodgeMorphism H G) : FieldMixedHodgeMorphism G.dual H.dual where
  linear := f.linear.dualMap
  weight_preserves := by
    intro n
    rintro x ⟨a, ha, rfl⟩
    change a ∈ (G.weight.step (-n-1)).dualAnnihilator at ha
    change f.linear.dualMap a ∈ (H.weight.step (-n-1)).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator] at ha ⊢
    intro y hy
    exact ha (f.linear y) (f.weight_preserves (-n-1) ⟨y, hy, rfl⟩)
  hodge_preserves := by
    intro p
    rintro a ⟨b, hb, rfl⟩
    change f.linear.dualMap.baseChange ℂ b ∈ fieldDualAnnihilator (H.hodge.step (1-p))
    rw [mem_fieldDualAnnihilator]
    intro x hx
    rw [FieldDual.dualComplexificationEquiv_naturality]
    exact (mem_fieldDualAnnihilator _ _).mp hb (f.linear.baseChange ℂ x)
      (f.hodge_preserves (1-p) ⟨x, hx, rfl⟩)

@[simp] theorem dual_linear (f : FieldMixedHodgeMorphism H G) : f.dual.linear = f.linear.dualMap := rfl

@[simp] theorem dual_id (H : FieldMixedHodgeStructure K V) : (id H).dual = id H.dual := by
  apply linear_ext
  rfl

variable {T : Type*} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  {J : FieldMixedHodgeStructure K T}
@[simp] theorem dual_comp (g : FieldMixedHodgeMorphism G J) (f : FieldMixedHodgeMorphism H G) :
    (g.comp f).dual = f.dual.comp g.dual := by
  apply linear_ext
  rfl

end FieldMixedHodgeMorphism


end CodexAIGC.MixedHodge