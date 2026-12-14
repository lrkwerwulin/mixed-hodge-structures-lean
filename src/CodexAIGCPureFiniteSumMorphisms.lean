import CodexAIGCPureFiniteSums
noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open Complexification
namespace PureFiniteSums
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, FiniteDimensional ℚ (V i)]

omit [∀ i, FiniteDimensional ℚ (V i)] in
theorem projection_complex (i : ι) (x : Carrier (∀ j, V j)) :
    (LinearMap.proj i : (∀ j, V j) →ₗ[ℚ] V i).baseChange ℂ x = complexEquiv x i := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul z v => simp

def projection {k : ℤ} (H : ∀ i, PureHodgeStructure (V i) k) (i : ι) :
    PureHodgeMorphism (pure H) (H i) where
  linear := LinearMap.proj i
  preserves := by
    intro p
    rintro x ⟨y, hy, rfl⟩
    rw [projection_complex]
    exact (mem_hodge_step _ _ _).mp hy i

omit [∀ i, FiniteDimensional ℚ (V i)] in
theorem inclusion_complex (i : ι) (x : Carrier (V i)) :
    complexEquiv ((LinearMap.single ℚ V i).baseChange ℂ x) = Pi.single i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, Pi.single_add]
  | tmul z v =>
    ext j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]

def inclusion {k : ℤ} (H : ∀ i, PureHodgeStructure (V i) k) (i : ι) :
    PureHodgeMorphism (H i) (pure H) where
  linear := LinearMap.single ℚ V i
  preserves := by
    intro p
    rintro x ⟨y, hy, rfl⟩
    change _ ∈ (hodge (fun j => (H j).hodge)).step p
    rw [mem_hodge_step, inclusion_complex]
    intro j
    by_cases hij : i = j
    · subst j; simpa using hy
    · simp [hij]

omit [∀ i, FiniteDimensional ℚ (V i)] in
theorem directSumComplexEquiv_inclusion (i : ι) (x : Carrier (V i)) :
    directSumComplexEquiv ((DirectSum.lof ℚ ι V i).baseChange ℂ x) =
      DirectSum.lof ℂ ι (fun j => Carrier (V j)) i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul z v =>
    change (DirectSum.linearEquivFunOnFintype ℂ ι (fun j => Carrier (V j))).symm
      (fun j => z ⊗ₜ[ℚ] Pi.single i v j) = _
    apply (DirectSum.linearEquivFunOnFintype ℂ ι (fun j => Carrier (V j))).injective
    rw [LinearEquiv.apply_symm_apply, DirectSum.linearEquivFunOnFintype_lof]
    ext j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
def directSumInclusion {k : ℤ} (H : ∀ i, PureHodgeStructure (V i) k) (i : ι) :
    PureHodgeMorphism (H i) (directSumPure H) where
  linear := DirectSum.lof ℚ ι V i
  preserves := by
    intro p
    rintro x ⟨y, hy, rfl⟩
    rw [directSumPure_hodge_coordinate, directSumComplexEquiv_inclusion]
    intro j
    by_cases hij : i = j
    · subst j; simpa using hy
    · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hij]

theorem directSum_hodge_eq_iSup {k : ℤ} (H : ∀ i, PureHodgeStructure (V i) k) (p : ℤ) :
    (directSumPure H).hodge.step p =
      ⨆ i, ((H i).hodge.step p).map ((DirectSum.lof ℚ ι V i).baseChange ℂ) := by
  apply le_antisymm
  · intro x hx
    let y := directSumComplexEquiv x
    have hy := (directSumPure_hodge_coordinate H p x).mp hx
    have he : x = ∑ i, (DirectSum.lof ℚ ι V i).baseChange ℂ (y i) := by
      apply directSumComplexEquiv.injective
      rw [map_sum]
      simp only [directSumComplexEquiv_inclusion]
      change y = ∑ i, DirectSum.lof ℂ ι (fun j => Carrier (V j)) i (y i)
      ext j
      simp [DirectSum.lof_eq_of, DirectSum.of_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i hi
    exact (le_iSup (fun j => ((H j).hodge.step p).map
      ((DirectSum.lof ℚ ι V j).baseChange ℂ)) i) ⟨y i, hy i, rfl⟩
  · apply iSup_le
    intro i
    exact (directSumInclusion H i).preserves p
end PureFiniteSums
end CodexAIGC.MixedHodge