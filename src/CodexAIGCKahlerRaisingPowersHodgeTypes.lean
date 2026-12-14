import CodexAIGCKahlerRaisingComplexification

/-! Actual iterated Lefschetz maps and their genuine Hodge type shift.
The recursive degree convention avoids unproved negative-degree identifications. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def raisingDegree (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r+1 => 2+raisingDegree k r

theorem raisingDegree_eq (k r : ℕ) : raisingDegree k r = k+2*r := by
  induction r with
  | zero => simp [raisingDegree]
  | succ r hr => simp only [raisingDegree,hr]; omega

def degreeLefschetzRaisingPower (b : PairedFrame n M) (k : ℕ) :
    (r : ℕ) → (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℝ]^(raisingDegree k r) M)
  | 0 => LinearMap.id
  | r+1 => (degreeLefschetzRaisingReindexed b (raisingDegree k r)).comp
      (degreeLefschetzRaisingPower b k r)

theorem degreeLefschetzRaisingPower_coe (b : PairedFrame n M) (k r : ℕ)
    (x : ⋀[ℝ]^k M) :
    (degreeLefschetzRaisingPower b k r x : ExteriorAlgebra ℝ M) =
      ((frameLefschetzRaising b)^r) (x : ExteriorAlgebra ℝ M) := by
  induction r with
  | zero => rfl
  | succ r hr =>
    change (degreeLefschetzRaising b (raisingDegree k r)
      (degreeLefschetzRaisingPower b k r x) : ExteriorAlgebra ℝ M) = _
    rw [degreeLefschetzRaising_coe,hr,pow_succ',Module.End.mul_apply]

variable [FiniteDimensional ℝ M]

theorem real_degreeLefschetzRaisingReindexed_mem_component (b : PairedFrame n M)
    (k : ℕ) (p : ℤ) {x : Carrier (⋀[ℝ]^k M)}
    (hx : x ∈ ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p
      ((k:ℤ)-p)) :
    (degreeLefschetzRaisingReindexed b k).baseChange ℂ x ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower (2+k)).component (p+1)
        (((2+k:ℕ):ℤ)-(p+1)) := by
  have h := complexKahlerRaising_mem_component b k p (Submodule.mem_map_of_mem hx)
  obtain ⟨z,hz,he⟩ := h
  have hs := LinearMap.congr_fun (degreeLefschetzRaising_complexification b k) x
  have he' : z = (degreeLefschetzRaisingReindexed b k).baseChange ℂ x :=
    (exteriorComplexificationBasisEquiv b (2+k)).injective (he.trans hs.symm)
  rw [← he']
  have hp : p+1 = 1+p := by omega
  have hq : (((2+k:ℕ):ℤ)-(p+1)) = 1+(k:ℤ)-p := by push_cast; ring
  rw [hq,hp]
  exact hz

theorem degreeLefschetzRaisingPower_mem_component (b : PairedFrame n M)
    (k r : ℕ) (p : ℤ) {x : Carrier (⋀[ℝ]^k M)}
    (hx : x ∈ ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p
      ((k:ℤ)-p)) :
    (degreeLefschetzRaisingPower b k r).baseChange ℂ x ∈
      ((framePureHodgeStructure b).toFieldPure.exteriorPower (raisingDegree k r)).component
        (p+r) ((raisingDegree k r:ℤ)-(p+r)) := by
  induction r with
  | zero =>
    rw [degreeLefschetzRaisingPower,LinearMap.baseChange_id]
    simpa only [raisingDegree,Nat.cast_zero,add_zero,LinearMap.id_apply] using hx
  | succ r hr =>
    have h := real_degreeLefschetzRaisingReindexed_mem_component b (raisingDegree k r)
      (p+r) hr
    rw [degreeLefschetzRaisingPower,LinearMap.baseChange_comp]
    simpa only [LinearMap.comp_apply,raisingDegree,Nat.cast_add,Nat.cast_one,add_assoc] using h

end CodexAIGC.MixedHodge.KahlerCovectorOperators