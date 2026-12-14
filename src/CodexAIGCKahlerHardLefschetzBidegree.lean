import CodexAIGCKahlerHardLefschetzHodgeTypes
import CodexAIGCBasisGroupedSubspaces

/-! Actual componentwise complex Lefschetz equivalences. Surjectivity on each
component follows from the entire genuine equivalence and independence of the
Hodge decomposition, not from an assumed inverse preservation statement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem frameHardLefschetz_component_map_eq (b : PairedFrame n M)
    (k : ℕ) (hk : k ≤ n) (p : ℤ) :
    (((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p)).map
      ((frameHardLefschetzEquiv b k hk).toLinearMap.baseChange ℂ) =
    ((framePureHodgeStructure b).toFieldPure.exteriorPower (2*n-k)).component
      (p+(n-k:ℕ)) (((2*n-k:ℕ):ℤ)-(p+(n-k:ℕ))) := by
  let H := (framePureHodgeStructure b).toFieldPure.exteriorPower k
  let G := (framePureHodgeStructure b).toFieldPure.exteriorPower (2*n-k)
  let e := (frameHardLefschetzEquiv b k hk).baseChange ℝ ℂ _ _
  let A : ℤ → Submodule ℂ (Carrier (⋀[ℝ]^(2*n-k) M)) :=
    fun p => G.component (p+(n-k:ℕ)) (((2*n-k:ℕ):ℤ)-(p+(n-k:ℕ)))
  let B : ℤ → Submodule ℂ (Carrier (⋀[ℝ]^(2*n-k) M)) :=
    fun p => (H.component p ((k:ℤ)-p)).map e.toLinearMap
  have hA : iSupIndep A := by
    simpa only [A,Nat.cast_mul,Nat.cast_one,mul_one,Function.comp_def] using
      G.components_independent.comp (f := fun p : ℤ => p+(n-k:ℕ))
        (by intro a c h; exact add_right_cancel h)
  have hBA : ∀ p,B p ≤ A p := by
    intro p y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact frameHardLefschetz_mem_component b k hk p hx
  have hB : (⨆ p,B p) = ⊤ := by
    change (⨆ p,(H.component p ((k:ℤ)-p)).map e.toLinearMap) = ⊤
    rw [← Submodule.map_iSup]
    have hH : (⨆ p,H.component p ((k:ℤ)-p)) = ⊤ := by
      simpa only [mul_one] using H.iSup_components_eq_top
    rw [hH,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  exact PiTensorFamilies.family_eq_of_le_of_span A B hA hBA hB p

def frameHardLefschetzComponentEquiv (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n) (p : ℤ) :
    ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p) ≃ₗ[ℂ]
    ((framePureHodgeStructure b).toFieldPure.exteriorPower (2*n-k)).component
      (p+(n-k:ℕ)) (((2*n-k:ℕ):ℤ)-(p+(n-k:ℕ))) :=
  (Submodule.equivMapOfInjective ((frameHardLefschetzEquiv b k hk).toLinearMap.baseChange ℂ)
    ((frameHardLefschetzEquiv b k hk).baseChange ℝ ℂ _ _).injective _).trans
    (LinearEquiv.ofEq _ _ (frameHardLefschetz_component_map_eq b k hk p))

/-- The corrected source target is (n-q,n-p), on the actual complexification
of the original real exterior powers. -/
def frameHardLefschetzBidegreeEquiv (b : PairedFrame n M) (k : ℕ) (hk : k ≤ n)
    (p q : ℤ) (hpq : p+q=(k:ℤ)) :
    ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p q ≃ₗ[ℂ]
    ((framePureHodgeStructure b).toFieldPure.exteriorPower (2*n-k)).component
      ((n:ℤ)-q) ((n:ℤ)-p) := by
  have hq : q=(k:ℤ)-p := by omega
  have hn : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
  have ht : ((2*n-k:ℕ):ℤ) = 2*(n:ℤ)-k := by
    rw [Nat.cast_sub (by omega : k ≤ 2*n),Nat.cast_mul]
    norm_num
  have hp' : p+(n-k:ℕ)=(n:ℤ)-q := by omega
  have hq' : (((2*n-k:ℕ):ℤ)-(p+(n-k:ℕ)))=(n:ℤ)-p := by omega
  exact (LinearEquiv.ofEq _ _
    (congrArg (fun q => ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p q) hq)).trans
    ((frameHardLefschetzComponentEquiv b k hk p).trans
      (LinearEquiv.ofEq _ _ (congrArg₂
        (fun p q => ((framePureHodgeStructure b).toFieldPure.exteriorPower (2*n-k)).component p q)
        hp' hq')))


@[simp] theorem frameHardLefschetzComponentEquiv_coe (b : PairedFrame n M)
    (k : ℕ) (hk : k ≤ n) (p : ℤ)
    (x : ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p ((k:ℤ)-p)) :
    (frameHardLefschetzComponentEquiv b k hk p x : Carrier (⋀[ℝ]^(2*n-k) M)) =
      (frameHardLefschetzEquiv b k hk).toLinearMap.baseChange ℂ (x : Carrier (⋀[ℝ]^k M)) := by
  simp only [frameHardLefschetzComponentEquiv,LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply,Submodule.coe_equivMapOfInjective_apply]

@[simp] theorem frameHardLefschetzBidegreeEquiv_coe (b : PairedFrame n M)
    (k : ℕ) (hk : k ≤ n) (p q : ℤ) (hpq : p+q=(k:ℤ))
    (x : ((framePureHodgeStructure b).toFieldPure.exteriorPower k).component p q) :
    (frameHardLefschetzBidegreeEquiv b k hk p q hpq x : Carrier (⋀[ℝ]^(2*n-k) M)) =
      (frameHardLefschetzEquiv b k hk).toLinearMap.baseChange ℂ (x : Carrier (⋀[ℝ]^k M)) := by
  simp only [frameHardLefschetzBidegreeEquiv,LinearEquiv.trans_apply,
    frameHardLefschetzComponentEquiv_coe,LinearEquiv.coe_ofEq_apply]
end CodexAIGC.MixedHodge.KahlerCovectorOperators