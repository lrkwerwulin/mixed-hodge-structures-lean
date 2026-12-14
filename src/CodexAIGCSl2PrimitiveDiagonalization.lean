import CodexAIGCSl2PrimitiveAnnihilator
import CodexAIGCSl2FiniteSpectrum

/-! Diagonalization of the primitive kernel is derived from the sl2 relations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def naturalFactorProduct (H : Module.End ℝ V) (n : ℕ) : Module.End ℝ V :=
  (Finset.range n).noncommProd (fun j => spectralFactor H (j:ℝ))
    (fun i _ j _ _ => spectralFactor_commute H i j)

omit [FiniteDimensional ℝ V] in
theorem naturalFactorProduct_eq_falling (H : Module.End ℝ V) (n : ℕ) :
    naturalFactorProduct H n = fallingCartan H n := by
  induction n with
  | zero => simp [naturalFactorProduct,fallingCartan]
  | succ n ih =>
    unfold naturalFactorProduct
    simp only [Finset.range_add_one]
    rw [Finset.noncommProd_insert_of_notMem]
    · change spectralFactor H (n:ℝ) * naturalFactorProduct H n =
        fallingCartan H n * spectralFactor H (n:ℝ)
      rw [← ih]
      exact ((Finset.range n).noncommProd_commute
        (fun j => spectralFactor H (j:ℝ))
        (fun i _ j _ _ => spectralFactor_commute H i j)
        (spectralFactor H (n:ℝ))
        (fun j _ => spectralFactor_commute H n j)).eq
    · simp

theorem eigenspaces_span_of_falling_zero (H : Module.End ℝ V) (n : ℕ)
    (hz : fallingCartan H n=0) :
    (⨆ j ∈ Finset.range n, H.eigenspace (j:ℝ))=⊤ := by
  have hi : (Finset.range n).SupIndep
      (fun j : ℕ => LinearMap.ker (spectralFactor H (j:ℝ))) := by
    simpa only [spectralFactor,← Module.End.eigenspace_def,Function.comp_def]
      using (H.eigenspaces_iSupIndep.comp (Nat.cast_injective (R := ℝ))).supIndep' (Finset.range n)
  have hk := LinearMap.ker_noncommProd_eq_of_supIndep_ker (Finset.range n)
    (fun i _ j _ _ => spectralFactor_commute H (i:ℝ) (j:ℝ)) hi
  change LinearMap.ker (naturalFactorProduct H n)=_ at hk
  rw [naturalFactorProduct_eq_falling,hz,LinearMap.ker_zero] at hk
  simpa only [spectralFactor,← Module.End.eigenspace_def] using hk.symm

def primitiveCartan (H E : Module.End ℝ V) (he : ⁅H,E⁆=(2:ℝ) • E) :
    Module.End ℝ (LinearMap.ker E) :=
  H.restrict (fun _ hv => primitive_cartan_mem H E he hv)

omit [FiniteDimensional ℝ V] in
theorem fallingCartan_primitiveCartan_apply (H E : Module.End ℝ V)
    (he : ⁅H,E⁆=(2:ℝ) • E) (n : ℕ) (v : LinearMap.ker E) :
    ((fallingCartan (primitiveCartan H E he) n) v : V)=
      (fallingCartan H n) (v:V) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [fallingCartan,Module.End.mul_apply]
    rw [ih]
    rfl

theorem primitiveCartan_integer_decomposition (H E F : Module.End ℝ V)
    (hef : ⁅E,F⁆=H) (he : ⁅H,E⁆=(2:ℝ) • E) (hf : ⁅H,F⁆=(-2:ℝ) • F)
    (hF : IsNilpotent F) :
    ∃ n : ℕ, (⨆ j ∈ Finset.range n,
      (primitiveCartan H E he).eigenspace (j:ℝ))=⊤ := by
  obtain ⟨n,hn⟩ := hF
  refine ⟨n,eigenspaces_span_of_falling_zero _ n ?_⟩
  ext v
  change ((fallingCartan (primitiveCartan H E he) n) v : V)=0
  rw [fallingCartan_primitiveCartan_apply]
  exact fallingCartan_annihilates_primitive H E F hef he hf n hn v.property

end CodexAIGC.MixedHodge.Sl2Lefschetz
