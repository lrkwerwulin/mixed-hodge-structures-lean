import CodexAIGCSl2ScalarPrimitiveDiagonalization

/-! Explicit eigenspace decomposition of a scalar-primitive block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem ladderCartan_succ_right (H : Module.End ℝ V) (m : ℝ) (n : ℕ) :
    ladderCartan H m (n+1)=ladderCartan H m n * spectralFactor H (m-2*(n:ℝ)) := by
  induction n generalizing m with
  | zero => simp [ladderCartan]
  | succ n ih =>
    change spectralFactor H m * ladderCartan H (m-2) (n+1)=
      (spectralFactor H m * ladderCartan H (m-2) n) *
        spectralFactor H (m-2*((n+1:ℕ):ℝ))
    rw [ih,mul_assoc]
    have hr : m-2-2*(n:ℝ)=m-2*((n+1:ℕ):ℝ) := by push_cast; ring
    rw [hr]

def ladderFactorProduct (H : Module.End ℝ V) (m : ℝ) (n : ℕ) : Module.End ℝ V :=
  (Finset.range n).noncommProd (fun j => spectralFactor H (m-2*(j:ℝ)))
    (fun _ _ _ _ _ => spectralFactor_commute H _ _)

theorem ladderFactorProduct_eq_ladder (H : Module.End ℝ V) (m : ℝ) (n : ℕ) :
    ladderFactorProduct H m n=ladderCartan H m n := by
  induction n with
  | zero => simp [ladderFactorProduct,ladderCartan]
  | succ n ih =>
    unfold ladderFactorProduct
    simp only [Finset.range_add_one]
    rw [Finset.noncommProd_insert_of_notMem]
    · change spectralFactor H (m-2*(n:ℝ))*ladderFactorProduct H m n=
        ladderCartan H m (n+1)
      rw [ladderCartan_succ_right,← ih]
      exact ((Finset.range n).noncommProd_commute
        (fun j => spectralFactor H (m-2*(j:ℝ)))
        (fun _ _ _ _ _ => spectralFactor_commute H _ _)
        (spectralFactor H (m-2*(n:ℝ)))
        (fun _ _ => spectralFactor_commute H _ _)).eq
    · simp

theorem scalar_primitive_eigenspace_decomposition [FiniteDimensional ℝ V]
    (H E : Module.End ℝ V) (he : ⁅H,E⁆=(2:ℝ) • E) (m : ℝ)
    (hp : ∀ v : V, E v=0 → H v=m • v) (n : ℕ) (hn : E^n=0) :
    (⨆ j ∈ Finset.range n,H.eigenspace (m-2*(j:ℝ)))=⊤ := by
  have hinj : Function.Injective (fun j : ℕ => m-2*(j:ℝ)) := by
    intro i j hij
    have hh : (i:ℝ)=(j:ℝ) := by linarith
    exact_mod_cast hh
  have hi : (Finset.range n).SupIndep
      (fun j : ℕ => LinearMap.ker (spectralFactor H (m-2*(j:ℝ)))) := by
    simpa only [spectralFactor,← Module.End.eigenspace_def,Function.comp_def]
      using (H.eigenspaces_iSupIndep.comp hinj).supIndep' (Finset.range n)
  have hk := LinearMap.ker_noncommProd_eq_of_supIndep_ker (Finset.range n)
    (fun i _ j _ _ => spectralFactor_commute H (m-2*(i:ℝ)) (m-2*(j:ℝ))) hi
  change LinearMap.ker (ladderFactorProduct H m n)=_ at hk
  rw [ladderFactorProduct_eq_ladder,ladderCartan_eq_zero H E he m hp n hn,
    LinearMap.ker_zero] at hk
  simpa only [spectralFactor,← Module.End.eigenspace_def] using hk.symm

end CodexAIGC.MixedHodge.Sl2Lefschetz
