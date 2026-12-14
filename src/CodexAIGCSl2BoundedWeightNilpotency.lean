import CodexAIGCSl2FiniteWeightSupport
import CodexAIGCSl2RootWeightEndpoint
import CodexAIGCSl2Diagonalization

/-! Weight bounds imply the sharp root nilpotency exponent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem lowering_pow_zero_of_weight_bounds (B E : Module.End ℝ V)
    (he : ⁅B,E⁆=(-2:ℝ) • E) (m N : ℕ)
    (hN : (⨆ j ∈ Finset.range N,B.eigenspace (-(m:ℝ)+2*(j:ℝ)))=⊤)
    (hup : ∀ {v : V} {μ : ℝ},v≠0 → B v=μ • v → μ≤(m:ℝ)) : E^(m+1)=0 := by
  have hs : (⊤:Submodule ℝ V) ≤ LinearMap.ker (E^(m+1)) := by
    rw [← hN]
    apply iSup_le
    intro j
    apply iSup_le
    intro _ v hv
    by_cases hz : v=0
    · simp only [hz,Submodule.zero_mem]
    have hh := Module.End.mem_eigenspace_iff.mp hv
    have hupper := hup hz hh
    by_contra hpow
    have hweight := rootPower_weight B E (-2) he hh (m+1)
    have hval : B.HasEigenvalue ((-(m:ℝ)+2*(j:ℝ))+((m+1:ℕ):ℝ)*(-2)) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hweight,hpow⟩
    obtain ⟨k,_,hk⟩ := eigenvalue_mem_of_finite_eigenspaces_span B (Finset.range N)
      (fun j : ℕ => -(m:ℝ)+2*(j:ℝ)) hN hval
    have hkp : (0:ℝ)≤(k:ℝ) := Nat.cast_nonneg k
    push_cast at hk
    nlinarith
  ext v
  exact hs (show v∈⊤ from trivial)

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_casimir_block_lowering_pow_zero (m : ℕ) (n : ℕ∞) :
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue m) n) lambda)^(m+1)=0 := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue m) n
  let ρ := LieModule.toEnd ℝ RealSl2 A
  have he : ⁅ρ b,ρ lambda⁆=(-2:ℝ) • ρ lambda := by
    have hh := congrArg ρ (bookBasis_triple.lie_h_e_smul (R := ℝ))
    simp only [LieHom.map_lie,map_neg,neg_lie,map_smul] at hh
    calc
      ⁅ρ b,ρ lambda⁆ = -((2:ℝ) • ρ lambda) := by
        simpa only [neg_neg] using congrArg Neg.neg hh
      _ = (-2:ℝ) • ρ lambda := by module
  obtain ⟨N,hN⟩ := book_casimir_block_cartan_diagonalizable (V := V) m n
  exact lowering_pow_zero_of_weight_bounds (ρ b) (ρ lambda) he m N hN
    (fun {_ _} hv hμ => book_casimir_block_weight_upper_bound m n hv hμ)

end CodexAIGC.MixedHodge.Sl2Lefschetz
