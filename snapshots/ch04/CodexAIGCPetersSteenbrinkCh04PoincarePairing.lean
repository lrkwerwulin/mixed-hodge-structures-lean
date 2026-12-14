import CodexAIGCPetersSteenbrinkCh04Sec05Hyperplane

/-! Actual rational intersection pairing normalized by de Rham integration
with the positive complex orientation. Orthogonals are actual submodules. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def PoincarePairingLaw (X : ProjectiveVariety) (n : ℕ)
    (hn : X.variety.analytic.dimension=n)
    (B : ordinaryCohomology ℚ X.variety.analytic.space n →ₗ[ℚ]
      ordinaryCohomology ℚ X.variety.analytic.space n →ₗ[ℚ] ℚ) : Prop :=
  ∀ (x y : ordinaryCohomology ℚ X.variety.analytic.space n)
    (a b : SmoothForms X.variety.analytic ⊤ n)
    (ha : smoothD X.variety.analytic ⊤ n a=0)
    (hb : smoothD X.variety.analytic ⊤ n b=0),
    deRhamClass X.variety.analytic n a ha =
      ordinaryRationalInclusion X.variety.analytic.space n x →
    deRhamClass X.variety.analytic n b hb =
      ordinaryRationalInclusion X.variety.analytic.space n y →
    ((B x y : ℚ) : ℂ) = integrateTop X.variety.analytic (by
      have he : n+n=2*X.variety.analytic.dimension := by omega
      simpa only [he] using smoothWedge X.variety.analytic ⊤ a b)

theorem exists_poincarePairing (X : ProjectiveVariety) (n : ℕ)
    (hn : X.variety.analytic.dimension=n) :
    ∃! B : ordinaryCohomology ℚ X.variety.analytic.space n →ₗ[ℚ]
      ordinaryCohomology ℚ X.variety.analytic.space n →ₗ[ℚ] ℚ,
      PoincarePairingLaw X n hn B := by sorry

def poincarePairing (X : ProjectiveVariety) (n : ℕ)
    (hn : X.variety.analytic.dimension=n) :=
  Classical.choose (exists_poincarePairing X n hn)

def poincareOrthogonal (X : ProjectiveVariety) (n : ℕ)
    (hn : X.variety.analytic.dimension=n)
    (S : Submodule ℚ (ordinaryCohomology ℚ X.variety.analytic.space n)) :
    Submodule ℚ (ordinaryCohomology ℚ X.variety.analytic.space n) where
  carrier := {x | ∀ y ∈ S, poincarePairing X n hn x y=0}
  zero_mem' := by
    intro y hy
    simp
  add_mem' := by
    intro x z hx hz y hy
    simp only [map_add, LinearMap.add_apply, hx y hy, hz y hy, add_zero]
  smul_mem' := by
    intro c x hx y hy
    simp only [map_smul, LinearMap.smul_apply, hx y hy, smul_zero]

theorem poincarePairing_nondegenerate (X : ProjectiveVariety) (n : ℕ)
    (hn : X.variety.analytic.dimension=n)
    (x : ordinaryCohomology ℚ X.variety.analytic.space n)
    (h : ∀ y, poincarePairing X n hn x y=0) : x=0 := by sorry

theorem hyperplane_fixed_variable_orthogonal (X : ProjectiveVariety)
    (Y : HyperplaneSection X) (n : ℕ)
    (hn : X.variety.analytic.dimension=n+1) (hY : Y.variety.analytic.dimension=n) :
    poincareOrthogonal (hyperplaneProjective Y) n hY (fixedHyperplaneCohomology Y n) =
      variableHyperplaneCohomology Y n := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
