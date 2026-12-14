import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Complex.Basic

/-! Continuous exterior products with the full permutation formula. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.ContinuousAlternatingWedge

theorem exists_wedge {R E : Type} [CommRing R] [Algebra R ℂ]
    [AddCommGroup E] [Module R E] [TopologicalSpace E]
    (p q : ℕ) (a : E [⋀^Fin p]→L[R] ℂ) (b : E [⋀^Fin q]→L[R] ℂ) :
    ∃ c : E [⋀^Fin (p+q)]→L[R] ℂ, ∀ v,
      c v = ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
        ∑ s : Equiv.Perm (Fin (p+q)), (Equiv.Perm.sign s : ℤ) *
          a (fun i => v (s (Fin.castAdd q i))) *
          b (fun j => v (s (Fin.natAdd p j))) := by
  classical
  let m : MultilinearMap R (fun _ : Fin (p+q) => E) ℂ :=
    (LinearMap.mul' R ℂ).compMultilinearMap
      ((a.toMultilinearMap.domCoprod b.toMultilinearMap).domDomCongr finSumFinEquiv)
  have hm (v : Fin (p+q) → E) :
      m v = a (fun i => v (Fin.castAdd q i)) * b (fun j => v (Fin.natAdd p j)) := by
    rfl
  let A : E [⋀^Fin (p+q)]→ₗ[R] ℂ :=
    ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ • MultilinearMap.alternatization m
  have hA (v : Fin (p+q) → E) :
      A v = ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
        ∑ s : Equiv.Perm (Fin (p+q)), (Equiv.Perm.sign s : ℤ) *
          a (fun i => v (s (Fin.castAdd q i))) *
          b (fun j => v (s (Fin.natAdd p j))) := by
    simp only [A, AlternatingMap.smul_apply, smul_eq_mul,
      MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, hm,
      Units.smul_def, zsmul_eq_mul, mul_assoc]
  refine ⟨{ A with cont := ?_ }, hA⟩
  have hc : Continuous (fun v : Fin (p+q) → E =>
      ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
        ∑ s : Equiv.Perm (Fin (p+q)), (Equiv.Perm.sign s : ℤ) *
          a (fun i => v (s (Fin.castAdd q i))) *
          b (fun j => v (s (Fin.natAdd p j)))) := by
    apply continuous_const.mul
    apply continuous_finsetSum
    intro s _
    exact (continuous_const.mul (a.cont.comp (continuous_pi fun i => continuous_apply _))).mul
      (b.cont.comp (continuous_pi fun j => continuous_apply _))
  exact hc.congr (fun v => (hA v).symm)

end CodexAIGC.ContinuousAlternatingWedge
