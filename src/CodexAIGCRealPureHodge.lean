import CodexAIGCFiltration
import CodexAIGCRealComplexification
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Fixed-weight real Hodge structures on actual C ⊗[R] V, with full
opposedness. Rational realification is proved in a separate module. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def IsRealPure (k : ℤ) (F : DecreasingFiltration ℂ (Carrier V)) : Prop :=
  ∀ p : ℤ, IsCompl (F.step p) (conjSubmodule (F.step (k-p+1)))

structure RealPureHodgeStructure (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (k : ℤ) where
  hodge : DecreasingFiltration ℂ (Carrier V)
  opposed : IsRealPure k hodge

namespace RealPureHodgeStructure
variable {k : ℤ}

def component (H : RealPureHodgeStructure V k) (p q : ℤ) : Submodule ℂ (Carrier V) :=
  if p+q=k then H.hodge.step p ⊓ conjSubmodule (H.hodge.step q) else ⊥

theorem component_on_weight (H : RealPureHodgeStructure V k) (p q : ℤ) (h : p+q=k) :
    H.component p q=H.hodge.step p ⊓ conjSubmodule (H.hodge.step q) := by simp [component,h]

theorem component_off_weight (H : RealPureHodgeStructure V k) (p q : ℤ) (h : p+q≠k) :
    H.component p q=⊥ := by simp [component,h]

@[simp] theorem conj_component (H : RealPureHodgeStructure V k) (p q : ℤ) :
    conjSubmodule (H.component p q)=H.component q p := by
  by_cases h : p+q=k
  · have h' : q+p=k := by omega
    simp [component,h,h',inf_comm]
  · have h' : q+p≠k := by omega
    simp [component,h,h']

def twistFiltration (H : RealPureHodgeStructure V k) (r : ℤ) :
    RealPureHodgeStructure V (k-2*r) where
  hodge := H.hodge.shift r
  opposed := by
    intro p
    change IsCompl (H.hodge.step (p+r))
      (conjSubmodule (H.hodge.step ((k-2*r)-p+1+r)))
    rw [show (k-2*r)-p+1+r=k-(p+r)+1 by omega]
    exact H.opposed (p+r)

end RealPureHodgeStructure
end CodexAIGC.MixedHodge
