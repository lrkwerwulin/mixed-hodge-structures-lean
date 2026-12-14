import CodexAIGCFiltration
import CodexAIGCComplexification
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Pure rational Hodge structures via opposed filtrations

This is the finite dimensional rational, fixed weight presentation. The direct
sum presentation of Definition 2.1 and its equivalence are separate targets.
-/

noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification

variable {V V' V'' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']

/-- Full opposedness: both intersection zero and sum equal to the whole space. -/
def IsPure (weight : ℤ) (F : DecreasingFiltration ℂ (Carrier V)) : Prop :=
  ∀ p : ℤ, IsCompl (F.step p) (conjSubmodule (F.step (weight - p + 1)))

structure PureHodgeStructure (V : Type*) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (weight : ℤ) where
  hodge : DecreasingFiltration ℂ (Carrier V)
  opposed : IsPure weight hodge

namespace PureHodgeStructure

variable {k : ℤ}

/-- Off the prescribed weight, a Hodge component is zero. -/
def component (H : PureHodgeStructure V k) (p q : ℤ) : Submodule ℂ (Carrier V) :=
  if p + q = k then H.hodge.step p ⊓ conjSubmodule (H.hodge.step q) else ⊥

theorem component_on_weight (H : PureHodgeStructure V k) (p q : ℤ)
    (h : p + q = k) :
    H.component p q = H.hodge.step p ⊓ conjSubmodule (H.hodge.step q) := by
  simp [component, h]

theorem component_off_weight (H : PureHodgeStructure V k) (p q : ℤ)
    (h : p + q ≠ k) : H.component p q = ⊥ := by simp [component, h]

/-- Conjugation exchanges the two Hodge indices. -/
@[simp] theorem conj_component (H : PureHodgeStructure V k) (p q : ℤ) :
    conjSubmodule (H.component p q) = H.component q p := by
  by_cases h : p + q = k
  · have h' : q + p = k := by omega
    simp [component, h, h', inf_comm]
  · have h' : q + p ≠ k := by omega
    simp [component, h, h']

/-- A Tate reindexing shifts the weight by twice the index. -/
def twistFiltration (H : PureHodgeStructure V k) (r : ℤ) :
    PureHodgeStructure V (k - 2 * r) where
  hodge := H.hodge.shift r
  opposed := by
    intro p
    change IsCompl (H.hodge.step (p + r))
      (conjSubmodule (H.hodge.step ((k - 2 * r) - p + 1 + r)))
    have h : (k - 2 * r) - p + 1 + r = k - (p + r) + 1 := by omega
    rw [h]
    exact H.opposed (p + r)

end PureHodgeStructure

omit [FiniteDimensional ℚ V] in
/-- Concentration at `(r,r)` has weight `2r`. -/
theorem isPure_concentrated (r : ℤ) :
    IsPure (V := V) (2 * r) (DecreasingFiltration.concentrated r) := by
  intro p
  by_cases hp : p ≤ r
  · have hq : ¬ 2 * r - p + 1 ≤ r := by omega
    simpa [DecreasingFiltration.concentrated, hp, hq] using
      (isCompl_top_bot : IsCompl (⊤ : Submodule ℂ (Carrier V)) ⊥)
  · have hq : 2 * r - p + 1 ≤ r := by omega
    simpa [DecreasingFiltration.concentrated, hp, hq] using
      (isCompl_bot_top : IsCompl (⊥ : Submodule ℂ (Carrier V)) ⊤)

/-- The rational Tate structure `Q(m)`, of weight `-2m`. -/
def rationalTate (m : ℤ) : PureHodgeStructure ℚ (-2 * m) where
  hodge := DecreasingFiltration.concentrated (-m)
  opposed := by
    convert isPure_concentrated (V := ℚ) (-m) using 1
    omega

@[simp] theorem rationalTate_hodge_step (m p : ℤ) :
    (rationalTate m).hodge.step p = if p ≤ -m then ⊤ else ⊥ := rfl

/-- A rational linear map whose actual complexification preserves the filtration. -/
structure PureHodgeMorphism {k : ℤ} (H : PureHodgeStructure V k)
    (H' : PureHodgeStructure V' k) where
  linear : V →ₗ[ℚ] V'
  preserves : H.hodge.Preserves H'.hodge (linear.baseChange ℂ)

namespace PureHodgeMorphism

variable {k : ℤ} {H : PureHodgeStructure V k}
  {H' : PureHodgeStructure V' k} {H'' : PureHodgeStructure V'' k}

def id (H : PureHodgeStructure V k) : PureHodgeMorphism H H where
  linear := LinearMap.id
  preserves := by
    rw [LinearMap.baseChange_id]
    exact H.hodge.preserves_id

def comp (g : PureHodgeMorphism H' H'') (f : PureHodgeMorphism H H') :
    PureHodgeMorphism H H'' where
  linear := g.linear.comp f.linear
  preserves := by
    rw [LinearMap.baseChange_comp]
    exact H.hodge.preserves_comp H'.hodge H''.hodge _ _ f.preserves g.preserves

end PureHodgeMorphism

end CodexAIGC.MixedHodge
