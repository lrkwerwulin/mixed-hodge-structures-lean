import CodexAIGCPureHodge
import CodexAIGCGradedQuotient
import CodexAIGCWeightFiltration
import CodexAIGCFilteredLinearMap

/-!
# Rational mixed Hodge structures

The weight filtration lives on the original rational vector space. The Hodge
filtration is induced on the actual complexification of each rational graded
piece by restricting to `ℂ ⊗ W_n`, then taking its quotient projection.

Strictness, Deligne splitting and abelianity are not definition fields.
-/

noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification

variable {V V' V'' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']

/-- The induced filtration on `ℂ ⊗ (W_n / W_{n-1})`, with no chosen splitting. -/
def inducedGradedHodge (W : IncreasingFiltration ℚ V)
    (F : DecreasingFiltration ℂ (Carrier V)) (n : ℤ) :
    DecreasingFiltration ℂ (Carrier (W.Graded n)) :=
  (F.comap ((W.step n).subtype.baseChange ℂ)
    (tensorSubspaceEmbedding_injective (W.step n))).map
      (complexGradedProjection (W.step n) (W.step (n - 1)))
      (complexGradedProjection_surjective (W.step n) (W.step (n - 1)))

omit [FiniteDimensional ℚ V] in
/-- Formula for the induced Hodge step: restriction followed by quotient. -/
@[simp] theorem inducedGradedHodge_step (W : IncreasingFiltration ℚ V)
    (F : DecreasingFiltration ℂ (Carrier V)) (n p : ℤ) :
    (inducedGradedHodge W F n).step p =
      ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
        (complexGradedProjection (W.step n) (W.step (n - 1))) := rfl

/-- Definition 3.1 over `ℚ`; integral and other coefficient rings are separate targets. -/
structure MixedHodgeStructure (V : Type*) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] where
  weight : IncreasingFiltration ℚ V
  hodge : DecreasingFiltration ℂ (Carrier V)
  graded_pure : ∀ n : ℤ, IsPure n (inducedGradedHodge weight hodge n)

namespace MixedHodgeStructure

/-- Every actual rational graded piece carries the induced pure structure. -/
def graded (H : MixedHodgeStructure V) (n : ℤ) :
    PureHodgeStructure (H.weight.Graded n) n where
  hodge := inducedGradedHodge H.weight H.hodge n
  opposed := H.graded_pure n

end MixedHodgeStructure

structure MixedHodgeMorphism (H : MixedHodgeStructure V)
    (H' : MixedHodgeStructure V') where
  linear : V →ₗ[ℚ] V'
  weight_preserves : ∀ n : ℤ, (H.weight.step n).map linear ≤ H'.weight.step n
  hodge_preserves : H.hodge.Preserves H'.hodge (linear.baseChange ℂ)

namespace MixedHodgeMorphism

variable {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'}
  {H'' : MixedHodgeStructure V''}

def id (H : MixedHodgeStructure V) : MixedHodgeMorphism H H where
  linear := LinearMap.id
  weight_preserves := by intro n; simp
  hodge_preserves := by
    rw [LinearMap.baseChange_id]
    exact H.hodge.preserves_id

def comp (g : MixedHodgeMorphism H' H'') (f : MixedHodgeMorphism H H') :
    MixedHodgeMorphism H H'' where
  linear := g.linear.comp f.linear
  weight_preserves := by
    intro n
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.weight_preserves n)).trans (g.weight_preserves n)
  hodge_preserves := by
    rw [LinearMap.baseChange_comp]
    exact H.hodge.preserves_comp H'.hodge H''.hodge _ _
      f.hodge_preserves g.hodge_preserves

/-- The rational map on true weight graded quotients. -/
def gradedLinear (f : MixedHodgeMorphism H H') (n : ℤ) :
    H.weight.Graded n →ₗ[ℚ] H'.weight.Graded n :=
  gradedMap (H.weight.step n) (H.weight.step (n - 1))
    (H'.weight.step n) (H'.weight.step (n - 1)) f.linear
    (fun x hx => f.weight_preserves n ⟨x, hx, rfl⟩)
    (fun x hx => f.weight_preserves (n - 1) ⟨x, hx, rfl⟩)

@[simp] theorem gradedLinear_class (f : MixedHodgeMorphism H H') (n : ℤ)
    (x : H.weight.step n) :
    f.gradedLinear n (gradedClass (H.weight.step n) (H.weight.step (n - 1)) x) =
      gradedClass (H'.weight.step n) (H'.weight.step (n - 1))
        ⟨f.linear x, f.weight_preserves n ⟨x, x.property, rfl⟩⟩ := rfl

end MixedHodgeMorphism

end CodexAIGC.MixedHodge
