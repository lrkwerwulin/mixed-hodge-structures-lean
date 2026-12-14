import CodexAIGCRealHodgeAbelian

/-! Full multiweight real Hodge morphisms are strict on all Hodge tails,
weight families and their intersections. These are consequences of the
actual internal decomposition, rather than fields of the morphism. -/
noncomputable section
namespace CodexAIGC.MixedHodge.RealHodgeMorphism
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  {H : RealHodgeStructure V} {G : RealHodgeStructure U}

theorem strict_subfamily (f : RealHodgeMorphism H G) (s : Set (ℤ × ℤ)) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (⨆ i ∈ s,H.component i) (⨆ i ∈ s,G.component i) :=
  splitFamily_strict_map H.component G.component H.internal G.internal
    (f.linear.baseChange ℂ) f.preserves s

theorem strict_hodge_step (f : RealHodgeMorphism H G) (p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p) (G.hodge.step p) :=
  f.strict_subfamily {i | p ≤ i.1}

theorem hodge_step_map_eq (f : RealHodgeMorphism H G) (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ)=
      LinearMap.range (f.linear.baseChange ℂ) ⊓ G.hodge.step p :=
  f.strict_hodge_step p

theorem lift_hodge_step (f : RealHodgeMorphism H G) (p : ℤ)
    {y : Carrier U} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ)) (hp : y ∈ G.hodge.step p) :
    ∃ x,x∈H.hodge.step p ∧ f.linear.baseChange ℂ x=y :=
  (f.strict_hodge_step p).lift hy hp

theorem strict_complexWeight (f : RealHodgeMorphism H G) (k : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.complexWeight k) (G.complexWeight k) :=
  f.strict_subfamily {i | i.1+i.2=k}

theorem strict_hodge_weight_intersection (f : RealHodgeMorphism H G) (p k : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p ⊓ H.complexWeight k) (G.hodge.step p ⊓ G.complexWeight k) :=
  splitFamily_strict_intersection H.component G.component H.internal G.internal
    (f.linear.baseChange ℂ) f.preserves {i | p ≤ i.1} {i | i.1+i.2=k}

end CodexAIGC.MixedHodge.RealHodgeMorphism
