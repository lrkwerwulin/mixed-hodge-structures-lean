import CodexAIGCPetersSteenbrinkCh02AbsoluteHodge
import CodexAIGCPetersSteenbrinkCh02RefinedThom

/-! The cycle statement of Remark 2.36. The conjugate Betti classes
are the fundamental classes of the actual cycle on each complex fiber. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite
open Ch04 NativeModuleSheaves

variable {k : Type} [Field k] [CharZero k] {S : Scheme.{0}}
    {s : S ⟶ Spec (CommRingCat.of k)}

/-- An algebraic cycle is a finite formal sum of actual reduced
irreducible closed subvarieties in the given scheme. -/
structure AlgebraicCycleOn (S : Scheme.{0}) where
  count : ℕ
  component : Fin count → Scheme.{0}
  inclusion : ∀ j, component j ⟶ S
  closed : ∀ j, IsClosedImmersion (inclusion j)
  irreducible : ∀ j, IrreducibleSpace (component j)
  reduced : ∀ j (U : (component j).Opens), IsReduced ((component j).presheaf.obj (op U))
  multiplicity : Fin count → ℤ

variable (Z : AlgebraicCycleOn S) {σ : k →+* ℂ} (A : EmbeddedAnalytification s σ)

/-- The complex points of the actual base change of the j-th
subvariety, including the embedding of k fixed by A. -/
def conjugateComponent (j : Fin Z.count) : Set A.X.space :=
  {x | ∃ y : complexBase ⟶ Z.component j, y ≫ Z.inclusion j = A.originalPoint x}

/-- The geometric decomposition of one component after base change.
Over the chosen algebraically closed field of characteristic zero its
reduced components each have multiplicity one. -/
structure ConjugateCycleComponent (j : Fin Z.count) (d : ℕ) where
  count : ℕ
  support : Fin count → ClosedAnalyticSupport A.X
  union_eq : (⋃ i, (support i).carrier) = conjugateComponent Z A j
  distinct : Function.Injective (fun i => (support i).carrier)
  pure_codimension : ∀ i, (support i).HasPureCodimension d
  irreducible : ∀ i, (support i).IsAnalyticallyIrreducible
  thom : ∀ i, IntegralThomCohomology (support i) d
  thom_oriented : ∀ i, IsOrientedIntegralThom (support i) d (thom i)

/-- The cycle class is obtained by forgetting support on each of the
actual oriented complex Thom classes, with the original multiplicities. -/
def conjugateCycleBettiClass (d : ℕ) (P : ∀ j, ConjugateCycleComponent Z A j d) :
    ordinaryCohomology ℂ A.X.space (2*(d : ℤ)) :=
  (complexBettiToDeRham A.X (2*(d : ℤ))).inv
    (∑ j : Fin Z.count, Z.multiplicity j •
      ∑ i : Fin (P j).count,
        forgetSupports ℂ A.X.space ((P j).support i).complement
          (holomorphicDeRhamPlus A.X) (2*(d : ℤ))
          (integralThomComplexImage ((P j).support i) d ((P j).thom i)))

/-- Remark 2.36. The actual conjugate cycle classes descend to one
Tate-twisted algebraic de Rham class and give an absolute Hodge class. -/
theorem remark_2_36_cycleClass (V : AbsoluteHodgeVariety s) (d : ℕ)
    (P : ∀ (σ : k →+* ℂ) (j : Fin Z.count), ConjugateCycleComponent Z (V.complexModels σ) j d) :
    ∃! b : AbsoluteHodgeCarrier s d,
      IsAbsoluteHodgeClass s V d b ∧ ∀ σ : k →+* ℂ,
        bettiImageOfTateClass s (V.complexModels σ) d b =
          conjugateCycleBettiClass Z (V.complexModels σ) d (P σ) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
