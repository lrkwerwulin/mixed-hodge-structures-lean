import CodexAIGCEulerPureReweight
import CodexAIGCNormalizedEulerE2Comparison

/-! Actual indexed-image comparison separates arithmetic casts from Hodge structures. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace PureEuler

 theorem indexed_image_object_eq {ι : Type v} (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, FiniteDimensional ℚ (M i)]
    (wt : ι → ℤ) (P : ∀ i, PureHodgeStructure (M i) (wt i))
    {A : Type u} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    {k : ℤ} (S : PureHodgeStructure A k) (i j : ι) (hij : i=j)
    (hsi : k=wt i) (hjs : wt j=k)
    (f : PureHodgeMorphism (S.reweight hsi) (P i))
    (g : PureHodgeMorphism S ((P j).reweight hjs))
    (he : HEq f.linear g.linear) : object f.image = object g.image := by
  subst j
  subst k
  cases f with
  | mk lf hf =>
    cases g with
    | mk lg hg =>
      have hl : lf=lg := eq_of_heq he
      subst lg
      rfl

end PureEuler
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

set_option maxHeartbeats 800000 in
 theorem eOne_incoming_differential_heq (a n : ℤ) :
    HEq (H.eOneIncomingMorphism a n).linear
      (H.eOneDifferentialMorphism (a+1) (n-1)).linear := by
  change HEq (H.filtered.spectralIncoming 1 a n)
    (H.filtered.spectralDifferential 1 (a+1) (n-1))
  unfold FilteredRationalCochainComplex.spectralIncoming FilteredRationalCochainComplex.spectralDifferential
  congr! +typeEqs <;> omega

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
