import CodexAIGCPetersSteenbrinkCh02AlgebraicDeRham
import CodexAIGCNativeGodementSectionsWeightedFunctor
import CodexAIGCSubcomplexOfDegreeSubobjects
import CodexAIGCGenericSpectralSequence
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.KrullDimension

/-! The precise degeneration assertions in Remark 2.23. The filtration
is the actual stupid filtration on the sheafified Kähler differentials. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open NativeModuleSheaves NativeSheafFilteredComplexData

variable {k : Type} [Field k] {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of k))

private def algebraicFiltrationPiece (a : ℤ) : Subobject (schemeDeRham k s).obj :=
  Classical.choose (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
    (schemeDeRham k s).obj (-a))

/-- The increasing indexing is (W_a=\sigma^{\geq -a}\Omega^\bullet). -/
def algebraicDeRhamFiltered : BoundedFiltered k (S : TopCat) where
  complex := (schemeDeRham k s).obj
  boundedBelow := (schemeDeRham k s).property
  weight := {
    step := algebraicFiltrationPiece s
    monotone := by sorry
    degree_lower := by sorry
    degree_upper := by sorry }

def AlgebraicDeRhamDegeneratesAtEOne : Prop :=
  let G := (algebraicDeRhamFiltered s).godementSectionsWeighted.weighted
  ∀ r : ℕ, 1 ≤ r → ∀ a n : ℤ, G.spectralDifferential r a n = 0

variable (p : ℕ) [Fact p.Prime]

/-- The usual reduction (W_2(k)\to k) is the first Witt coordinate. -/
def wittTwoReduction : TruncatedWittVector p 2 k →+* k where
  toFun x := x.coeff 0
  map_one' := by
    change (WittVector.truncateFun 2 (1 : WittVector p k)).coeff 0 = 1
    exact (WittVector.constantCoeff : WittVector p k →+* k).map_one
  map_mul' := by
    intro a b
    change (WittVector.truncateFun 2 (a.out * b.out)).coeff 0 = a.coeff 0 * b.coeff 0
    rw [WittVector.coeff_truncateFun]
    exact (WittVector.constantCoeff : WittVector p k →+* k).map_mul _ _
  map_zero' := TruncatedWittVector.coeff_zero p 2 k 0
  map_add' := by
    intro a b
    change (WittVector.truncateFun 2 (a.out + b.out)).coeff 0 = a.coeff 0 + b.coeff 0
    rw [WittVector.coeff_truncateFun]
    exact (WittVector.constantCoeff : WittVector p k →+* k).map_add _ _

/-- A smooth proper lift over the actual length-two Witt vectors, with
special fiber the specified k-scheme. -/
structure SmoothProperWittLift where
  scheme : Scheme.{0}
  toWitt : scheme ⟶ Spec (CommRingCat.of (TruncatedWittVector p 2 k))
  smooth : Smooth toWitt
  proper : IsProper toWitt
  specialFiber : S ≅ pullback toWitt (Scheme.Spec.map (CommRingCat.ofHom (wittTwoReduction p)).op)
  over : specialFiber.hom ≫ pullback.snd toWitt
    (Scheme.Spec.map (CommRingCat.ofHom (wittTwoReduction p)).op) = s

/-- Deligne–Illusie, Corollary 2.4. The dimension bound is inclusive. -/
theorem remark_2_23_DeligneIllusie [CharP k p] [PerfectField k]
    (_ : Smooth s) (_ : IsProper s) (_ : SmoothProperWittLift s p)
    (_ : topologicalKrullDim S ≤ p) : AlgebraicDeRhamDegeneratesAtEOne s := by
  sorry

/-- The smooth proper characteristic-zero consequence of the same argument. -/
theorem remark_2_23_charZero [CharZero k] (_ : Smooth s) (_ : IsProper s) :
    AlgebraicDeRhamDegeneratesAtEOne s := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
