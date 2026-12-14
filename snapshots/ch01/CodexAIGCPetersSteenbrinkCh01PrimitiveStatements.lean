import CodexAIGCPetersSteenbrinkCh01KahlerStatements

/-! The geometric Lefschetz decompositions (I-12), and the implication
in Remark 1.31. Every image is a power of the original Kahler operator
on the original de Rham quotient. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open Module
open scoped Manifold ContDiff DirectSum
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open CodexAIGC.Voisin Ch02 Ch03 Ch04 Ch05 Ch06
open Ch06.CanonicalPureDeRhamClasses Ch06.OriginalDeRhamLefschetzMap
open Ch06.GradedLefschetzAlgebra
open CodexAIGC.MixedHodge.ManifoldDifferentialForms

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I" => 𝓘(ℂ,Fin n → ℂ)
local notation "J" => realModelWithCorners I
local instance : IsManifold J ∞ M := complex_manifold_real_isManifold I
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local notation "DR" => fun k => SmoothComplexDeRhamCohomology (M := M) J k

def primitiveCohomology (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) (k : ℕ) : Submodule ℂ (DR k) :=
  if k≤n then LinearMap.ker
    (raisingPower DR (originalDeRhamL (M := M) I h hc) (n-k+1) k) else ⊥

def primitiveLefschetzImage (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) (k r : ℕ) : Submodule ℂ (DR k) :=
  if hr : 2*r≤k ∧ k-n≤r then
    (primitiveCohomology (n := n) (M := M) h hc (k-2*r)).map
      ((deRhamDegreeEquiv (n := n) (M := M)
        (show (k-2*r)+2*r=k by omega)).toLinearMap.comp
          (raisingPower DR (originalDeRhamL (M := M) I h hc) r (k-2*r)))
  else ⊥

def purePrimitiveLefschetzImage (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) (p q r : ℕ) : Submodule ℂ (DR (q+p)) :=
  if hr : r≤p ∧ r≤q ∧ (p+q)-n≤r then
    (originalPureDeRhamSubspace (M := M) I (p-r) (q-r) ⊓
      primitiveCohomology (n := n) (M := M) h hc ((q-r)+(p-r))).map
        ((deRhamDegreeEquiv (n := n) (M := M)
          (show ((q-r)+(p-r))+2*r=q+p by omega)).toLinearMap.comp
            (raisingPower DR (originalDeRhamL (M := M) I h hc) r ((q-r)+(p-r))))
  else ⊥

/-- The two decompositions printed as (I-12), together with the Hodge
decomposition of primitive cohomology. Finite index sets include exactly
all possible nonzero powers; the inadmissible summands are zero. -/
def statement_I_12 (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) : Prop :=
  (∀ k : ℕ, DirectSum.IsInternal
    (fun r : Fin (k/2+1) => primitiveLefschetzImage (n := n) (M := M) h hc k r.val)) ∧
  (∀ p q : ℕ,
    (∀ r, purePrimitiveLefschetzImage (n := n) (M := M) h hc p q r ≤
      originalPureDeRhamSubspace (M := M) I p q) ∧
    DirectSum.IsInternal (fun r : Fin (min p q+1) =>
      (purePrimitiveLefschetzImage (n := n) (M := M) h hc p q r.val).comap
        (originalPureDeRhamSubspace (M := M) I p q).subtype)) ∧
  (∀ k : ℕ, DirectSum.IsInternal (fun i : Fin (k+1) =>
    (hodgePiece (n := n) (M := M) k i).comap
      (primitiveCohomology (n := n) (M := M) h hc k).subtype))

/-- The precise implication asserted in Remark 1.31. Hard Lefschetz is
the premise here, as in the source; the decomposition is the conclusion. -/
def statement_1_31 (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) : Prop :=
  (∀ (k : ℕ) (hk : k≤n),
    Function.Bijective (originalDeRhamLefschetzPower (M := M) I h hc k hk)) →
  ∀ k : ℕ, DirectSum.IsInternal
    (fun r : Fin (k/2+1) => primitiveLefschetzImage (n := n) (M := M) h hc k r.val)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
