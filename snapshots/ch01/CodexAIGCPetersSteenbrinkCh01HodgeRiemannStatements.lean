import CodexAIGCPetersSteenbrinkCh01PrimitiveStatements
import CodexAIGCVoisinCh07OriginalComplexTopTraceDraftV1

/-! Geometric content of 1.33 using the actual wedge integral. The
coefficient-subring refinement is not counted as covered by this module.
The printed equality with the Hodge norm is recorded with the factorial
dictated by (I-15); this is a project correction, not an author erratum. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
open Module
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
open CodexAIGC.Voisin Ch02 Ch03 Ch04 Ch05 Ch06
open Ch06.CanonicalPureDeRhamClasses Ch06.OriginalDeRhamLefschetzMap
open Ch06.OriginalTotalKahlerHodge Ch06.DeRhamConjugation
open Ch07.OriginalComplexTopTrace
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

/-- Epsilon(k) times integration of alpha wedge beta wedge omega^(n-k).
Both integration and wedge are the native operations on the original X. -/
def hodgeRiemannForm (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) (k : ℕ) (hk : k≤n) :
    DR k →ₗ[ℂ] DR k →ₗ[ℂ] ℂ :=
  ((-1 : ℂ)^(k*(k-1)/2)) •
    { toFun := fun α => (originalComplexPoincarePairing (M := M) I h
        (show k+(2*n-k)=finrank ℝ (Fin n → ℂ) by
          have hd : finrank ℝ (Fin n → ℂ)=2*n := by
            simp [Module.finrank_pi_fintype,mul_comm]
          omega) α).comp (originalDeRhamLefschetzPower (M := M) I h hc k hk)
      map_add' := by
        intro α β
        apply LinearMap.ext
        intro γ
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c α
        apply LinearMap.ext
        intro β
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply] }

def deRhamHodgeInner (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) (k : ℕ) (u v : DR k) : ℂ :=
  nativeHermitianComplexL2 (M := M) I h
    ((originalHarmonicDeRhamEquiv (M := M) I h hc k).symm u).val
    ((originalHarmonicDeRhamEquiv (M := M) I h hc k).symm v).val

/-- Skew symmetry, orthogonality, primitive positivity, its exact
factorial normalization, and reality on genuine real classes. This is
the geometric core, not the omitted arbitrary-subring assertion. -/
def statement_1_33_geometric_corrected (h : ComplexMetricData (n := n) (M := M))
    (hc : isKahler (n := n) (M := M) h) (k : ℕ) (hk : k≤n) : Prop :=
  let Q := hodgeRiemannForm (n := n) (M := M) h hc k hk
  (∀ u v : DR k, Q u v=((-1 : ℂ)^k)*Q v u) ∧
  (∀ (p q r s : ℕ) (epq : q+p=k) (ers : s+r=k), (r,s)≠(q,p) →
    ∀ (u : originalPureDeRhamSubspace (M := M) I p q)
      (v : originalPureDeRhamSubspace (M := M) I r s),
      Q (deRhamDegreeEquiv (n := n) (M := M) epq u)
        (deRhamDegreeEquiv (n := n) (M := M) ers v)=0) ∧
  (∀ (p q : ℕ) (epq : q+p=k) (u : originalPureDeRhamSubspace (M := M) I p q),
    let c := deRhamDegreeEquiv (n := n) (M := M) epq u
    c ∈ primitiveCohomology (n := n) (M := M) h hc k →
      (Complex.I^((p : ℤ)-(q : ℤ)))*Q c (originalDeRhamConjugation (M := M) J k c)=
        (Nat.factorial (n-k) : ℂ)*deRhamHodgeInner (n := n) (M := M) h hc k c c ∧
      (c≠0 → 0<((Complex.I^((p : ℤ)-(q : ℤ)))*
        Q c (originalDeRhamConjugation (M := M) J k c)).re)) ∧
  (∀ u v : DR k, originalDeRhamConjugation (M := M) J k u=u →
    originalDeRhamConjugation (M := M) J k v=v → (Q u v).im=0)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
