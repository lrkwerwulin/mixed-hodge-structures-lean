import CodexAIGCLogarithmicNormalExpansion
import CodexAIGCLogarithmicNormalDifferential
import CodexAIGCLogarithmicTangentialPrimitive

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicClosedNormalSum

open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicFactorDerivative LogarithmicCoordinateWeight
  AnalyticCoordinateFaceRestriction

variable {d q : ℕ} {ι : Type} [Fintype ι]

private theorem cast_apply {p r : ℕ} (h : p = r) (a : Form d p) (v : Fin r → E d) :
    (cast (congrArg (Form d) h) a) v = a (v ∘ Fin.cast h) := by
  subst r
  rfl

private theorem analytic_exterior {p : ℕ} {a : E d → Form d p} {x : E d} (ha : AnalyticAt ℂ a x) :
    AnalyticAt ℂ (extDeriv a) x := by
  change AnalyticAt ℂ (fun z => (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (E d) ℂ)
    (fderiv ℂ a z)) x
  exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (E d) ℂ).analyticAt _).comp ha.fderiv

/-- If the derivative of a positive-degree maximal normal sum has lower
weight, each tangential coefficient is closed on its own coordinate face. -/
theorem closed_on_faces {p m : ℕ} (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i))
    (hdist : Function.Injective fun i => coordinateSet (N i))
    (a : ι → E d → Form d p) (B : Finset (Fin d)) (hB : ∀ i, coordinateSet (N i) ⊆ B)
    {x : E d} (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (hlow : ∀ v : Fin ((p+(m+1))+1) → E d,
      Expansion B m x (fun z => extDeriv (LogarithmicNormalExpansion.sum N a) z v))
    (i : ι) :
    ∀ᶠ z in 𝓝 x, (∀ j ∈ coordinateSet (N i), z j = 0) →
      (extDeriv (a i) z).compContinuousLinearMap (project (coordinateSet (N i))) = 0 := by
  apply LogarithmicNormalExpansion.tangential_zero_of_lower N hN hdist
    (fun i => extDeriv (a i)) B hB (fun i => analytic_exterior (ha i)) _ i
  intro v
  let h : (p+1)+(m+1) = (p+(m+1))+1 := Nat.succ_add p (m+1)
  let w : Fin ((p+(m+1))+1) → E d := v ∘ Fin.cast h.symm
  have hv : w ∘ Fin.cast h = v := by
    funext j
    change v (Fin.cast h.symm (Fin.cast h j)) = v j
    exact congrArg v (Fin.ext rfl)
  have ha' : ∀ᶠ z in 𝓝 x, ∀ i, AnalyticAt ℂ (a i) z :=
    Filter.eventually_all.2 (fun i => (ha i).eventually_analyticAt)
  obtain ⟨g,hg,hE⟩ := hlow w
  refine ⟨g,hg,?_⟩
  filter_upwards [hE, ha'] with z hG hAz hz
  have hn (i : ι) (j : Fin (m+1)) : z (N i j) ≠ 0 :=
    hz _ (hB i (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hd := LogarithmicNormalDifferential.exterior_sum Finset.univ N a
    (fun i _ => hAz i) (fun i _ => hn i)
  have he := congrArg (fun f : Form d ((p+(m+1))+1) => f w) hd
  change (cast (congrArg (Form d) h)
    (LogarithmicNormalExpansion.sum N (fun i => extDeriv (a i)) z)) w =
      extDeriv (LogarithmicNormalExpansion.sum N a) z w at he
  rw [cast_apply h, hv] at he
  rw [he]
  exact hG hz

/-- The actual normal coefficients then admit compatible local analytic
primitive corrections, including faces missing from a neighborhood of the
specified chart center. -/
theorem primitive_coefficients {m : ℕ} (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i))
    (hdist : Function.Injective fun i => coordinateSet (N i))
    (a : ι → E d → Form d (q+1)) (B : Finset (Fin d)) (hB : ∀ i, coordinateSet (N i) ⊆ B)
    {x : E d} (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (hlow : ∀ v : Fin (((q+1)+(m+1))+1) → E d,
      Expansion B m x (fun z => extDeriv (LogarithmicNormalExpansion.sum N a) z v)) :
    ∃ b : ι → E d → Form d q, (∀ i, AnalyticAt ℂ (b i) x) ∧
      (∀ i, AnalyticAt ℂ (fun z => a i z - extDeriv (b i) z) x) ∧
      ∀ i, ∀ᶠ z in 𝓝 x, (∀ j ∈ coordinateSet (N i), z j = 0) →
        (a i z - extDeriv (b i) z).compContinuousLinearMap (project (coordinateSet (N i))) = 0 := by
  have h i := LogarithmicTangentialPrimitive.exists_correction (coordinateSet (N i)) (ha i)
    (closed_on_faces N hN hdist a B hB ha hlow i)
  choose b hb hBa hBz using h
  exact ⟨b,hb,hBa,hBz⟩

#print axioms closed_on_faces
#print axioms primitive_coefficients

end CodexAIGC.LogarithmicClosedNormalSum
