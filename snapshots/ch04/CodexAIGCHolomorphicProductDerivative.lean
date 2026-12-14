import CodexAIGCKoszulConstructionBase
import CodexAIGCDivisorialDlogCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace Filter
open scoped BigOperators Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.HolomorphicProductDerivative

open HolomorphicCoordinateFunctions
variable {X : AnalyticManifold} {V : Opens X.space} {ι : Type}

theorem value_prod (s : Finset ι) (f : ι → HolomorphicFunction X V) (e : Chart X)
    (z : Coordinates X) (hz : z ∈ chartDomain X V e) :
    value e V (∏ i ∈ s, f i) z = ∏ i ∈ s, value e V (f i) z := by
  let x : V := ⟨e.val.symm z, interior_subset hz.2⟩
  let ev : HolomorphicFunction X V →+* ℂ :=
    { toFun := fun g => g.val x
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have h (g : HolomorphicFunction X V) : value e V g z = ev g :=
    value_from_coordinates e V g z hz
  simp only [h, map_prod]

/-- Fréchet derivative of the product of the actual holomorphic coefficients. -/
theorem fderiv_prod [DecidableEq ι] (s : Finset ι) (f : ι → HolomorphicFunction X V)
    (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X V e) :
    fderiv ℂ (value e V (∏ i ∈ s, f i)) z =
      ∑ i ∈ s, value e V (∏ j ∈ s.erase i, f j) z • fderiv ℂ (value e V (f i)) z := by
  let g (i : ι) := value e V (f i)
  have he : value e V (∏ i ∈ s, f i) =ᶠ[𝓝 z] (∏ i ∈ s, g i) := by
    filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with y hy
    rw [Finset.prod_apply]
    exact value_prod s f e y hy
  have hg : (∏ i ∈ s, g i) = fun x => ∏ i ∈ s, g i x := by
    funext x
    exact Finset.prod_apply _ _ _
  rw [he.fderiv_eq, hg]
  rw [fderiv_finsetProd (fun i _ => (value_analytic e V (f i) z hz).differentiableAt)]
  simp only [value_prod _ f e z hz]

theorem product_omit {R : Type} [CommMonoid R] {n : ℕ} (hn : 0 < n)
    (f : Fin n → R) (i : Fin n) :
    (∏ j, omitFactor hn f i j) = ∏ j ∈ Finset.univ.erase i, f j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [omitFactor, Fin.cast_eq_self]
  apply Finset.prod_bij (fun (j : Fin k) _ => i.succAbove j)
  · intro j _
    exact Finset.mem_erase.mpr ⟨i.succAbove_ne j, Finset.mem_univ _⟩
  · intro j _ j' _ he
    exact Fin.succAbove_right_injective he
  · intro j hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
    exact ⟨k, Finset.mem_univ _, hk⟩
  · intros
    rfl

end CodexAIGC.HolomorphicProductDerivative

#print axioms CodexAIGC.HolomorphicProductDerivative.fderiv_prod
#print axioms CodexAIGC.HolomorphicProductDerivative.product_omit