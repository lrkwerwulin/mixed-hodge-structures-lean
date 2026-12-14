import CodexAIGCFinitePureGradedCoordinates

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification

theorem mixed_pure_map_zero_of_weights_ne {V U : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    {i j : ℤ} (H : PureHodgeStructure V i) (G : PureHodgeStructure U j)
    (f : MixedHodgeMorphism H.toMixed G.toMixed) (hij : i ≠ j) : f.linear = 0 := by
  ext x
  by_cases h : i < j
  · have hx : x ∈ H.toMixed.weight.step i := by
      simp [PureHodgeStructure.toMixed,IncreasingFiltration.concentrated]
    have hf := f.weight_preserves i ⟨x,hx,rfl⟩
    simpa [PureHodgeStructure.toMixed,IncreasingFiltration.concentrated,h] using hf
  · have ht : f.linear x ∈ G.toMixed.weight.step (i-1) := by
      have hi : ¬ i - 1 < j := by omega
      simp [PureHodgeStructure.toMixed,IncreasingFiltration.concentrated,hi]
    obtain ⟨a,ha,hfa⟩ := f.lift_weight_step (i-1) ⟨x,rfl⟩ ht
    have ha0 : a = 0 := by
      have hi : i - 1 < i := by omega
      simpa [PureHodgeStructure.toMixed,IncreasingFiltration.concentrated,hi] using ha
    rw [ha0,map_zero] at hfa
    exact hfa.symm

namespace FinitePureGradedCat

def coordinateMorphism {X Y : FinitePureGradedCat.{u}} (f : splitObject X ⟶ splitObject Y) (k : ℤ) :
    X.piece k ⟶ Y.piece k :=
  PureHodgeMorphism.ofMixed ((Y.coordinateProjection k).comp (f.comp (X.coordinateInclusion k)))

theorem off_diagonal_zero {X Y : FinitePureGradedCat.{u}} (f : splitObject X ⟶ splitObject Y)
    (i j : ℤ) (hij : i ≠ j) (x : (X.piece i).carrier) :
    (f.linear (X.carrierSingle i x)) j = 0 :=
  congrArg (fun a => a x) (mixed_pure_map_zero_of_weights_ne (X.piece i).hodge (Y.piece j).hodge
    ((Y.coordinateProjection j).comp (f.comp (X.coordinateInclusion i))) hij)

theorem realization_coordinateMorphism {X Y : FinitePureGradedCat.{u}}
    (f : splitObject X ⟶ splitObject Y) : splitMap (coordinateMorphism f) = f := by
  classical
  apply MixedHodgeMorphism.linear_ext
  apply LinearMap.ext
  intro x
  change (realizationLinear (coordinateMorphism f) x : RationalCarrier Y) = f.linear x
  funext k
  change (f.linear (X.carrierSingle k (x k))) k = f.linear x k
  have he : f.linear x k = ∑ i ∈ X.support, (f.linear (X.carrierSingle i (x i))) k := by
    conv_lhs => rw [← X.carrier_sum_singles x]
    rw [map_sum,Finset.sum_apply]
  rw [he,Finset.sum_eq_single k]
  · intro i _ hik
    exact off_diagonal_zero f i k hik (x i)
  · intro hk
    haveI := X.outside_zero k hk
    rw [Subsingleton.elim (x k) 0,map_zero,map_zero]
    rfl

instance : splitFunctor.{u}.Full where
  map_surjective f := ⟨coordinateMorphism f,realization_coordinateMorphism f⟩

instance : splitFunctor.{u}.Faithful where
  map_injective := by
    intro X Y f g he
    funext k
    apply PureHodgeMorphism.linear_ext
    ext x
    have h := congrArg (fun a => a.linear (X.carrierSingle k x) k) he
    change (f k).linear ((X.carrierSingle k x) k) = (g k).linear ((X.carrierSingle k x) k) at h
    simpa [carrierSingle,LinearMap.single_apply] using h

end FinitePureGradedCat
end CodexAIGC.MixedHodge
