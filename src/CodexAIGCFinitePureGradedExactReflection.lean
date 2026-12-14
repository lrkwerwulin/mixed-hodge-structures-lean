import CodexAIGCRationalSplitPureCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat

theorem realizationLinear_single {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) (k : ℤ) :
    (realizationLinear f).comp (X.carrierSingle k) = (Y.carrierSingle k).comp (f k).linear := by
  classical
  apply LinearMap.ext
  intro x
  funext j
  change (f j).linear ((X.carrierSingle k x) j) = (Y.carrierSingle k ((f k).linear x)) j
  by_cases hj : j = k
  · subst j; simp [carrierSingle,LinearMap.single_apply]
  · simp [carrierSingle,LinearMap.single_apply,Pi.single_eq_of_ne hj]

theorem splitMap_reflects_shortExact {X Y Z : FinitePureGradedCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : MixedHodgeCat.ShortExactData (splitMap f) (splitMap g)) : ShortExactData f g where
  injective k := by
    intro x y he
    have hs : (realizationLinear f) (X.carrierSingle k x) =
        (realizationLinear f) (X.carrierSingle k y) := by
      calc
        _ = Y.carrierSingle k ((f k).linear x) :=
          congrArg (fun a => a x) (realizationLinear_single f k)
        _ = Y.carrierSingle k ((f k).linear y) := congrArg (Y.carrierSingle k) he
        _ = _ := (congrArg (fun a => a y) (realizationLinear_single f k)).symm
    have hx := h.injective hs
    have hk := congrFun hx k
    simpa [carrierSingle,LinearMap.single_apply] using hk
  exact k := by
    intro y
    constructor
    · intro hy
      have hz : (realizationLinear g) (Y.carrierSingle k y) = 0 := by
        rw [← LinearMap.comp_apply,realizationLinear_single,LinearMap.comp_apply,hy,map_zero]
      obtain ⟨x,hx⟩ := (h.exact _).mp hz
      refine ⟨x k,?_⟩
      have hk := congrFun hx k
      change (f k).linear (x k) = (Y.carrierSingle k y) k at hk
      simpa [carrierSingle,LinearMap.single_apply] using hk
    · rintro ⟨x,rfl⟩
      have hz := h.exact.apply_apply_eq_zero (X.carrierSingle k x)
      have hk := congrFun hz k
      change (g k).linear ((f k).linear ((X.carrierSingle k x) k)) = 0 at hk
      simpa [carrierSingle,LinearMap.single_apply] using hk
  surjective k := by
    intro y
    obtain ⟨x,hx⟩ := h.surjective (Z.carrierSingle k y)
    refine ⟨x k,?_⟩
    have hk := congrFun hx k
    change (g k).linear (x k) = (Z.carrierSingle k y) k at hk
    simpa [carrierSingle,LinearMap.single_apply] using hk

/-- Actual componentwise exact relations are precisely the actual rational
short-exact relations after realization in the full rational-split category. -/
theorem splitMap_shortExact_iff {X Y Z : FinitePureGradedCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    MixedHodgeCat.ShortExactData (splitMap f) (splitMap g) ↔ ShortExactData f g :=
  ⟨splitMap_reflects_shortExact f g,splitMap_shortExact f g⟩

end CodexAIGC.MixedHodge.FinitePureGradedCat
