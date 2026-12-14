import CodexAIGCFinitePureGradedLimits

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat
open CategoryTheory CategoryTheory.Limits

theorem component_injective {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) [Mono f] (k : ℤ) :
    Function.Injective (f k).linear := by
  have hk : kernelArrow f = 0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition,zero_comp]
  have hkl := congrArg (fun g => (g k).linear) hk
  intro a b hab
  have hz : a-b ∈ LinearMap.ker (f k).linear := by
    change (f k).linear (a-b)=0
    rw [map_sub,hab,sub_self]
  exact sub_eq_zero.mp (congrArg (fun g => g ⟨a-b,hz⟩) hkl)

theorem component_surjective {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) [Epi f] (k : ℤ) :
    Function.Surjective (f k).linear := by
  have hc : cokernelArrow f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition,comp_zero]
  have hcl := congrArg (fun g => (g k).linear) hc
  intro y
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (f k).linear)).mp
    (congrArg (fun g => g y) hcl)

instance component_mono {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) [Mono f] (k : ℤ) : Mono (f k) where
  right_cancellation g h he := by
    apply PureHodgeMorphism.linear_ext
    ext x
    apply component_injective f k
    exact congrArg (fun a => a.linear x) he

instance component_epi {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) [Epi f] (k : ℤ) : Epi (f k) where
  left_cancellation g h he := by
    apply PureHodgeMorphism.linear_ext
    ext x
    obtain ⟨y,rfl⟩ := component_surjective f k x
    exact congrArg (fun a => a.linear y) he

@[implicit_reducible]
def normalMonoOfMono {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) [Mono f] : NormalMono f where
  Z := cokernelObject f
  g := cokernelArrow f
  w := cokernelArrow_condition f
  isLimit := KernelFork.IsLimit.ofι f (cokernelArrow_condition f)
    (fun g h k => (PureHodgeCat.normalMonoLiftData (f k) (g k) (congrFun h k)).val)
    (by intro Z g h; funext k; exact
      (PureHodgeCat.normalMonoLiftData (f k) (g k) (congrFun h k)).property)
    (by intro Z g h m hm; apply (cancel_mono f).mp; exact hm.trans (by
      funext k; exact (PureHodgeCat.normalMonoLiftData (f k) (g k) (congrFun h k)).property.symm))

@[implicit_reducible]
def normalEpiOfEpi {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) [Epi f] : NormalEpi f where
  W := kernelObject f
  g := kernelArrow f
  w := kernelArrow_condition f
  isColimit := CokernelCofork.IsColimit.ofπ f (kernelArrow_condition f)
    (fun g h k => (PureHodgeCat.normalEpiDescData (f k) (g k) (congrFun h k)).val)
    (by intro Z g h; funext k; exact
      (PureHodgeCat.normalEpiDescData (f k) (g k) (congrFun h k)).property)
    (by intro Z g h m hm; apply (cancel_epi f).mp; exact hm.trans (by
      funext k; exact (PureHodgeCat.normalEpiDescData (f k) (g k) (congrFun h k)).property.symm))

instance : IsNormalMonoCategory FinitePureGradedCat.{u} where
  normalMonoOfMono f := ⟨normalMonoOfMono f⟩

instance : IsNormalEpiCategory FinitePureGradedCat.{u} where
  normalEpiOfEpi f := ⟨normalEpiOfEpi f⟩

instance : Abelian FinitePureGradedCat.{u} where

end CodexAIGC.MixedHodge.FinitePureGradedCat

