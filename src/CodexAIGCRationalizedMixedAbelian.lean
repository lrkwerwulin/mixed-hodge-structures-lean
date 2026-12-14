import CodexAIGCRationalizedMixedProducts
noncomputable section
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
namespace RationalizedMixedHodgeCat
def kernelObject {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) : (RationalizedMixedHodgeCat.{u} R K e) where
  carrier := ModuleCat.of R (LinearMap.ker f.linear)
  hodge := f.kernel

def kernelArrow {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  f.kernelInclusion

omit [IsScalarTower R K ℂ] in
theorem kernelArrow_condition {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) :
    kernelArrow f ≫ f = 0 := by
  apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
  ext x
  exact x.property

def kernelFork {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelArrow f) (kernelArrow_condition f)

def kernelForkIsLimit {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelArrow f) (kernelArrow_condition f)
    (fun g h => f.kernelLift g (congrArg RationalizedCoefficientMixedHodgeMorphism.linear h))
    (fun g h => f.kernelLift_factorization g (congrArg RationalizedCoefficientMixedHodgeMorphism.linear h))
    (fun g h m hm => f.kernelLift_unique g (congrArg RationalizedCoefficientMixedHodgeMorphism.linear h) m hm)

instance : HasKernels ((RationalizedMixedHodgeCat.{u} R K e)) where
  has_limit f := ⟨⟨⟨kernelFork f, kernelForkIsLimit f⟩⟩⟩

def cokernelObject {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) : (RationalizedMixedHodgeCat.{u} R K e) where
  carrier := ModuleCat.of R (Y.carrier ⧸ LinearMap.range f.linear)
  hodge := f.cokernel

def cokernelArrow {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  f.cokernelProjection

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem cokernelArrow_condition {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) :
    f ≫ cokernelArrow f = 0 := by
  apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
  ext x
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x, rfl⟩

def cokernelCofork {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelArrow f) (cokernelArrow_condition f)

def cokernelCoforkIsColimit {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelArrow f) (cokernelArrow_condition f)
    (fun g h => f.cokernelDesc g (congrArg RationalizedCoefficientMixedHodgeMorphism.linear h))
    (fun g h => f.cokernelDesc_factorization g (congrArg RationalizedCoefficientMixedHodgeMorphism.linear h))
    (fun g h m hm => f.cokernelDesc_unique g (congrArg RationalizedCoefficientMixedHodgeMorphism.linear h) m hm)

instance : HasCokernels ((RationalizedMixedHodgeCat.{u} R K e)) where
  has_colimit f := ⟨⟨⟨cokernelCofork f, cokernelCoforkIsColimit f⟩⟩⟩

def zeroObject : RationalizedMixedHodgeCat.{u} R K e := by
  letI : Subsingleton (K ⊗[R] PUnit.{u+1}) := by
    have hzero : ∀ x : K ⊗[R] PUnit.{u+1},x=0 := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul z v => rw [Subsingleton.elim v 0,TensorProduct.tmul_zero]
      | add x y hx hy => simp [hx,hy]
    exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact {
    carrier := ModuleCat.of R PUnit.{u+1}
    hodge := {
      fieldHodge := (FieldMixedHodgeCat.zeroObject.{u} (K:=K)).hodge.transport
        (LinearEquiv.ofSubsingleton (K ⊗[R] PUnit.{u+1}) PUnit.{u+1}) }
  }
instance : Subsingleton (zeroObject.{u} (R:=R) (K:=K) (e:=e)).carrier :=
  inferInstanceAs (Subsingleton PUnit.{u+1})
def zeroObjectIsZero : IsZero (zeroObject.{u} (R:=R) (K:=K) (e:=e)) where
  unique_to Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply RationalizedCoefficientMixedHodgeMorphism.linear_ext
      ext x
      change f.linear x=0
      rw [Subsingleton.elim x 0,map_zero] }⟩
  unique_from Y := ⟨{
    default := 0
    uniq := by intro f; apply RationalizedCoefficientMixedHodgeMorphism.linear_ext; ext x; exact Subsingleton.elim _ _ }⟩
instance : HasZeroObject (RationalizedMixedHodgeCat.{u} R K e) :=
  (zeroObjectIsZero (R:=R) (K:=K) (e:=e)).hasZeroObject
instance : HasFiniteProducts (RationalizedMixedHodgeCat.{u} R K e) :=
  hasFiniteProducts_of_has_binary_and_terminal
omit [IsScalarTower R K ℂ] in
theorem linear_injective_of_mono {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.linear := by
  have hk : kernelArrow f = 0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition, zero_comp]
  have hkl : (kernelArrow f).linear = 0 := congrArg RationalizedCoefficientMixedHodgeMorphism.linear hk
  intro a b hab
  have hsub : a - b ∈ LinearMap.ker f.linear := by
    change f.linear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have heq : a - b = 0 :=
    congrArg (fun t : (LinearMap.ker f.linear) →ₗ[R] X.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

omit [IsNoetherianRing R] [IsScalarTower R K ℝ] [IsScalarTower R K ℂ] in
theorem linear_surjective_of_epi {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.linear := by
  have hc : cokernelArrow f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition, comp_zero]
  have hcl : (cokernelArrow f).linear = 0 := congrArg RationalizedCoefficientMixedHodgeMorphism.linear hc
  intro y
  have hq : (LinearMap.range f.linear).mkQ y = 0 :=
    congrArg (fun t : Y.carrier →ₗ[R] (Y.carrier ⧸ LinearMap.range f.linear) => t y) hcl
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp hq

/-- The lift required to exhibit a mono as the kernel of its actual cokernel. -/
def normalMonoLiftData {X Y Z : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) [Mono f]
    (g : Z ⟶ Y) (hzero : g ≫ cokernelArrow f = 0) :
    { l : Z ⟶ X // l ≫ f = g } := by
  have hi := linear_injective_of_mono f
  have hr : ∀ x, g.linear x ∈ LinearMap.range f.linear := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp
    exact congrArg (fun t : Z ⟶ cokernelObject f => t.linear x) hzero
  let l : Z.carrier →ₗ[R] X.carrier :=
    LinearMap.codRestrictOfInjective g.linear f.linear hi hr
  have hfac : f.linear.comp l = g.linear :=
    LinearMap.codRestrictOfInjective_comp _ _ _ _
  refine ⟨{linear := l, weight_preserves := ?_, hodge_preserves := ?_}, ?_⟩
  · intro n
    rintro y ⟨x,hx,rfl⟩
    have hfc := congrArg (fun t => t.baseChange K) hfac
    rw [LinearMap.baseChange_comp] at hfc
    have heq : f.linear.baseChange K (l.baseChange K x)=g.linear.baseChange K x :=
      congrArg (fun t => t x) hfc
    obtain ⟨a,ha,hfa⟩ := f.fieldMorphism.lift_weight_step n ⟨l.baseChange K x,heq⟩
      (g.weight_preserves n ⟨x,hx,rfl⟩)
    have hic := Coefficient.baseChange_injective (K:=K) f.linear hi
    have hla : l.baseChange K x=a := hic (heq.trans hfa.symm)
    rw [hla]
    exact ha
  · intro p
    rintro y ⟨x, hx, rfl⟩
    have hfc := congrArg (fun t => (t.baseChange K).baseChange ℂ) hfac
    simp only [LinearMap.baseChange_comp] at hfc
    have heq : (f.linear.baseChange K).baseChange ℂ ((l.baseChange K).baseChange ℂ x) = (g.linear.baseChange K).baseChange ℂ x :=
      congrArg (fun t => t x) hfc
    obtain ⟨a, ha, hfa⟩ := f.fieldMorphism.lift_hodge_step p ⟨(l.baseChange K).baseChange ℂ x, heq⟩
      (g.hodge_preserves p ⟨x, hx, rfl⟩)
    have hic : Function.Injective ((f.linear.baseChange K).baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap (f.linear.baseChange K)
        (Coefficient.baseChange_injective (K:=K) f.linear hi)
    have hla : (l.baseChange K).baseChange ℂ x = a := hic (heq.trans hfa.symm)
    rw [hla]
    exact ha
  · exact RationalizedCoefficientMixedHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalMonoOfMono {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) [Mono f] : NormalMono f where
  Z := cokernelObject f
  g := cokernelArrow f
  w := cokernelArrow_condition f
  isLimit := KernelFork.IsLimit.ofι f (cokernelArrow_condition f)
    (fun g h => (normalMonoLiftData f g h).val)
    (fun g h => (normalMonoLiftData f g h).property)
    (fun g h _ hm => (cancel_mono f).mp (hm.trans (normalMonoLiftData f g h).property.symm))

instance : IsNormalMonoCategory ((RationalizedMixedHodgeCat.{u} R K e)) where
  normalMonoOfMono f := ⟨normalMonoOfMono f⟩

/-- The descent required to exhibit an epi as the cokernel of its actual kernel. -/
def normalEpiDescData {X Y Z : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) [Epi f]
    (g : X ⟶ Z) (hzero : kernelArrow f ≫ g = 0) :
    { l : Y ⟶ Z // f ≫ l = g } := by
  have hs := linear_surjective_of_epi f
  have hk : LinearMap.ker f.linear ≤ LinearMap.ker g.linear := by
    intro x hx
    exact congrArg (fun t : kernelObject f ⟶ Z => t.linear ⟨x,hx⟩) hzero
  let e := f.linear.quotKerEquivOfSurjective hs
  let ql : (X.carrier ⧸ LinearMap.ker f.linear) →ₗ[R] Z.carrier :=
    (LinearMap.ker f.linear).liftQ g.linear hk
  let l : Y.carrier →ₗ[R] Z.carrier := ql.comp e.symm.toLinearMap
  have hfac : l.comp f.linear = g.linear := by
    apply LinearMap.ext
    intro x
    have heq : e.symm (f.linear x) = Submodule.Quotient.mk x := by
      apply e.injective
      simp [e]
    change ql (e.symm (f.linear x)) = g.linear x
    rw [heq]
    rfl
  refine ⟨{linear := l, weight_preserves := ?_, hodge_preserves := ?_}, ?_⟩
  · intro n
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨a0,ha0⟩ := LinearMap.baseChange_surjective K hs x
    obtain ⟨a,ha,hfa⟩ := f.fieldMorphism.lift_weight_step n ⟨a0,ha0⟩ hx
    have hfc := congrArg (fun t => t.baseChange K) hfac
    rw [LinearMap.baseChange_comp] at hfc
    rw [← hfa]
    change ((l.baseChange K).comp (f.linear.baseChange K)) a∈Z.hodge.weight.step n
    rw [hfc]
    exact g.weight_preserves n ⟨a,ha,rfl⟩
  · intro p
    rintro y ⟨x, hx, rfl⟩
    have hsc : Function.Surjective ((f.linear.baseChange K).baseChange ℂ) :=
      LinearMap.baseChange_surjective ℂ (LinearMap.baseChange_surjective K hs)
    obtain ⟨a0, ha0⟩ := hsc x
    obtain ⟨a, ha, hfa⟩ := f.fieldMorphism.lift_hodge_step p ⟨a0, ha0⟩ hx
    have hfc := congrArg (fun t => (t.baseChange K).baseChange ℂ) hfac
    simp only [LinearMap.baseChange_comp] at hfc
    rw [← hfa]
    change (((l.baseChange K).baseChange ℂ).comp ((f.linear.baseChange K).baseChange ℂ)) a ∈ Z.hodge.fieldHodge.hodge.step p
    rw [hfc]
    exact g.hodge_preserves p ⟨a, ha, rfl⟩
  · exact RationalizedCoefficientMixedHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalEpiOfEpi {X Y : (RationalizedMixedHodgeCat.{u} R K e)} (f : X ⟶ Y) [Epi f] : NormalEpi f where
  W := kernelObject f
  g := kernelArrow f
  w := kernelArrow_condition f
  isColimit := CokernelCofork.IsColimit.ofπ f (kernelArrow_condition f)
    (fun g h => (normalEpiDescData f g h).val)
    (fun g h => (normalEpiDescData f g h).property)
    (fun g h _ hm => (cancel_epi f).mp (hm.trans (normalEpiDescData f g h).property.symm))

instance : IsNormalEpiCategory ((RationalizedMixedHodgeCat.{u} R K e)) where
  normalEpiOfEpi f := ⟨normalEpiOfEpi f⟩


instance : Abelian (RationalizedMixedHodgeCat.{u} R K e) where

end RationalizedMixedHodgeCat
end CodexAIGC.MixedHodge
