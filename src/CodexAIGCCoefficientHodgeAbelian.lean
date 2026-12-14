import CodexAIGCCoefficientHodgeProducts

/-! Actual Abelian category of finite Hodge modules over a Noetherian coefficient
ring faithfully mapping into the reals. Scalar extension is proved flat; no
torsion-free condition is imposed. No claim is made for finite modules over an
arbitrary non-Noetherian subring: closure under kernels requires justification. -/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits
variable {R : Type*} [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ] [IsNoetherianRing R]
namespace CoefficientHodgeCat
def kernelObject {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) : (CoefficientHodgeCat.{u} R) where
  carrier := ModuleCat.of R (LinearMap.ker f.linear)
  hodge := f.kernel

def kernelArrow {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  f.kernelInclusion

theorem kernelArrow_condition {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) :
    kernelArrow f ≫ f = 0 := by
  apply CoefficientHodgeMorphism.linear_ext
  ext x
  exact x.property

def kernelFork {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelArrow f) (kernelArrow_condition f)

def kernelForkIsLimit {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelArrow f) (kernelArrow_condition f)
    (fun g h => f.kernelLift g (congrArg CoefficientHodgeMorphism.linear h))
    (fun g h => f.kernelLift_factorization g (congrArg CoefficientHodgeMorphism.linear h))
    (fun g h m hm => f.kernelLift_unique g (congrArg CoefficientHodgeMorphism.linear h) m hm)

instance : HasKernels ((CoefficientHodgeCat.{u} R)) where
  has_limit f := ⟨⟨⟨kernelFork f, kernelForkIsLimit f⟩⟩⟩

def cokernelObject {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) : (CoefficientHodgeCat.{u} R) where
  carrier := ModuleCat.of R (Y.carrier ⧸ LinearMap.range f.linear)
  hodge := f.cokernel

def cokernelArrow {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  f.cokernelProjection

omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem cokernelArrow_condition {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) :
    f ≫ cokernelArrow f = 0 := by
  apply CoefficientHodgeMorphism.linear_ext
  ext x
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x,rfl⟩

def cokernelCofork {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelArrow f) (cokernelArrow_condition f)

def cokernelCoforkIsColimit {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelArrow f) (cokernelArrow_condition f)
    (fun g h => f.cokernelDesc g (congrArg CoefficientHodgeMorphism.linear h))
    (fun g h => f.cokernelDesc_factorization g (congrArg CoefficientHodgeMorphism.linear h))
    (fun g h m hm => f.cokernelDesc_unique g (congrArg CoefficientHodgeMorphism.linear h) m hm)

instance : HasCokernels ((CoefficientHodgeCat.{u} R)) where
  has_colimit f := ⟨⟨⟨cokernelCofork f, cokernelCoforkIsColimit f⟩⟩⟩

def zeroObject : CoefficientHodgeCat.{u} R where
  carrier := ModuleCat.of R PUnit.{u+1}
  hodge := { realHodge := RealHodgeStructure.concentratedZero (CoefficientRealification.Carrier R PUnit.{u+1}) }
instance : Subsingleton (zeroObject.{u} (R:=R)).carrier := inferInstanceAs (Subsingleton PUnit.{u+1})
def zeroObjectIsZero : IsZero (zeroObject.{u} (R:=R)) where
  unique_to Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply CoefficientHodgeMorphism.linear_ext
      ext x
      change f.linear x=0
      rw [Subsingleton.elim x 0,map_zero] }⟩
  unique_from Y := ⟨{
    default := 0
    uniq := by intro f; apply CoefficientHodgeMorphism.linear_ext; ext x; exact Subsingleton.elim _ _ }⟩
instance : HasZeroObject (CoefficientHodgeCat.{u} R) := zeroObjectIsZero.hasZeroObject
instance : HasFiniteProducts (CoefficientHodgeCat.{u} R) := hasFiniteProducts_of_has_binary_and_terminal

theorem linear_injective_of_mono {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.linear := by
  have hk : kernelArrow f = 0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition, zero_comp]
  have hkl : (kernelArrow f).linear = 0 := congrArg CoefficientHodgeMorphism.linear hk
  intro a b hab
  have hsub : a - b ∈ LinearMap.ker f.linear := by
    change f.linear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have heq : a - b = 0 :=
    congrArg (fun t : (LinearMap.ker f.linear) →ₗ[R] X.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

omit [FaithfulSMul R ℝ] [IsNoetherianRing R] in
theorem linear_surjective_of_epi {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.linear := by
  have hc : cokernelArrow f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition, comp_zero]
  have hcl : (cokernelArrow f).linear = 0 := congrArg CoefficientHodgeMorphism.linear hc
  intro y
  have hq : (LinearMap.range f.linear).mkQ y = 0 :=
    congrArg (fun t : Y.carrier →ₗ[R] (Y.carrier ⧸ LinearMap.range f.linear) => t y) hcl
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp hq

/-- The lift required to exhibit a mono as the kernel of its actual cokernel. -/
def normalMonoLiftData {X Y Z : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) [Mono f]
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
  refine ⟨{linear := l, preserves := ?_}, ?_⟩
  · intro i
    rintro y ⟨x, hx, rfl⟩
    have hfc := congrArg (fun t => (t.baseChange ℝ).baseChange ℂ) hfac
    simp only [LinearMap.baseChange_comp] at hfc
    have heq : (f.linear.baseChange ℝ).baseChange ℂ ((l.baseChange ℝ).baseChange ℂ x) = (g.linear.baseChange ℝ).baseChange ℂ x :=
      congrArg (fun t => t x) hfc
    obtain ⟨a, ha, hfa⟩ := f.realify.lift_component i ⟨(l.baseChange ℝ).baseChange ℂ x, heq⟩
      (g.preserves i ⟨x,hx,rfl⟩)
    have hic : Function.Injective ((f.linear.baseChange ℝ).baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap (f.linear.baseChange ℝ)
        (Coefficient.baseChange_injective f.linear hi)
    have hla : (l.baseChange ℝ).baseChange ℂ x = a := hic (heq.trans hfa.symm)
    rw [hla]
    exact ha
  · exact CoefficientHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalMonoOfMono {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) [Mono f] : NormalMono f where
  Z := cokernelObject f
  g := cokernelArrow f
  w := cokernelArrow_condition f
  isLimit := KernelFork.IsLimit.ofι f (cokernelArrow_condition f)
    (fun g h => (normalMonoLiftData f g h).val)
    (fun g h => (normalMonoLiftData f g h).property)
    (fun g h _ hm => (cancel_mono f).mp (hm.trans (normalMonoLiftData f g h).property.symm))

instance : IsNormalMonoCategory ((CoefficientHodgeCat.{u} R)) where
  normalMonoOfMono f := ⟨normalMonoOfMono f⟩

/-- The descent required to exhibit an epi as the cokernel of its actual kernel. -/
def normalEpiDescData {X Y Z : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) [Epi f]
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
  refine ⟨{linear := l, preserves := ?_}, ?_⟩
  · intro i
    rintro y ⟨x, hx, rfl⟩
    have hsc : Function.Surjective ((f.linear.baseChange ℝ).baseChange ℂ) :=
      LinearMap.baseChange_surjective ℂ (LinearMap.baseChange_surjective ℝ hs)
    obtain ⟨a0, ha0⟩ := hsc x
    obtain ⟨a, ha, hfa⟩ := f.realify.lift_component i ⟨a0, ha0⟩ hx
    have hfc := congrArg (fun t => (t.baseChange ℝ).baseChange ℂ) hfac
    simp only [LinearMap.baseChange_comp] at hfc
    rw [← hfa]
    change (((l.baseChange ℝ).baseChange ℂ).comp ((f.linear.baseChange ℝ).baseChange ℂ)) a ∈ Z.hodge.realHodge.component i
    rw [hfc]
    exact g.preserves i ⟨a,ha,rfl⟩
  · exact CoefficientHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalEpiOfEpi {X Y : (CoefficientHodgeCat.{u} R)} (f : X ⟶ Y) [Epi f] : NormalEpi f where
  W := kernelObject f
  g := kernelArrow f
  w := kernelArrow_condition f
  isColimit := CokernelCofork.IsColimit.ofπ f (kernelArrow_condition f)
    (fun g h => (normalEpiDescData f g h).val)
    (fun g h => (normalEpiDescData f g h).property)
    (fun g h _ hm => (cancel_epi f).mp (hm.trans (normalEpiDescData f g h).property.symm))

instance : IsNormalEpiCategory ((CoefficientHodgeCat.{u} R)) where
  normalEpiOfEpi f := ⟨normalEpiOfEpi f⟩

instance : Abelian ((CoefficientHodgeCat.{u} R)) where


end CoefficientHodgeCat
end CodexAIGC.MixedHodge