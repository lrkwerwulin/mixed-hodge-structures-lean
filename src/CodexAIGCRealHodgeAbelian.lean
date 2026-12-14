import CodexAIGCRealHodgeProducts

noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits

namespace RealHodgeMorphism
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  {H : RealHodgeStructure V} {G : RealHodgeStructure U}
theorem strict_component (f : RealHodgeMorphism H G) (i : ℤ × ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ) (H.component i) (G.component i) :=
  splitFamily_strict_component H.component G.component H.internal G.internal
    (f.linear.baseChange ℂ) f.preserves i

theorem lift_component (f : RealHodgeMorphism H G) (i : ℤ × ℤ)
    {y : Carrier U} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hi : y ∈ G.component i) :
    ∃ x,x∈H.component i ∧ f.linear.baseChange ℂ x=y :=
  (f.strict_component i).lift hy hi
end RealHodgeMorphism

namespace RealHodgeCat
def kernelObject {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (LinearMap.ker f.linear)
  hodge := f.kernel

def kernelArrow {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  f.kernelInclusion

theorem kernelArrow_condition {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) :
    kernelArrow f ≫ f = 0 := by
  apply RealHodgeMorphism.linear_ext
  ext x
  exact x.property

def kernelFork {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelArrow f) (kernelArrow_condition f)

def kernelForkIsLimit {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelArrow f) (kernelArrow_condition f)
    (fun g h => f.kernelLift g (congrArg RealHodgeMorphism.linear h))
    (fun g h => f.kernelLift_factorization g (congrArg RealHodgeMorphism.linear h))
    (fun g h m hm => f.kernelLift_unique g (congrArg RealHodgeMorphism.linear h) m hm)

instance : HasKernels (RealHodgeCat.{u}) where
  has_limit f := ⟨⟨⟨kernelFork f, kernelForkIsLimit f⟩⟩⟩

def cokernelObject {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (Y.carrier ⧸ LinearMap.range f.linear)
  hodge := f.cokernel

def cokernelArrow {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  f.cokernelProjection

theorem cokernelArrow_condition {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) :
    f ≫ cokernelArrow f = 0 := by
  apply RealHodgeMorphism.linear_ext
  ext x
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x,rfl⟩

def cokernelCofork {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelArrow f) (cokernelArrow_condition f)

def cokernelCoforkIsColimit {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelArrow f) (cokernelArrow_condition f)
    (fun g h => f.cokernelDesc g (congrArg RealHodgeMorphism.linear h))
    (fun g h => f.cokernelDesc_factorization g (congrArg RealHodgeMorphism.linear h))
    (fun g h m hm => f.cokernelDesc_unique g (congrArg RealHodgeMorphism.linear h) m hm)

instance : HasCokernels (RealHodgeCat.{u}) where
  has_colimit f := ⟨⟨⟨cokernelCofork f, cokernelCoforkIsColimit f⟩⟩⟩

theorem zeroCarrier_subsingleton : Subsingleton (RealComplexification.Carrier PUnit.{u+1}) := by
  have hzero : ∀ x : RealComplexification.Carrier PUnit.{u+1},x=0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul z v => rw [Subsingleton.elim v 0,TensorProduct.tmul_zero]
    | add x y hx hy => simp [hx,hy]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

def zeroObject : RealHodgeCat.{u} := by
  letI := zeroCarrier_subsingleton.{u}
  refine {
    carrier := ModuleCat.of ℝ PUnit.{u+1}
    hodge := {
      component := fun _ => ⊥
      internal := ?_
      conjugate := by intro p q; simp } }
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · simp [iSupIndep_def]
  · ext x; simp [Subsingleton.elim x 0]
instance : Subsingleton zeroObject.{u}.carrier := inferInstanceAs (Subsingleton PUnit.{u+1})
def zeroObjectIsZero : IsZero zeroObject.{u} where
  unique_to Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply RealHodgeMorphism.linear_ext
      ext x
      change f.linear x=0
      rw [Subsingleton.elim x 0,map_zero] }⟩
  unique_from Y := ⟨{
    default := 0
    uniq := by intro f; apply RealHodgeMorphism.linear_ext; ext x; exact Subsingleton.elim _ _ }⟩
instance : HasZeroObject RealHodgeCat.{u} := zeroObjectIsZero.hasZeroObject
instance : HasFiniteProducts RealHodgeCat.{u} := hasFiniteProducts_of_has_binary_and_terminal

theorem linear_injective_of_mono {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.linear := by
  have hk : kernelArrow f = 0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition, zero_comp]
  have hkl : (kernelArrow f).linear = 0 := congrArg RealHodgeMorphism.linear hk
  intro a b hab
  have hsub : a - b ∈ LinearMap.ker f.linear := by
    change f.linear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have heq : a - b = 0 :=
    congrArg (fun t : (LinearMap.ker f.linear) →ₗ[ℝ] X.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

theorem linear_surjective_of_epi {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.linear := by
  have hc : cokernelArrow f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition, comp_zero]
  have hcl : (cokernelArrow f).linear = 0 := congrArg RealHodgeMorphism.linear hc
  intro y
  have hq : (LinearMap.range f.linear).mkQ y = 0 :=
    congrArg (fun t : Y.carrier →ₗ[ℝ] (Y.carrier ⧸ LinearMap.range f.linear) => t y) hcl
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp hq

/-- The lift required to exhibit a mono as the kernel of its actual cokernel. -/
def normalMonoLiftData {X Y Z : RealHodgeCat.{u}} (f : X ⟶ Y) [Mono f]
    (g : Z ⟶ Y) (hzero : g ≫ cokernelArrow f = 0) :
    { l : Z ⟶ X // l ≫ f = g } := by
  have hi := linear_injective_of_mono f
  have hr : ∀ x, g.linear x ∈ LinearMap.range f.linear := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp
    exact congrArg (fun t : Z ⟶ cokernelObject f => t.linear x) hzero
  let l : Z.carrier →ₗ[ℝ] X.carrier :=
    LinearMap.codRestrictOfInjective g.linear f.linear hi hr
  have hfac : f.linear.comp l = g.linear :=
    LinearMap.codRestrictOfInjective_comp _ _ _ _
  refine ⟨{linear := l, preserves := ?_}, ?_⟩
  · intro i
    rintro y ⟨x, hx, rfl⟩
    have hfc := congrArg (fun t => t.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at hfc
    have heq : f.linear.baseChange ℂ (l.baseChange ℂ x) = g.linear.baseChange ℂ x :=
      congrArg (fun t => t x) hfc
    obtain ⟨a, ha, hfa⟩ := f.lift_component i ⟨l.baseChange ℂ x, heq⟩
      (g.preserves i ⟨x,hx,rfl⟩)
    have hic : Function.Injective (f.linear.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap f.linear hi
    have hla : l.baseChange ℂ x = a := hic (heq.trans hfa.symm)
    rw [hla]
    exact ha
  · exact RealHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalMonoOfMono {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) [Mono f] : NormalMono f where
  Z := cokernelObject f
  g := cokernelArrow f
  w := cokernelArrow_condition f
  isLimit := KernelFork.IsLimit.ofι f (cokernelArrow_condition f)
    (fun g h => (normalMonoLiftData f g h).val)
    (fun g h => (normalMonoLiftData f g h).property)
    (fun g h _ hm => (cancel_mono f).mp (hm.trans (normalMonoLiftData f g h).property.symm))

instance : IsNormalMonoCategory (RealHodgeCat.{u}) where
  normalMonoOfMono f := ⟨normalMonoOfMono f⟩

/-- The descent required to exhibit an epi as the cokernel of its actual kernel. -/
def normalEpiDescData {X Y Z : RealHodgeCat.{u}} (f : X ⟶ Y) [Epi f]
    (g : X ⟶ Z) (hzero : kernelArrow f ≫ g = 0) :
    { l : Y ⟶ Z // f ≫ l = g } := by
  have hs := linear_surjective_of_epi f
  have hk : LinearMap.ker f.linear ≤ LinearMap.ker g.linear := by
    intro x hx
    exact congrArg (fun t : kernelObject f ⟶ Z => t.linear ⟨x,hx⟩) hzero
  let e := f.linear.quotKerEquivOfSurjective hs
  let ql : (X.carrier ⧸ LinearMap.ker f.linear) →ₗ[ℝ] Z.carrier :=
    (LinearMap.ker f.linear).liftQ g.linear hk
  let l : Y.carrier →ₗ[ℝ] Z.carrier := ql.comp e.symm.toLinearMap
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
    have hsc : Function.Surjective (f.linear.baseChange ℂ) :=
      LinearMap.lTensor_surjective ℂ hs
    obtain ⟨a0, ha0⟩ := hsc x
    obtain ⟨a, ha, hfa⟩ := f.lift_component i ⟨a0, ha0⟩ hx
    have hfc := congrArg (fun t => t.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at hfc
    rw [← hfa]
    change ((l.baseChange ℂ).comp (f.linear.baseChange ℂ)) a ∈ Z.hodge.component i
    rw [hfc]
    exact g.preserves i ⟨a,ha,rfl⟩
  · exact RealHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalEpiOfEpi {X Y : RealHodgeCat.{u}} (f : X ⟶ Y) [Epi f] : NormalEpi f where
  W := kernelObject f
  g := kernelArrow f
  w := kernelArrow_condition f
  isColimit := CokernelCofork.IsColimit.ofπ f (kernelArrow_condition f)
    (fun g h => (normalEpiDescData f g h).val)
    (fun g h => (normalEpiDescData f g h).property)
    (fun g h _ hm => (cancel_epi f).mp (hm.trans (normalEpiDescData f g h).property.symm))

instance : IsNormalEpiCategory (RealHodgeCat.{u}) where
  normalEpiOfEpi f := ⟨normalEpiOfEpi f⟩

instance : Abelian (RealHodgeCat.{u}) where


end RealHodgeCat
end CodexAIGC.MixedHodge