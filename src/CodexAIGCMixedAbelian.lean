import CodexAIGCHodgeCategories
import CodexAIGCMixedUniversal
import CodexAIGCMixedSubquotients
import CodexAIGCMixedProducts
import CodexAIGCIsomorphisms
import CodexAIGCPureAbelian
import CodexAIGCPureToMixed

/-! The category of finite-dimensional rational mixed Hodge structures is Abelian.
The proof uses actual rational products, kernels, and cokernels with their
induced filtrations and derived graded purity. Normality follows from the
proved strictness of mixed Hodge morphisms for both weight and Hodge filtrations. -/

noncomputable section
universe u

namespace CodexAIGC.MixedHodge

open CategoryTheory CategoryTheory.Limits

namespace MixedHodgeMorphism

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'}

instance : Zero (MixedHodgeMorphism H H') where
  zero := { linear := 0, weight_preserves := by intro n; simp, hodge_preserves := by intro p; simp }

instance : Add (MixedHodgeMorphism H H') where
  add f g := {
    linear := f.linear + g.linear
    weight_preserves := by
      intro n
      rintro y ⟨x, hx, rfl⟩
      exact (H'.weight.step n).add_mem (f.weight_preserves n ⟨x, hx, rfl⟩) (g.weight_preserves n ⟨x, hx, rfl⟩)
    hodge_preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_add, LinearMap.add_apply]
      exact (H'.hodge.step p).add_mem (f.hodge_preserves p ⟨x, hx, rfl⟩) (g.hodge_preserves p ⟨x, hx, rfl⟩)
  }

instance : Neg (MixedHodgeMorphism H H') where
  neg f := {
    linear := -f.linear
    weight_preserves := by
      intro n
      rintro y ⟨x, hx, rfl⟩
      exact (H'.weight.step n).neg_mem (f.weight_preserves n ⟨x, hx, rfl⟩)
    hodge_preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_neg, LinearMap.neg_apply]
      exact (H'.hodge.step p).neg_mem (f.hodge_preserves p ⟨x, hx, rfl⟩)
  }

instance : Sub (MixedHodgeMorphism H H') where
  sub f g := {
    linear := f.linear - g.linear
    weight_preserves := by
      intro n
      rintro y ⟨x, hx, rfl⟩
      exact (H'.weight.step n).sub_mem (f.weight_preserves n ⟨x, hx, rfl⟩) (g.weight_preserves n ⟨x, hx, rfl⟩)
    hodge_preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_sub, LinearMap.sub_apply]
      exact (H'.hodge.step p).sub_mem (f.hodge_preserves p ⟨x, hx, rfl⟩) (g.hodge_preserves p ⟨x, hx, rfl⟩)
  }

instance : SMul ℕ (MixedHodgeMorphism H H') where
  smul n f := {
    linear := n • f.linear
    weight_preserves := by
      intro j
      rintro y ⟨x, hx, rfl⟩
      exact (H'.weight.step j).nsmul_mem (f.weight_preserves j ⟨x, hx, rfl⟩) n
    hodge_preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      have heq : (n • f.linear).baseChange ℂ = n • f.linear.baseChange ℂ :=
        map_nsmul (LinearMap.baseChangeHom ℚ ℂ V V') n f.linear
      rw [heq]
      exact (H'.hodge.step p).nsmul_mem (f.hodge_preserves p ⟨x, hx, rfl⟩) n
  }

instance : SMul ℤ (MixedHodgeMorphism H H') where
  smul n f := {
    linear := n • f.linear
    weight_preserves := by
      intro j
      rintro y ⟨x, hx, rfl⟩
      exact (H'.weight.step j).toAddSubgroup.zsmul_mem (f.weight_preserves j ⟨x, hx, rfl⟩) n
    hodge_preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      have heq : (n • f.linear).baseChange ℂ = n • f.linear.baseChange ℂ :=
        map_zsmul (LinearMap.baseChangeHom ℚ ℂ V V') n f.linear
      rw [heq]
      exact (H'.hodge.step p).toAddSubgroup.zsmul_mem (f.hodge_preserves p ⟨x, hx, rfl⟩) n
  }

instance : AddCommGroup (MixedHodgeMorphism H H') :=
  Function.Injective.addCommGroup MixedHodgeMorphism.linear
    (fun _ _ h => linear_ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem linear_zero : (0 : MixedHodgeMorphism H H').linear = 0 := rfl
@[simp] theorem linear_add (f g : MixedHodgeMorphism H H') :
    (f + g).linear = f.linear + g.linear := rfl

end MixedHodgeMorphism

namespace MixedHodgeCat


instance : Preadditive (MixedHodgeCat.{u}) where
  homGroup X Y := inferInstanceAs (AddCommGroup (MixedHodgeMorphism X.hodge Y.hodge))
  add_comp := by
    intro X Y Z f g h
    apply MixedHodgeMorphism.linear_ext
    ext x
    exact h.linear.map_add (f.linear x) (g.linear x)
  comp_add := by
    intro X Y Z f g h
    apply MixedHodgeMorphism.linear_ext
    ext x
    rfl

def kernelObject {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (LinearMap.ker f.linear)
  hodge := f.kernel

def kernelArrow {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  f.kernelInclusion

theorem kernelArrow_condition {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    kernelArrow f ≫ f = 0 := by
  apply MixedHodgeMorphism.linear_ext
  ext x
  exact x.property

def kernelFork {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelArrow f) (kernelArrow_condition f)

def kernelForkIsLimit {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelArrow f) (kernelArrow_condition f)
    (fun g h => f.kernelLift g (congrArg MixedHodgeMorphism.linear h))
    (fun g h => f.kernelLift_factorization g (congrArg MixedHodgeMorphism.linear h))
    (fun g h m hm => f.kernelLift_unique g (congrArg MixedHodgeMorphism.linear h) m hm)

instance : HasKernels (MixedHodgeCat.{u}) where
  has_limit f := ⟨⟨⟨kernelFork f, kernelForkIsLimit f⟩⟩⟩

def cokernelObject {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (Y.carrier ⧸ LinearMap.range f.linear)
  hodge := f.cokernel

def cokernelArrow {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  f.cokernelProjection

theorem cokernelArrow_condition {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    f ≫ cokernelArrow f = 0 := by
  apply MixedHodgeMorphism.linear_ext
  ext x
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x, rfl⟩

def cokernelCofork {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelArrow f) (cokernelArrow_condition f)

def cokernelCoforkIsColimit {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelArrow f) (cokernelArrow_condition f)
    (fun g h => f.cokernelDesc g (congrArg MixedHodgeMorphism.linear h))
    (fun g h => f.cokernelDesc_factorization g (congrArg MixedHodgeMorphism.linear h))
    (fun g h m hm => f.cokernelDesc_unique g (congrArg MixedHodgeMorphism.linear h) m hm)

instance : HasCokernels (MixedHodgeCat.{u}) where
  has_colimit f := ⟨⟨⟨cokernelCofork f, cokernelCoforkIsColimit f⟩⟩⟩

def zeroObject : MixedHodgeCat.{u} where
  carrier := (PureHodgeCat.zeroObject 0).carrier
  hodge := (PureHodgeCat.zeroObject 0).hodge.toMixed

instance : Subsingleton (zeroObject.{u}).carrier :=
  inferInstanceAs (Subsingleton PUnit.{u+1})

def zeroObjectIsZero : IsZero (zeroObject.{u}) where
  unique_to Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply MixedHodgeMorphism.linear_ext
      ext x
      change f.linear x = 0
      rw [Subsingleton.elim x 0, map_zero]
  }⟩
  unique_from Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply MixedHodgeMorphism.linear_ext
      ext x
      exact Subsingleton.elim _ _
  }⟩

instance : HasZeroObject (MixedHodgeCat.{u}) := (zeroObjectIsZero).hasZeroObject


def productComplexEquiv (X Y : MixedHodgeCat.{u}) :
    Complexification.Carrier (X.carrier × Y.carrier) ≃ₗ[ℂ]
      (Complexification.Carrier X.carrier × Complexification.Carrier Y.carrier) :=
  TensorProduct.prodRight ℚ ℂ ℂ X.carrier Y.carrier

def productObject (X Y : MixedHodgeCat.{u}) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (X.carrier × Y.carrier)
  hodge := X.hodge.prod Y.hodge

theorem productComplexEquiv_fst (X Y : MixedHodgeCat.{u})
    (x : Complexification.Carrier (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).1 = (LinearMap.fst ℚ X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

theorem productComplexEquiv_snd (X Y : MixedHodgeCat.{u})
    (x : Complexification.Carrier (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).2 = (LinearMap.snd ℚ X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

def productFst (X Y : MixedHodgeCat.{u}) : productObject X Y ⟶ X where
  linear := LinearMap.fst ℚ X.carrier Y.carrier
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact hx.1
  hodge_preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_fst X Y x) ▸ hx.1

def productSnd (X Y : MixedHodgeCat.{u}) : productObject X Y ⟶ Y where
  linear := LinearMap.snd ℚ X.carrier Y.carrier
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact hx.2
  hodge_preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_snd X Y x) ▸ hx.2

theorem productComplexEquiv_prod {Z X Y : MixedHodgeCat.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) (x : Complexification.Carrier Z.carrier) :
    productComplexEquiv X Y ((f.linear.prod g.linear).baseChange ℂ x) =
      (f.linear.baseChange ℂ x, g.linear.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => apply Prod.ext <;> simp [hx, hy]

def productLift {Z X Y : MixedHodgeCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ productObject X Y where
  linear := f.linear.prod g.linear
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact ⟨f.weight_preserves n ⟨x, hx, rfl⟩, g.weight_preserves n ⟨x, hx, rfl⟩⟩
  hodge_preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    change productComplexEquiv X Y ((f.linear.prod g.linear).baseChange ℂ x) ∈
      (X.hodge.hodge.step p).prod (Y.hodge.hodge.step p)
    rw [productComplexEquiv_prod]
    exact ⟨f.hodge_preserves p ⟨x, hx, rfl⟩, g.hodge_preserves p ⟨x, hx, rfl⟩⟩

def productFan (X Y : MixedHodgeCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (productFst X Y) (productSnd X Y)

def productFanIsLimit (X Y : MixedHodgeCat.{u}) : IsLimit (productFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g => productLift f g)
    (fun _ _ => by apply MixedHodgeMorphism.linear_ext; rfl)
    (fun _ _ => by apply MixedHodgeMorphism.linear_ext; rfl)
    (fun {Z} f g m hfst hsnd => by
      apply MixedHodgeMorphism.linear_ext
      ext x
      exact Prod.ext
        (congrArg (fun t : Z ⟶ X => t.linear x) hfst)
        (congrArg (fun t : Z ⟶ Y => t.linear x) hsnd))

instance (X Y : MixedHodgeCat.{u}) : HasBinaryProduct X Y :=
  ⟨⟨⟨productFan X Y, productFanIsLimit X Y⟩⟩⟩

instance : HasBinaryProducts (MixedHodgeCat.{u}) :=
  hasBinaryProducts_of_hasLimit_pair _

instance : HasFiniteProducts (MixedHodgeCat.{u}) :=
  hasFiniteProducts_of_has_binary_and_terminal

theorem linear_injective_of_mono {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.linear := by
  have hk : kernelArrow f = 0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition, zero_comp]
  have hkl : (kernelArrow f).linear = 0 := congrArg MixedHodgeMorphism.linear hk
  intro a b hab
  have hsub : a - b ∈ LinearMap.ker f.linear := by
    change f.linear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have heq : a - b = 0 :=
    congrArg (fun t : (LinearMap.ker f.linear) →ₗ[ℚ] X.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

theorem linear_surjective_of_epi {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.linear := by
  have hc : cokernelArrow f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition, comp_zero]
  have hcl : (cokernelArrow f).linear = 0 := congrArg MixedHodgeMorphism.linear hc
  intro y
  have hq : (LinearMap.range f.linear).mkQ y = 0 :=
    congrArg (fun t : Y.carrier →ₗ[ℚ] (Y.carrier ⧸ LinearMap.range f.linear) => t y) hcl
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp hq

/-- The lift required to exhibit a mono as the kernel of its actual cokernel. -/
def normalMonoLiftData {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) [Mono f]
    (g : Z ⟶ Y) (hzero : g ≫ cokernelArrow f = 0) :
    { l : Z ⟶ X // l ≫ f = g } := by
  have hi := linear_injective_of_mono f
  have hr : ∀ x, g.linear x ∈ LinearMap.range f.linear := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp
    exact congrArg (fun t : Z ⟶ cokernelObject f => t.linear x) hzero
  let l : Z.carrier →ₗ[ℚ] X.carrier :=
    LinearMap.codRestrictOfInjective g.linear f.linear hi hr
  have hfac : f.linear.comp l = g.linear :=
    LinearMap.codRestrictOfInjective_comp _ _ _ _
  refine ⟨{linear := l, weight_preserves := ?_, hodge_preserves := ?_}, ?_⟩
  · intro n
    rintro y ⟨x, hx, rfl⟩
    have heq : f.linear (l x) = g.linear x := congrArg (fun t => t x) hfac
    obtain ⟨a, ha, hfa⟩ := f.lift_weight_step n ⟨l x, heq⟩
      (g.weight_preserves n ⟨x, hx, rfl⟩)
    have hla : l x = a := hi (heq.trans hfa.symm)
    rw [hla]
    exact ha
  · intro p
    rintro y ⟨x, hx, rfl⟩
    have hfc := congrArg (fun t => t.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at hfc
    have heq : f.linear.baseChange ℂ (l.baseChange ℂ x) = g.linear.baseChange ℂ x :=
      congrArg (fun t => t x) hfc
    obtain ⟨a, ha, hfa⟩ := f.lift_hodge_step p ⟨l.baseChange ℂ x, heq⟩
      (g.hodge_preserves p ⟨x, hx, rfl⟩)
    have hic : Function.Injective (f.linear.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap f.linear hi
    have hla : l.baseChange ℂ x = a := hic (heq.trans hfa.symm)
    rw [hla]
    exact ha
  · exact MixedHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalMonoOfMono {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) [Mono f] : NormalMono f where
  Z := cokernelObject f
  g := cokernelArrow f
  w := cokernelArrow_condition f
  isLimit := KernelFork.IsLimit.ofι f (cokernelArrow_condition f)
    (fun g h => (normalMonoLiftData f g h).val)
    (fun g h => (normalMonoLiftData f g h).property)
    (fun g h _ hm => (cancel_mono f).mp (hm.trans (normalMonoLiftData f g h).property.symm))

instance : IsNormalMonoCategory (MixedHodgeCat.{u}) where
  normalMonoOfMono f := ⟨normalMonoOfMono f⟩

/-- The descent required to exhibit an epi as the cokernel of its actual kernel. -/
def normalEpiDescData {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) [Epi f]
    (g : X ⟶ Z) (hzero : kernelArrow f ≫ g = 0) :
    { l : Y ⟶ Z // f ≫ l = g } := by
  have hs := linear_surjective_of_epi f
  have hk : LinearMap.ker f.linear ≤ LinearMap.ker g.linear := by
    intro x hx
    exact congrArg (fun t : kernelObject f ⟶ Z => t.linear ⟨x,hx⟩) hzero
  let e := f.linear.quotKerEquivOfSurjective hs
  let ql : (X.carrier ⧸ LinearMap.ker f.linear) →ₗ[ℚ] Z.carrier :=
    (LinearMap.ker f.linear).liftQ g.linear hk
  let l : Y.carrier →ₗ[ℚ] Z.carrier := ql.comp e.symm.toLinearMap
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
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨a0, ha0⟩ := hs x
    obtain ⟨a, ha, hfa⟩ := f.lift_weight_step n ⟨a0, ha0⟩ hx
    rw [← hfa]
    change (l.comp f.linear) a ∈ Z.hodge.weight.step n
    rw [hfac]
    exact g.weight_preserves n ⟨a, ha, rfl⟩
  · intro p
    rintro y ⟨x, hx, rfl⟩
    have hsc : Function.Surjective (f.linear.baseChange ℂ) :=
      LinearMap.lTensor_surjective ℂ hs
    obtain ⟨a0, ha0⟩ := hsc x
    obtain ⟨a, ha, hfa⟩ := f.lift_hodge_step p ⟨a0, ha0⟩ hx
    have hfc := congrArg (fun t => t.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at hfc
    rw [← hfa]
    change ((l.baseChange ℂ).comp (f.linear.baseChange ℂ)) a ∈ Z.hodge.hodge.step p
    rw [hfc]
    exact g.hodge_preserves p ⟨a, ha, rfl⟩
  · exact MixedHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalEpiOfEpi {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) [Epi f] : NormalEpi f where
  W := kernelObject f
  g := kernelArrow f
  w := kernelArrow_condition f
  isColimit := CokernelCofork.IsColimit.ofπ f (kernelArrow_condition f)
    (fun g h => (normalEpiDescData f g h).val)
    (fun g h => (normalEpiDescData f g h).property)
    (fun g h _ hm => (cancel_epi f).mp (hm.trans (normalEpiDescData f g h).property.symm))

instance : IsNormalEpiCategory (MixedHodgeCat.{u}) where
  normalEpiOfEpi f := ⟨normalEpiOfEpi f⟩


instance : Abelian MixedHodgeCat.{u} where

end MixedHodgeCat
end CodexAIGC.MixedHodge
