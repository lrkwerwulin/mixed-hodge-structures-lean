import CodexAIGCFieldHodgeCategories
import CodexAIGCFieldMixedUniversal
import CodexAIGCFieldMixedProducts
import CodexAIGCMixedAbelian
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

open CategoryTheory CategoryTheory.Limits

namespace FieldMixedHodgeMorphism

variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

instance : Zero (FieldMixedHodgeMorphism H H') where
  zero := { linear := 0, weight_preserves := by intro n; simp, hodge_preserves := by intro p; simp }

instance : Add (FieldMixedHodgeMorphism H H') where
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

instance : Neg (FieldMixedHodgeMorphism H H') where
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

instance : Sub (FieldMixedHodgeMorphism H H') where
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

instance : SMul ℕ (FieldMixedHodgeMorphism H H') where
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
        map_nsmul (LinearMap.baseChangeHom K ℂ V V') n f.linear
      rw [heq]
      exact (H'.hodge.step p).nsmul_mem (f.hodge_preserves p ⟨x, hx, rfl⟩) n
  }

instance : SMul ℤ (FieldMixedHodgeMorphism H H') where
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
        map_zsmul (LinearMap.baseChangeHom K ℂ V V') n f.linear
      rw [heq]
      exact (H'.hodge.step p).toAddSubgroup.zsmul_mem (f.hodge_preserves p ⟨x, hx, rfl⟩) n
  }

instance : AddCommGroup (FieldMixedHodgeMorphism H H') :=
  Function.Injective.addCommGroup FieldMixedHodgeMorphism.linear
    (fun _ _ h => linear_ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem linear_zero : (0 : FieldMixedHodgeMorphism H H').linear = 0 := rfl
@[simp] theorem linear_add (f g : FieldMixedHodgeMorphism H H') :
    (f + g).linear = f.linear + g.linear := rfl

end FieldMixedHodgeMorphism

namespace FieldMixedHodgeCat


instance : Preadditive ((FieldMixedHodgeCat.{u} K)) where
  homGroup X Y := inferInstanceAs (AddCommGroup (FieldMixedHodgeMorphism X.hodge Y.hodge))
  add_comp := by
    intro X Y Z f g h
    apply FieldMixedHodgeMorphism.linear_ext
    ext x
    exact h.linear.map_add (f.linear x) (g.linear x)
  comp_add := by
    intro X Y Z f g h
    apply FieldMixedHodgeMorphism.linear_ext
    ext x
    rfl

def kernelObject {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) : (FieldMixedHodgeCat.{u} K) where
  carrier := ModuleCat.of K (LinearMap.ker f.linear)
  hodge := f.kernel

def kernelArrow {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  f.kernelInclusion

theorem kernelArrow_condition {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) :
    kernelArrow f ≫ f = 0 := by
  apply FieldMixedHodgeMorphism.linear_ext
  ext x
  exact x.property

def kernelFork {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelArrow f) (kernelArrow_condition f)

def kernelForkIsLimit {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelArrow f) (kernelArrow_condition f)
    (fun g h => f.kernelLift g (congrArg FieldMixedHodgeMorphism.linear h))
    (fun g h => f.kernelLift_factorization g (congrArg FieldMixedHodgeMorphism.linear h))
    (fun g h m hm => f.kernelLift_unique g (congrArg FieldMixedHodgeMorphism.linear h) m hm)

instance : HasKernels ((FieldMixedHodgeCat.{u} K)) where
  has_limit f := ⟨⟨⟨kernelFork f, kernelForkIsLimit f⟩⟩⟩

def cokernelObject {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) : (FieldMixedHodgeCat.{u} K) where
  carrier := ModuleCat.of K (Y.carrier ⧸ LinearMap.range f.linear)
  hodge := f.cokernel

def cokernelArrow {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  f.cokernelProjection

theorem cokernelArrow_condition {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) :
    f ≫ cokernelArrow f = 0 := by
  apply FieldMixedHodgeMorphism.linear_ext
  ext x
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x, rfl⟩

def cokernelCofork {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelArrow f) (cokernelArrow_condition f)

def cokernelCoforkIsColimit {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelArrow f) (cokernelArrow_condition f)
    (fun g h => f.cokernelDesc g (congrArg FieldMixedHodgeMorphism.linear h))
    (fun g h => f.cokernelDesc_factorization g (congrArg FieldMixedHodgeMorphism.linear h))
    (fun g h m hm => f.cokernelDesc_unique g (congrArg FieldMixedHodgeMorphism.linear h) m hm)

instance : HasCokernels ((FieldMixedHodgeCat.{u} K)) where
  has_colimit f := ⟨⟨⟨cokernelCofork f, cokernelCoforkIsColimit f⟩⟩⟩

omit [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] in
theorem fieldTensorSubsingleton {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [Subsingleton B] : Subsingleton (A ⊗[K] B) := by
  have hzero : ∀ x : A ⊗[K] B, x = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul z v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy => simp [hx, hy]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

def zeroObject : (FieldMixedHodgeCat.{u} K) := by
  letI := fieldTensorSubsingleton (K:=K) (A:=ℂ) (B:=PUnit.{u+1})
  have hbot : (⊥ : Submodule ℂ (FieldComplexification.Carrier (K:=K) PUnit.{u+1})) = ⊤ :=
    Subsingleton.elim _ _
  exact {
    carrier := ModuleCat.of K PUnit.{u+1}
    hodge := {
      weight := {
        step := fun _ => ⊥
        monotone := fun _ _ _ => le_rfl
        bounded := ⟨0,0,rfl,Subsingleton.elim _ _⟩ }
      hodge := {
        step := fun _ => ⊥
        antitone := fun _ _ _ => le_rfl
        bounded := ⟨0,0,hbot,rfl⟩ }
      graded_pure := by
        intro n
        apply FieldPureHodgeStructure.isRealPure_of_isFieldPure
        intro p
        letI := fieldTensorSubsingleton (K:=K) (A:=ℂ)
          (B:=GradedQuotient (⊥ : Submodule K PUnit.{u+1}) ⊥)
        have h : IsCompl (⊥ : Submodule ℂ
          (FieldComplexification.Carrier (K:=K)
            (GradedQuotient (⊥ : Submodule K PUnit.{u+1}) ⊥))) ⊤ := isCompl_bot_top
        convert h using 1 <;> exact Subsingleton.elim _ _
    }
  }
instance : Subsingleton (zeroObject.{u} (K:=K)).carrier :=
  inferInstanceAs (Subsingleton PUnit.{u+1})

def zeroObjectIsZero : IsZero (zeroObject.{u} (K:=K)) where
  unique_to Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply FieldMixedHodgeMorphism.linear_ext
      ext x
      change f.linear x = 0
      rw [Subsingleton.elim x 0, map_zero]
  }⟩
  unique_from Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply FieldMixedHodgeMorphism.linear_ext
      ext x
      exact Subsingleton.elim _ _
  }⟩

instance : HasZeroObject ((FieldMixedHodgeCat.{u} K)) := (zeroObjectIsZero (K:=K)).hasZeroObject


def productComplexEquiv (X Y : (FieldMixedHodgeCat.{u} K)) :
    FieldComplexification.Carrier (K:=K) (X.carrier × Y.carrier) ≃ₗ[ℂ]
      (FieldComplexification.Carrier (K:=K) X.carrier × FieldComplexification.Carrier (K:=K) Y.carrier) :=
  TensorProduct.prodRight K ℂ ℂ X.carrier Y.carrier

def productObject (X Y : (FieldMixedHodgeCat.{u} K)) : (FieldMixedHodgeCat.{u} K) where
  carrier := ModuleCat.of K (X.carrier × Y.carrier)
  hodge := X.hodge.prod Y.hodge

theorem productComplexEquiv_fst (X Y : (FieldMixedHodgeCat.{u} K))
    (x : FieldComplexification.Carrier (K:=K) (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).1 = (LinearMap.fst K X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

theorem productComplexEquiv_snd (X Y : (FieldMixedHodgeCat.{u} K))
    (x : FieldComplexification.Carrier (K:=K) (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).2 = (LinearMap.snd K X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

def productFst (X Y : (FieldMixedHodgeCat.{u} K)) : productObject X Y ⟶ X where
  linear := LinearMap.fst K X.carrier Y.carrier
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact hx.1
  hodge_preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_fst X Y x) ▸ hx.1

def productSnd (X Y : (FieldMixedHodgeCat.{u} K)) : productObject X Y ⟶ Y where
  linear := LinearMap.snd K X.carrier Y.carrier
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact hx.2
  hodge_preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_snd X Y x) ▸ hx.2

theorem productComplexEquiv_prod {Z X Y : (FieldMixedHodgeCat.{u} K)}
    (f : Z ⟶ X) (g : Z ⟶ Y) (x : FieldComplexification.Carrier (K:=K) Z.carrier) :
    productComplexEquiv X Y ((f.linear.prod g.linear).baseChange ℂ x) =
      (f.linear.baseChange ℂ x, g.linear.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => apply Prod.ext <;> simp [hx, hy]

def productLift {Z X Y : (FieldMixedHodgeCat.{u} K)} (f : Z ⟶ X) (g : Z ⟶ Y) :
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

def productFan (X Y : (FieldMixedHodgeCat.{u} K)) : BinaryFan X Y :=
  BinaryFan.mk (productFst X Y) (productSnd X Y)

def productFanIsLimit (X Y : (FieldMixedHodgeCat.{u} K)) : IsLimit (productFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g => productLift f g)
    (fun _ _ => by apply FieldMixedHodgeMorphism.linear_ext; rfl)
    (fun _ _ => by apply FieldMixedHodgeMorphism.linear_ext; rfl)
    (fun {Z} f g m hfst hsnd => by
      apply FieldMixedHodgeMorphism.linear_ext
      ext x
      exact Prod.ext
        (congrArg (fun t : Z ⟶ X => t.linear x) hfst)
        (congrArg (fun t : Z ⟶ Y => t.linear x) hsnd))

instance (X Y : (FieldMixedHodgeCat.{u} K)) : HasBinaryProduct X Y :=
  ⟨⟨⟨productFan X Y, productFanIsLimit X Y⟩⟩⟩

instance : HasBinaryProducts ((FieldMixedHodgeCat.{u} K)) :=
  hasBinaryProducts_of_hasLimit_pair _

instance : HasFiniteProducts ((FieldMixedHodgeCat.{u} K)) :=
  hasFiniteProducts_of_has_binary_and_terminal

theorem linear_injective_of_mono {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.linear := by
  have hk : kernelArrow f = 0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition, zero_comp]
  have hkl : (kernelArrow f).linear = 0 := congrArg FieldMixedHodgeMorphism.linear hk
  intro a b hab
  have hsub : a - b ∈ LinearMap.ker f.linear := by
    change f.linear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have heq : a - b = 0 :=
    congrArg (fun t : (LinearMap.ker f.linear) →ₗ[K] X.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

theorem linear_surjective_of_epi {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.linear := by
  have hc : cokernelArrow f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition, comp_zero]
  have hcl : (cokernelArrow f).linear = 0 := congrArg FieldMixedHodgeMorphism.linear hc
  intro y
  have hq : (LinearMap.range f.linear).mkQ y = 0 :=
    congrArg (fun t : Y.carrier →ₗ[K] (Y.carrier ⧸ LinearMap.range f.linear) => t y) hcl
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp hq

/-- The lift required to exhibit a mono as the kernel of its actual cokernel. -/
def normalMonoLiftData {X Y Z : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) [Mono f]
    (g : Z ⟶ Y) (hzero : g ≫ cokernelArrow f = 0) :
    { l : Z ⟶ X // l ≫ f = g } := by
  have hi := linear_injective_of_mono f
  have hr : ∀ x, g.linear x ∈ LinearMap.range f.linear := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp
    exact congrArg (fun t : Z ⟶ cokernelObject f => t.linear x) hzero
  let l : Z.carrier →ₗ[K] X.carrier :=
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
  · exact FieldMixedHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalMonoOfMono {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) [Mono f] : NormalMono f where
  Z := cokernelObject f
  g := cokernelArrow f
  w := cokernelArrow_condition f
  isLimit := KernelFork.IsLimit.ofι f (cokernelArrow_condition f)
    (fun g h => (normalMonoLiftData f g h).val)
    (fun g h => (normalMonoLiftData f g h).property)
    (fun g h _ hm => (cancel_mono f).mp (hm.trans (normalMonoLiftData f g h).property.symm))

instance : IsNormalMonoCategory ((FieldMixedHodgeCat.{u} K)) where
  normalMonoOfMono f := ⟨normalMonoOfMono f⟩

/-- The descent required to exhibit an epi as the cokernel of its actual kernel. -/
def normalEpiDescData {X Y Z : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) [Epi f]
    (g : X ⟶ Z) (hzero : kernelArrow f ≫ g = 0) :
    { l : Y ⟶ Z // f ≫ l = g } := by
  have hs := linear_surjective_of_epi f
  have hk : LinearMap.ker f.linear ≤ LinearMap.ker g.linear := by
    intro x hx
    exact congrArg (fun t : kernelObject f ⟶ Z => t.linear ⟨x,hx⟩) hzero
  let e := f.linear.quotKerEquivOfSurjective hs
  let ql : (X.carrier ⧸ LinearMap.ker f.linear) →ₗ[K] Z.carrier :=
    (LinearMap.ker f.linear).liftQ g.linear hk
  let l : Y.carrier →ₗ[K] Z.carrier := ql.comp e.symm.toLinearMap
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
  · exact FieldMixedHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalEpiOfEpi {X Y : (FieldMixedHodgeCat.{u} K)} (f : X ⟶ Y) [Epi f] : NormalEpi f where
  W := kernelObject f
  g := kernelArrow f
  w := kernelArrow_condition f
  isColimit := CokernelCofork.IsColimit.ofπ f (kernelArrow_condition f)
    (fun g h => (normalEpiDescData f g h).val)
    (fun g h => (normalEpiDescData f g h).property)
    (fun g h _ hm => (cancel_epi f).mp (hm.trans (normalEpiDescData f g h).property.symm))

instance : IsNormalEpiCategory ((FieldMixedHodgeCat.{u} K)) where
  normalEpiOfEpi f := ⟨normalEpiOfEpi f⟩


instance : Abelian (FieldMixedHodgeCat.{u} K) where

end FieldMixedHodgeCat
end CodexAIGC.MixedHodge
