import CodexAIGCHodgeCategories
import CodexAIGCPureUniversal
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! The category of finite-dimensional rational pure Hodge structures of one
fixed weight is Abelian. The proof constructs actual rational products,
kernels, and cokernels, proves their universal properties, and uses derived
Hodge strictness to prove that every mono and every epi is normal. This is the
rational fixed-weight subtarget of Corollary 2.5, not its general-R version. -/

noncomputable section
universe u

namespace CodexAIGC.MixedHodge

open CategoryTheory CategoryTheory.Limits

namespace PureHodgeMorphism

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  {k : ℤ} {H : PureHodgeStructure V k} {H' : PureHodgeStructure V' k}

instance : Zero (PureHodgeMorphism H H') where
  zero := { linear := 0, preserves := by intro p; simp }

instance : Add (PureHodgeMorphism H H') where
  add f g := {
    linear := f.linear + g.linear
    preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_add, LinearMap.add_apply]
      exact (H'.hodge.step p).add_mem (f.preserves_step p hx) (g.preserves_step p hx)
  }

instance : Neg (PureHodgeMorphism H H') where
  neg f := {
    linear := -f.linear
    preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_neg, LinearMap.neg_apply]
      exact (H'.hodge.step p).neg_mem (f.preserves_step p hx)
  }

instance : Sub (PureHodgeMorphism H H') where
  sub f g := {
    linear := f.linear - g.linear
    preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      rw [LinearMap.baseChange_sub, LinearMap.sub_apply]
      exact (H'.hodge.step p).sub_mem (f.preserves_step p hx) (g.preserves_step p hx)
  }

instance : SMul ℕ (PureHodgeMorphism H H') where
  smul n f := {
    linear := n • f.linear
    preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      have heq : (n • f.linear).baseChange ℂ = n • f.linear.baseChange ℂ :=
        map_nsmul (LinearMap.baseChangeHom ℚ ℂ V V') n f.linear
      rw [heq]
      exact (H'.hodge.step p).nsmul_mem (f.preserves_step p hx) n
  }

instance : SMul ℤ (PureHodgeMorphism H H') where
  smul n f := {
    linear := n • f.linear
    preserves := by
      intro p
      rintro y ⟨x, hx, rfl⟩
      have heq : (n • f.linear).baseChange ℂ = n • f.linear.baseChange ℂ :=
        map_zsmul (LinearMap.baseChangeHom ℚ ℂ V V') n f.linear
      rw [heq]
      exact (H'.hodge.step p).toAddSubgroup.zsmul_mem (f.preserves_step p hx) n
  }

instance : AddCommGroup (PureHodgeMorphism H H') :=
  Function.Injective.addCommGroup PureHodgeMorphism.linear
    (fun _ _ h => linear_ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem linear_zero : (0 : PureHodgeMorphism H H').linear = 0 := rfl
@[simp] theorem linear_add (f g : PureHodgeMorphism H H') :
    (f + g).linear = f.linear + g.linear := rfl

end PureHodgeMorphism

namespace PureHodgeCat

variable {k : ℤ}

instance : Preadditive (PureHodgeCat.{u} k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (PureHodgeMorphism X.hodge Y.hodge))
  add_comp := by
    intro X Y Z f g h
    apply PureHodgeMorphism.linear_ext
    ext x
    exact h.linear.map_add (f.linear x) (g.linear x)
  comp_add := by
    intro X Y Z f g h
    apply PureHodgeMorphism.linear_ext
    ext x
    rfl

def kernelObject {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) : PureHodgeCat.{u} k where
  carrier := ModuleCat.of ℚ (LinearMap.ker f.linear)
  hodge := f.kernel

def kernelArrow {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  f.kernelInclusion

theorem kernelArrow_condition {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) :
    kernelArrow f ≫ f = 0 := by
  apply PureHodgeMorphism.linear_ext
  exact f.kernelInclusion_comp_linear

def kernelFork {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelArrow f) (kernelArrow_condition f)

def kernelForkIsLimit {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) :
    IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelArrow f) (kernelArrow_condition f)
    (fun g h => f.kernelLift g (congrArg PureHodgeMorphism.linear h))
    (fun g h => f.kernelLift_factorization g (congrArg PureHodgeMorphism.linear h))
    (fun g h m hm => f.kernelLift_unique g (congrArg PureHodgeMorphism.linear h) m hm)

instance : HasKernels (PureHodgeCat.{u} k) where
  has_limit f := ⟨⟨⟨kernelFork f, kernelForkIsLimit f⟩⟩⟩

def cokernelObject {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) : PureHodgeCat.{u} k where
  carrier := ModuleCat.of ℚ (Y.carrier ⧸ LinearMap.range f.linear)
  hodge := f.cokernel

def cokernelArrow {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  f.cokernelProjection

theorem cokernelArrow_condition {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) :
    f ≫ cokernelArrow f = 0 := by
  apply PureHodgeMorphism.linear_ext
  exact f.cokernelProjection_comp_linear

def cokernelCofork {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelArrow f) (cokernelArrow_condition f)

def cokernelCoforkIsColimit {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelArrow f) (cokernelArrow_condition f)
    (fun g h => f.cokernelDesc g (congrArg PureHodgeMorphism.linear h))
    (fun g h => f.cokernelDesc_factorization g (congrArg PureHodgeMorphism.linear h))
    (fun g h m hm => f.cokernelDesc_unique g (congrArg PureHodgeMorphism.linear h) m hm)

instance : HasCokernels (PureHodgeCat.{u} k) where
  has_colimit f := ⟨⟨⟨cokernelCofork f, cokernelCoforkIsColimit f⟩⟩⟩

theorem zeroCarrier_subsingleton : Subsingleton (Complexification.Carrier PUnit.{u+1}) := by
  have hzero : ∀ x : Complexification.Carrier PUnit.{u+1}, x = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul z v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy => simp [hx, hy]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

def zeroObject (k : ℤ) : PureHodgeCat.{u} k := by
  letI := zeroCarrier_subsingleton.{u}
  have hbot : (⊥ : Submodule ℂ (Complexification.Carrier PUnit.{u+1})) = ⊤ := by
    ext x
    simp [Subsingleton.elim x 0]
  exact {
    carrier := ModuleCat.of ℚ PUnit.{u+1}
    hodge := {
      hodge := {
        step := fun _ => ⊥
        antitone := fun _ _ _ => le_rfl
        bounded := ⟨0, 0, hbot, rfl⟩
      }
      opposed := by
        intro p
        change IsCompl (⊥ : Submodule ℂ (Complexification.Carrier PUnit.{u+1}))
          (Complexification.conjSubmodule ⊥)
        rw [Complexification.conjSubmodule_bot]
        simpa only [← hbot] using
          (isCompl_bot_top : IsCompl (⊥ : Submodule ℂ (Complexification.Carrier PUnit.{u+1})) ⊤)
    }
  }

instance (k : ℤ) : Subsingleton (zeroObject.{u} k).carrier :=
  inferInstanceAs (Subsingleton PUnit.{u+1})

def zeroObjectIsZero (k : ℤ) : IsZero (zeroObject.{u} k) where
  unique_to Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply PureHodgeMorphism.linear_ext
      ext x
      change f.linear x = 0
      rw [Subsingleton.elim x 0, map_zero]
  }⟩
  unique_from Y := ⟨{
    default := 0
    uniq := by
      intro f
      apply PureHodgeMorphism.linear_ext
      ext x
      exact Subsingleton.elim _ _
  }⟩

instance : HasZeroObject (PureHodgeCat.{u} k) := (zeroObjectIsZero k).hasZeroObject

theorem submoduleProd_isCompl {R A B : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (P P' : Submodule R A) (Q Q' : Submodule R B)
    (hP : IsCompl P P') (hQ : IsCompl Q Q') :
    IsCompl (P.prod Q) (P'.prod Q') := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    exact Prod.ext (Submodule.disjoint_def.mp hP.disjoint x.1 hx.1 hx'.1)
      (Submodule.disjoint_def.mp hQ.disjoint x.2 hx.2 hx'.2)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx1 : x.1 ∈ P ⊔ P' := by rw [hP.sup_eq_top]; trivial
    have hx2 : x.2 ∈ Q ⊔ Q' := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hx1
    obtain ⟨b, hb, d, hd, hbd⟩ := Submodule.mem_sup.mp hx2
    exact Submodule.mem_sup.mpr ⟨(a,b), ⟨ha,hb⟩, (c,d), ⟨hc,hd⟩, Prod.ext hac hbd⟩

theorem isCompl_comap_equiv {R A B : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (P Q : Submodule R B) (h : IsCompl P Q) :
    IsCompl (P.comap e.toLinearMap) (Q.comap e.toLinearMap) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    apply e.injective
    simpa using Submodule.disjoint_def.mp h.disjoint (e x) hx hx'
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx : e x ∈ P ⊔ Q := by rw [h.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    apply Submodule.mem_sup.mpr
    refine ⟨e.symm a, ?_, e.symm b, ?_, ?_⟩
    · simpa using ha
    · simpa using hb
    · apply e.injective
      simpa using hab

abbrev productComplexEquiv (X Y : PureHodgeCat.{u} k) :
    Complexification.Carrier (X.carrier × Y.carrier) ≃ₗ[ℂ]
      Complexification.Carrier X.carrier × Complexification.Carrier Y.carrier :=
  TensorProduct.prodRight ℚ ℂ ℂ X.carrier Y.carrier

theorem productComplexEquiv_conj (X Y : PureHodgeCat.{u} k)
    (x : Complexification.Carrier (X.carrier × Y.carrier)) :
    productComplexEquiv X Y (Complexification.conj x) =
      (Complexification.conj (productComplexEquiv X Y x).1,
        Complexification.conj (productComplexEquiv X Y x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

def productFiltration (X Y : PureHodgeCat.{u} k) :
    DecreasingFiltration ℂ (Complexification.Carrier (X.carrier × Y.carrier)) where
  step p := ((X.hodge.hodge.step p).prod (Y.hodge.hodge.step p)).comap
    (productComplexEquiv X Y).toLinearMap
  antitone := by
    intro i j hij x hx
    exact ⟨X.hodge.hodge.antitone hij hx.1, Y.hodge.hodge.antitone hij hx.2⟩
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := X.hodge.hodge.bounded
    obtain ⟨c, d, hc, hd⟩ := Y.hodge.hodge.bounded
    have hXa : X.hodge.hodge.step (min a c) = ⊤ := top_unique (by
      rw [← ha]; exact X.hodge.hodge.antitone (min_le_left _ _))
    have hYc : Y.hodge.hodge.step (min a c) = ⊤ := top_unique (by
      rw [← hc]; exact Y.hodge.hodge.antitone (min_le_right _ _))
    have hXb : X.hodge.hodge.step (max b d) = ⊥ := bot_unique (by
      rw [← hb]; exact X.hodge.hodge.antitone (le_max_left _ _))
    have hYd : Y.hodge.hodge.step (max b d) = ⊥ := bot_unique (by
      rw [← hd]; exact Y.hodge.hodge.antitone (le_max_right _ _))
    refine ⟨min a c, max b d, ?_, ?_⟩
    · simp [hXa, hYc]
    · rw [hXb, hYd, Submodule.prod_bot, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr (productComplexEquiv X Y).injective

theorem productFiltration_conj_step (X Y : PureHodgeCat.{u} k) (p : ℤ) :
    Complexification.conjSubmodule ((productFiltration X Y).step p) =
      ((Complexification.conjSubmodule (X.hodge.hodge.step p)).prod
        (Complexification.conjSubmodule (Y.hodge.hodge.step p))).comap
        (productComplexEquiv X Y).toLinearMap := by
  ext x
  simp only [Complexification.mem_conjSubmodule, productFiltration,
    Submodule.mem_comap, Submodule.mem_prod, productComplexEquiv_conj,
    LinearEquiv.coe_coe]

def productObject (X Y : PureHodgeCat.{u} k) : PureHodgeCat.{u} k where
  carrier := ModuleCat.of ℚ (X.carrier × Y.carrier)
  hodge := {
    hodge := productFiltration X Y
    opposed := by
      intro p
      rw [productFiltration_conj_step]
      exact isCompl_comap_equiv (productComplexEquiv X Y) _ _
        (submoduleProd_isCompl _ _ _ _ (X.hodge.opposed p) (Y.hodge.opposed p))
  }

theorem productComplexEquiv_fst (X Y : PureHodgeCat.{u} k)
    (x : Complexification.Carrier (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).1 = (LinearMap.fst ℚ X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

theorem productComplexEquiv_snd (X Y : PureHodgeCat.{u} k)
    (x : Complexification.Carrier (X.carrier × Y.carrier)) :
    (productComplexEquiv X Y x).2 = (LinearMap.snd ℚ X.carrier Y.carrier).baseChange ℂ x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

def productFst (X Y : PureHodgeCat.{u} k) : productObject X Y ⟶ X where
  linear := LinearMap.fst ℚ X.carrier Y.carrier
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_fst X Y x) ▸ hx.1

def productSnd (X Y : PureHodgeCat.{u} k) : productObject X Y ⟶ Y where
  linear := LinearMap.snd ℚ X.carrier Y.carrier
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact (productComplexEquiv_snd X Y x) ▸ hx.2

theorem productComplexEquiv_prod {Z X Y : PureHodgeCat.{u} k}
    (f : Z ⟶ X) (g : Z ⟶ Y) (x : Complexification.Carrier Z.carrier) :
    productComplexEquiv X Y ((f.linear.prod g.linear).baseChange ℂ x) =
      (f.linear.baseChange ℂ x, g.linear.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => apply Prod.ext <;> simp [hx, hy]

def productLift {Z X Y : PureHodgeCat.{u} k} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ productObject X Y where
  linear := f.linear.prod g.linear
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    change productComplexEquiv X Y ((f.linear.prod g.linear).baseChange ℂ x) ∈
      (X.hodge.hodge.step p).prod (Y.hodge.hodge.step p)
    rw [productComplexEquiv_prod]
    exact ⟨f.preserves_step p hx, g.preserves_step p hx⟩

def productFan (X Y : PureHodgeCat.{u} k) : BinaryFan X Y :=
  BinaryFan.mk (productFst X Y) (productSnd X Y)

def productFanIsLimit (X Y : PureHodgeCat.{u} k) : IsLimit (productFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g => productLift f g)
    (fun _ _ => by apply PureHodgeMorphism.linear_ext; rfl)
    (fun _ _ => by apply PureHodgeMorphism.linear_ext; rfl)
    (fun {Z} f g m hfst hsnd => by
      apply PureHodgeMorphism.linear_ext
      ext x
      exact Prod.ext
        (congrArg (fun t : Z ⟶ X => t.linear x) hfst)
        (congrArg (fun t : Z ⟶ Y => t.linear x) hsnd))

instance (X Y : PureHodgeCat.{u} k) : HasBinaryProduct X Y :=
  ⟨⟨⟨productFan X Y, productFanIsLimit X Y⟩⟩⟩

instance : HasBinaryProducts (PureHodgeCat.{u} k) :=
  hasBinaryProducts_of_hasLimit_pair _

instance : HasFiniteProducts (PureHodgeCat.{u} k) :=
  hasFiniteProducts_of_has_binary_and_terminal

theorem linear_injective_of_mono {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.linear := by
  have hk : kernelArrow f = 0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition, zero_comp]
  have hkl : (kernelArrow f).linear = 0 := congrArg PureHodgeMorphism.linear hk
  intro a b hab
  have hsub : a - b ∈ LinearMap.ker f.linear := by
    change f.linear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have heq : a - b = 0 :=
    congrArg (fun t : (LinearMap.ker f.linear) →ₗ[ℚ] X.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

theorem linear_surjective_of_epi {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.linear := by
  have hc : cokernelArrow f = 0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition, comp_zero]
  have hcl : (cokernelArrow f).linear = 0 := congrArg PureHodgeMorphism.linear hc
  intro y
  have hq : (LinearMap.range f.linear).mkQ y = 0 :=
    congrArg (fun t : Y.carrier →ₗ[ℚ] (Y.carrier ⧸ LinearMap.range f.linear) => t y) hcl
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp hq

/-- The lift required to exhibit a mono as the kernel of its actual cokernel. -/
def normalMonoLiftData {X Y Z : PureHodgeCat.{u} k} (f : X ⟶ Y) [Mono f]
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
  refine ⟨{linear := l, preserves := ?_}, ?_⟩
  · intro p
    rintro y ⟨x, hx, rfl⟩
    have hfc := congrArg (fun t => t.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at hfc
    have heq : f.linear.baseChange ℂ (l.baseChange ℂ x) = g.linear.baseChange ℂ x :=
      congrArg (fun t => t x) hfc
    obtain ⟨a, ha, hfa⟩ := f.lift_hodge_step p ⟨l.baseChange ℂ x, heq⟩
      (g.preserves_step p hx)
    have hic : Function.Injective (f.linear.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap f.linear hi
    have hla : l.baseChange ℂ x = a := hic (heq.trans hfa.symm)
    rw [hla]
    exact ha
  · exact PureHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalMonoOfMono {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) [Mono f] : NormalMono f where
  Z := cokernelObject f
  g := cokernelArrow f
  w := cokernelArrow_condition f
  isLimit := KernelFork.IsLimit.ofι f (cokernelArrow_condition f)
    (fun g h => (normalMonoLiftData f g h).val)
    (fun g h => (normalMonoLiftData f g h).property)
    (fun g h _ hm => (cancel_mono f).mp (hm.trans (normalMonoLiftData f g h).property.symm))

instance : IsNormalMonoCategory (PureHodgeCat.{u} k) where
  normalMonoOfMono f := ⟨normalMonoOfMono f⟩

/-- The descent required to exhibit an epi as the cokernel of its actual kernel. -/
def normalEpiDescData {X Y Z : PureHodgeCat.{u} k} (f : X ⟶ Y) [Epi f]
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
  refine ⟨{linear := l, preserves := ?_}, ?_⟩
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
    exact g.preserves_step p ha
  · exact PureHodgeMorphism.linear_ext hfac

@[implicit_reducible]
def normalEpiOfEpi {X Y : PureHodgeCat.{u} k} (f : X ⟶ Y) [Epi f] : NormalEpi f where
  W := kernelObject f
  g := kernelArrow f
  w := kernelArrow_condition f
  isColimit := CokernelCofork.IsColimit.ofπ f (kernelArrow_condition f)
    (fun g h => (normalEpiDescData f g h).val)
    (fun g h => (normalEpiDescData f g h).property)
    (fun g h _ hm => (cancel_epi f).mp (hm.trans (normalEpiDescData f g h).property.symm))

instance : IsNormalEpiCategory (PureHodgeCat.{u} k) where
  normalEpiOfEpi f := ⟨normalEpiOfEpi f⟩

instance : Abelian (PureHodgeCat.{u} k) where

end PureHodgeCat

end CodexAIGC.MixedHodge
