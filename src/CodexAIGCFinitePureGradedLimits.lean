import CodexAIGCFinitePureGradedCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat
open CategoryTheory CategoryTheory.Limits

instance : Preadditive FinitePureGradedCat.{u} where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ k, X.piece k ⟶ Y.piece k))
  add_comp := by
    intro X Y Z f g h
    funext k
    apply PureHodgeMorphism.linear_ext
    ext x
    exact (h k).linear.map_add ((f k).linear x) ((g k).linear x)
  comp_add := by
    intro X Y Z f g h
    funext k
    apply PureHodgeMorphism.linear_ext
    ext x
    rfl

def kernelObject {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : FinitePureGradedCat.{u} where
  piece k := PureHodgeCat.kernelObject (f k)
  support := X.support
  outside_zero k hk := by
    letI := X.outside_zero k hk
    change Subsingleton (LinearMap.ker (f k).linear)
    infer_instance

def cokernelObject {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : FinitePureGradedCat.{u} where
  piece k := PureHodgeCat.cokernelObject (f k)
  support := Y.support
  outside_zero k hk := by
    letI := Y.outside_zero k hk
    change Subsingleton ((Y.piece k).carrier ⧸ LinearMap.range (f k).linear)
    infer_instance

def kernelArrow {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  fun k => PureHodgeCat.kernelArrow (f k)

theorem kernelArrow_condition {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) :
    kernelArrow f ≫ f = 0 := by funext k; exact PureHodgeCat.kernelArrow_condition (f k)

def kernelFork {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (kernelArrow f) (kernelArrow_condition f)

def kernelForkIsLimit {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : IsLimit (kernelFork f) :=
  KernelFork.IsLimit.ofι (kernelArrow f) (kernelArrow_condition f)
    (fun g h k => (f k).kernelLift (g k) (congrArg PureHodgeMorphism.linear (congrFun h k)))
    (by
      intro Z g h
      funext k
      exact (f k).kernelLift_factorization (g k) (congrArg PureHodgeMorphism.linear (congrFun h k)))
    (by
      intro Z g h m hm
      funext k
      exact (f k).kernelLift_unique (g k) (congrArg PureHodgeMorphism.linear (congrFun h k))
        (m k) (congrFun hm k))

instance : HasKernels FinitePureGradedCat.{u} where
  has_limit f := ⟨⟨⟨kernelFork f,kernelForkIsLimit f⟩⟩⟩

def cokernelArrow {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  fun k => PureHodgeCat.cokernelArrow (f k)

theorem cokernelArrow_condition {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) :
    f ≫ cokernelArrow f = 0 := by funext k; exact PureHodgeCat.cokernelArrow_condition (f k)

def cokernelCofork {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelArrow f) (cokernelArrow_condition f)

def cokernelCoforkIsColimit {X Y : FinitePureGradedCat.{u}} (f : X ⟶ Y) :
    IsColimit (cokernelCofork f) :=
  CokernelCofork.IsColimit.ofπ (cokernelArrow f) (cokernelArrow_condition f)
    (fun g h k => (f k).cokernelDesc (g k) (congrArg PureHodgeMorphism.linear (congrFun h k)))
    (by
      intro Z g h
      funext k
      exact (f k).cokernelDesc_factorization (g k) (congrArg PureHodgeMorphism.linear (congrFun h k)))
    (by
      intro Z g h m hm
      funext k
      exact (f k).cokernelDesc_unique (g k) (congrArg PureHodgeMorphism.linear (congrFun h k))
        (m k) (congrFun hm k))

instance : HasCokernels FinitePureGradedCat.{u} where
  has_colimit f := ⟨⟨⟨cokernelCofork f,cokernelCoforkIsColimit f⟩⟩⟩

def zeroObjectIsZero : IsZero (zeroObject.{u}) where
  unique_to Y := ⟨{
    default := fun k => 0
    uniq := by
      intro f
      funext k
      exact (PureHodgeCat.zeroObjectIsZero k).eq_of_src _ _ }⟩
  unique_from Y := ⟨{
    default := fun k => 0
    uniq := by
      intro f
      funext k
      exact (PureHodgeCat.zeroObjectIsZero k).eq_of_tgt _ _ }⟩

instance : HasZeroObject FinitePureGradedCat.{u} := zeroObjectIsZero.hasZeroObject

def productObject (X Y : FinitePureGradedCat.{u}) : FinitePureGradedCat.{u} where
  piece k := PureHodgeCat.productObject (X.piece k) (Y.piece k)
  support := X.support ∪ Y.support
  outside_zero k hk := by
    have hx : k ∉ X.support := fun h => hk (Finset.mem_union_left _ h)
    have hy : k ∉ Y.support := fun h => hk (Finset.mem_union_right _ h)
    letI := X.outside_zero k hx
    letI := Y.outside_zero k hy
    change Subsingleton ((X.piece k).carrier × (Y.piece k).carrier)
    infer_instance

def productFan (X Y : FinitePureGradedCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := productObject X Y) ((fun k => PureHodgeCat.productFst (X.piece k) (Y.piece k)) : productObject X Y ⟶ X)
    (fun k => PureHodgeCat.productSnd (X.piece k) (Y.piece k))

def productFanIsLimit (X Y : FinitePureGradedCat.{u}) : IsLimit (productFan X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g k => PureHodgeCat.productLift (f k) (g k))
    (by intro Z f g; funext k; apply PureHodgeMorphism.linear_ext; rfl)
    (by intro Z f g; funext k; apply PureHodgeMorphism.linear_ext; rfl)
    (by
      intro Z f g m hfst hsnd
      funext k
      apply PureHodgeMorphism.linear_ext
      ext x
      exact Prod.ext (congrArg (fun t => (t k).linear x) hfst)
        (congrArg (fun t => (t k).linear x) hsnd))

instance (X Y : FinitePureGradedCat.{u}) : HasBinaryProduct X Y :=
  ⟨⟨⟨productFan X Y,productFanIsLimit X Y⟩⟩⟩

instance : HasBinaryProducts FinitePureGradedCat.{u} := hasBinaryProducts_of_hasLimit_pair _
instance : HasFiniteProducts FinitePureGradedCat.{u} := hasFiniteProducts_of_has_binary_and_terminal

end CodexAIGC.MixedHodge.FinitePureGradedCat

