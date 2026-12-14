import CodexAIGCContinuousSingularCochainPresheaf
import CodexAIGCAffineVertexConeBoundary

/-! The native continuous singular set of a point is genuinely the vertex
simplicial set of a point. Transport of the proved cone identity gives an
actual chain contraction in every positive degree, over any commutative ring. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains
variable (R : Type) [CommRing R]

instance pointSingularUnique (a : SimplexCategoryᵒᵖ) :
    Unique ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).obj a) where
  default := (TopCat.toSSetObjEquiv (TopCat.of PUnit.{1}) a).symm (ContinuousMap.const _ PUnit.unit)
  uniq σ := by
    apply (TopCat.toSSetObjEquiv (TopCat.of PUnit.{1}) a).injective
    ext x

instance pointTupleUnique (a : SimplexCategoryᵒᵖ) : Unique ((vertexTuples PUnit.{1}).obj a) := by
  change Unique (Fin (a.unop.len+1) → PUnit.{1})
  infer_instance

def pointTupleSingularIso : vertexTuples PUnit ≅ TopCat.toSSet.obj (TopCat.of PUnit) :=
  NatIso.ofComponents (fun a => (Equiv.ofUnique
    ((vertexTuples PUnit).obj a) ((TopCat.toSSet.obj (TopCat.of PUnit)).obj a)).toIso)
    (fun f => by apply ConcreteCategory.hom_ext; intro x; exact Subsingleton.elim _ _)

def pointTupleChainIso : tupleChain R (E := PUnit) ≅
    (continuousChainFunctor R).obj (TopCat.of PUnit) :=
  ((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).mapIso pointTupleSingularIso

def pointChainCone (n : ℕ) :
    ((continuousChainFunctor R).obj (TopCat.of PUnit)).X n ⟶
      ((continuousChainFunctor R).obj (TopCat.of PUnit)).X (n+1) :=
  (pointTupleChainIso R).inv.f n ≫ tupleConeLinear R PUnit.unit n ≫
    (pointTupleChainIso R).hom.f (n+1)

lemma pointChainCone_boundary (n : ℕ) :
    pointChainCone R (n+1) ≫
        ((continuousChainFunctor R).obj (TopCat.of PUnit)).d (n+2) (n+1) +
      ((continuousChainFunctor R).obj (TopCat.of PUnit)).d (n+1) n ≫
        pointChainCone R n = 𝟙 _ := by
  let e := pointTupleChainIso R
  have hc : e.inv.f (n+1) ≫ e.hom.f (n+1) = 𝟙 _ :=
    congrArg (fun f => f.f (n+1)) e.inv_hom_id
  have h := congrArg (fun f => e.inv.f (n+1) ≫ f ≫ e.hom.f (n+1))
    (tupleConeLinear_boundary R PUnit.unit n)
  dsimp only [pointChainCone]
  change e.inv.f (n+1) ≫ tupleConeLinear R PUnit.unit (n+1) ≫ e.hom.f (n+2) ≫ _ +
    _ ≫ e.inv.f n ≫ tupleConeLinear R PUnit.unit n ≫ e.hom.f (n+1) = _
  rw [e.hom.comm,←e.inv.comm_assoc]
  simpa only [Preadditive.comp_add,Preadditive.add_comp,Category.assoc,
    Category.id_comp,hc] using h
end CodexAIGC.MixedHodge.ContinuousSingular


