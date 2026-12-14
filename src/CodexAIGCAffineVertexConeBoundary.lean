import CodexAIGCExtraDegeneracyConeBoundary
import CodexAIGCAffineVertexNativeChainDictionary

/-! The canonical linear cone on actual free vertex-tuple chains, including
its boundary identities and the augmentation in degree zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology
namespace CodexAIGC.MixedHodge.AffineVertexChains
universe u
variable (R : Type u) [Ring R] {E : Type u}

abbrev tupleChain := (vertexTuples E).chainComplex (ModuleCat.of R R)

def tupleConeLinear (a : E) (n : ℕ) :
    (tupleChain R (E := E)).X n ⟶ (tupleChain R (E := E)).X (n+1) :=
  (vertexFreeFunctor R).map (↾tupleCone a n)

/-- The free linear cone is exactly the transported native extra degeneracy. -/
theorem tupleConeLinear_eq_transport (a : E) (n : ℕ) :
    tupleConeLinear R a n =
      (vertexNativeChainIso R E).inv.f n ≫
        ((vertexExtraDegeneracy a).map (vertexFreeFunctor R)).s n ≫
          (vertexNativeChainIso R E).hom.f (n+1) := by
  change (vertexFreeFunctor R).map (↾tupleCone a n) =
    (vertexFreeFunctor R).map (vertexCoordinates E n).inv ≫
      (vertexFreeFunctor R).map ((vertexExtraDegeneracy a).s n) ≫
        (vertexFreeFunctor R).map (vertexCoordinates E (n+1)).hom
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  rfl

/-- Canonical formula on a generator, rather than merely a chosen basis name. -/
theorem tupleConeLinear_generator (a : E) (n : ℕ) (v : Fin (n+1) → E) :
    (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
      tupleConeLinear R a n =
        (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) (tupleCone a n v) := by
  change Sigma.ι (fun _ : Fin (n+1) → E => ModuleCat.of R R) v ≫
    (vertexFreeFunctor R).map (↾tupleCone a n) =
      Sigma.ι (fun _ : Fin (n+2) → E => ModuleCat.of R R) (tupleCone a n v)
  simp [vertexFreeFunctor]

def tupleAugmentation : (tupleChain R (E := E)).X 0 ⟶
    (vertexModuleAugmented R E).right :=
  (vertexNativeChainIso R E).inv.f 0 ≫ (vertexModuleAugmented R E).hom.app (op ⦋0⦌)

def tupleAugmentationSection (a : E) :
    (vertexModuleAugmented R E).right ⟶ (tupleChain R (E := E)).X 0 :=
  ((vertexExtraDegeneracy a).map (vertexFreeFunctor R)).s' ≫
    (vertexNativeChainIso R E).hom.f 0

/-- True positive-degree chain contraction identity. -/
theorem tupleConeLinear_boundary (a : E) (n : ℕ) :
    tupleConeLinear R a (n+1) ≫ (tupleChain R (E := E)).d (n+2) (n+1) +
      (tupleChain R (E := E)).d (n+1) n ≫ tupleConeLinear R a n = 𝟙 _ := by
  let e := vertexNativeChainIso R E
  let ed := (vertexExtraDegeneracy a).map (vertexFreeFunctor R)
  have hcancel : e.inv.f (n+1) ≫ e.hom.f (n+1) = 𝟙 _ := by
    exact congrArg (fun f => f.f (n+1)) e.inv_hom_id
  have h := congrArg (fun f => e.inv.f (n+1) ≫ f ≫ e.hom.f (n+1))
    (extraDegeneracy_cone_boundary ed n)
  have hd (i : ℕ) : AlternatingFaceMapComplex.objD (vertexModuleAugmented R E).left i =
      (AlternatingFaceMapComplex.obj (vertexModuleAugmented R E).left).d (i+1) i :=
    (AlternatingFaceMapComplex.obj_d_eq _ i).symm
  dsimp only [vertexModuleAugmented] at hd
  rw [hd, hd] at h
  rw [tupleConeLinear_eq_transport, tupleConeLinear_eq_transport]
  change e.inv.f (n+1) ≫ ed.s (n+1) ≫ e.hom.f (n+2) ≫ (tupleChain R).d (n+2) (n+1) +
    (tupleChain R).d (n+1) n ≫ e.inv.f n ≫ ed.s n ≫ e.hom.f (n+1) = 𝟙 _
  rw [e.hom.comm, ← e.inv.comm_assoc]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] at h
  convert h using 1
  · rfl
  · change 𝟙 _ = e.inv.f (n+1) ≫ 𝟙 _ ≫ e.hom.f (n+1)
    rw [Category.id_comp, hcancel]

/-- Degree-zero contraction includes the canonical augmentation. -/
theorem tupleConeLinear_boundary_zero (a : E) :
    tupleConeLinear R a 0 ≫ (tupleChain R (E := E)).d 1 0 +
      tupleAugmentation R (E := E) ≫ tupleAugmentationSection R a = 𝟙 _ := by
  let e := vertexNativeChainIso R E
  let ed := (vertexExtraDegeneracy a).map (vertexFreeFunctor R)
  have hcancel : e.inv.f 0 ≫ e.hom.f 0 = 𝟙 _ := by
    exact congrArg (fun f => f.f 0) e.inv_hom_id
  have h := congrArg (fun f => e.inv.f 0 ≫ f ≫ e.hom.f 0)
    (extraDegeneracy_cone_boundary_zero ed)
  have hd : AlternatingFaceMapComplex.objD (vertexModuleAugmented R E).left 0 =
      (AlternatingFaceMapComplex.obj (vertexModuleAugmented R E).left).d 1 0 :=
    (AlternatingFaceMapComplex.obj_d_eq _ 0).symm
  dsimp only [vertexModuleAugmented] at hd
  rw [hd] at h
  rw [tupleConeLinear_eq_transport]
  change e.inv.f 0 ≫ ed.s 0 ≫ e.hom.f 1 ≫ (tupleChain R).d 1 0 +
    e.inv.f 0 ≫ (vertexModuleAugmented R E).hom.app (op ⦋0⦌) ≫ ed.s' ≫ e.hom.f 0 = 𝟙 _
  rw [e.hom.comm]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] at h
  convert h using 1
  · rfl
  · change 𝟙 _ = e.inv.f 0 ≫ 𝟙 _ ≫ e.hom.f 0
    rw [Category.id_comp, hcancel]

/-- The canonical augmentation is a chain map, so every one-boundary
has zero augmentation. No boundary-vanishing premise is used. -/
theorem tupleAugmentation_boundary :
    (tupleChain R (E := E)).d 1 0 ≫ tupleAugmentation R (E := E) = 0 := by
  let q := (vertexNativeChainIso R E).inv ≫
    AlternatingFaceMapComplex.ε.app (vertexModuleAugmented R E)
  have h := q.comm 1 0
  have hzero : q.f 0 = tupleAugmentation R (E := E) := rfl
  have hone : q.f 1 = 0 := by
    simp only [q, HomologicalComplex.comp_f,
      AlternatingFaceMapComplex.ε_app_f_succ, comp_zero]
  rw [hzero, hone, zero_comp] at h
  exact h.symm

end CodexAIGC.MixedHodge.AffineVertexChains
