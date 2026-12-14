import CodexAIGCFilteredCochainContraction
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory Limits
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def cohomologyZeroComplex : CochainComplex (ModuleCat.{u} K) ℤ where
  X n := C.complex.homology n
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def inclusionChainMap : C.cohomologyZeroComplex ⟶ C.complex where
  f n := ModuleCat.ofHom (C.cohomologyInclusion n)
  comm' i j hij := by
    rw [show C.cohomologyZeroComplex.d i j=0 from rfl]
    simp only [zero_comp]
    apply ModuleCat.hom_ext
    ext x
    change (C.complex.d i j).hom (C.cohomologyInclusion i x)=0
    change i+1=j at hij
    subst j
    exact (C.cohomologySection i x).property

def retractionChainMap (hd : C.DifferentialStrict) : C.complex ⟶ C.cohomologyZeroComplex where
  f n := ModuleCat.ofHom (C.cohomologyRetraction hd n)
  comm' i j hij := by
    rw [show C.cohomologyZeroComplex.d i j=0 from rfl]
    simp only [comp_zero]
    apply ModuleCat.hom_ext
    ext x
    change 0=C.cohomologyRetraction hd j ((C.complex.d i j).hom x)
    change i+1=j at hij
    subst j
    change 0=C.toWeightedCochainComplex.cohomologyProjection (i+1)
      (C.cycleProjection hd (i+1) ((C.complex.d i (i+1)).hom x))
    have hc : C.cycleProjection hd (i+1) ((C.complex.d i (i+1)).hom x)=
        C.incomingCycleBetween i (i+1) x :=
      C.cycleProjection_cycle hd (i+1) (C.incomingCycleBetween i (i+1) x)
    rw [hc]
    exact (C.cohomologyProjection_incoming i (i+1) rfl x).symm


theorem inclusion_retraction_id (hd : C.DifferentialStrict) :
    C.inclusionChainMap ≫ C.retractionChainMap hd=𝟙 C.cohomologyZeroComplex := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  exact C.cohomologyRetraction_inclusion hd n

def homotopyComponent (hd : C.DifferentialStrict) (i j : ℤ) :
    C.complex.X i ⟶ C.complex.X j :=
  if h : j+1=i then ModuleCat.ofHom
    ((C.boundarySectionBetween hd j i h).comp
      ((C.cycleBoundaryResidualBetween j i h).comp (C.cycleProjection hd i))) else 0

@[simp] theorem homotopyComponent_succ (hd : C.DifferentialStrict) (n : ℤ) :
    C.homotopyComponent hd (n+1) n=ModuleCat.ofHom (C.successorContraction hd n) := by
  simp only [homotopyComponent]
  rfl

@[simp] theorem homotopyComponent_prev (hd : C.DifferentialStrict) (n : ℤ) :
    C.homotopyComponent hd n (n-1)=ModuleCat.ofHom (C.contraction hd n) := by
  simp only [homotopyComponent,dif_pos (show n-1+1=n by omega)]
  rfl

def cohomologyHomotopy (hd : C.DifferentialStrict) :
    Homotopy (𝟙 C.complex) (C.retractionChainMap hd ≫ C.inclusionChainMap) where
  hom := C.homotopyComponent hd
  zero i j hij := by
    change ¬j+1=i at hij
    simp only [homotopyComponent,dif_neg hij]
  comm n := by
    rw [dNext_eq (C.homotopyComponent hd)
      (show (ComplexShape.up ℤ).Rel n (n+1) from rfl),
      prevD_eq (C.homotopyComponent hd)
      (show (ComplexShape.up ℤ).Rel (n-1) n from by change n-1+1=n; omega),
      C.homotopyComponent_succ,C.homotopyComponent_prev]
    apply ModuleCat.hom_ext
    ext x
    change x=C.successorContraction hd n ((C.complex.d n (n+1)).hom x)+
      (C.complex.d (n-1) n).hom (C.contraction hd n x)+
      C.cohomologyInclusion n (C.cohomologyRetraction hd n x)
    rw [add_comm (C.successorContraction hd n ((C.complex.d n (n+1)).hom x))]
    exact (C.contraction_identity hd n x).symm

def cohomologyHomotopyEquiv (hd : C.DifferentialStrict) :
    HomotopyEquiv C.complex C.cohomologyZeroComplex where
  hom := C.retractionChainMap hd
  inv := C.inclusionChainMap
  homotopyHomInvId := (C.cohomologyHomotopy hd).symm
  homotopyInvHomId := Homotopy.ofEq (C.inclusion_retraction_id hd)
end CodexAIGC.MixedHodge.BifilteredCochainComplex





