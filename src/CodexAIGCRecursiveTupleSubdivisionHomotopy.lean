import CodexAIGCRecursiveTupleSubdivisionHomotopyBoundary

/-! Native chain homotopy between the identity and the genuine recursive
subdivision, using a center chosen separately for each generator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {E : Type}

def recursiveTupleSubdivisionHomotopy (center : TupleCenter E) :
    Homotopy (𝟙 (tupleChain ℝ (E := E))) (recursiveTupleSubdivision center) where
  hom i := Pi.single (i+1) (recursiveTupleSubdivisionHomotopyComponent center i)
  zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
      simp [recursiveTupleSubdivisionHomotopyComponent_zero,
        recursiveTupleSubdivision, recursiveTupleSubdivisionComponent_zero]
    | succ n =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
      simp only [Pi.single_eq_same, HomologicalComplex.id_f]
      change 𝟙 _ =
        (tupleChain ℝ (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent center n +
        recursiveTupleSubdivisionHomotopyComponent center (n+1) ≫
          (tupleChain ℝ (E := E)).d (n+2) (n+1) +
        recursiveTupleSubdivisionComponent center (n+1)
      have h := recursiveTupleSubdivisionHomotopyComponent_boundary center n
      simpa only [add_comm
        (recursiveTupleSubdivisionHomotopyComponent center (n+1) ≫
          (tupleChain ℝ (E := E)).d (n+2) (n+1))
        ((tupleChain ℝ (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent center n)] using
        (eq_sub_iff_add_eq.mp h).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def tupleSubdivisionHomotopy :
    Homotopy (𝟙 (tupleChain ℝ (E := E))) (tupleSubdivision (E := E)) :=
  recursiveTupleSubdivisionHomotopy (fun _ v => SmoothSingular.finiteVertexCentroid v)

end CodexAIGC.MixedHodge.AffineVertexChains
