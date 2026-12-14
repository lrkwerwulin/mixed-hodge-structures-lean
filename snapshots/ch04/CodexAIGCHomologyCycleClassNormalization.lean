import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.HomologyCycleClassNormalization

variable {R : Type} [CommRing R]

/-- The actual abstract homology class of a concrete module cycle. -/
def cycleClass (S : ShortComplex (ModuleCat R)) (z : S.g.hom.ker) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv z)

theorem cycles_value (S : ShortComplex (ModuleCat R)) (z : S.g.hom.ker) :
    S.iCycles (S.moduleCatCyclesIso.inv z) = z.val :=
  ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles z

/-- This class has the same representative in the canonical quotient
of concrete cycles by concrete incoming boundaries. -/
theorem cycleClass_quotient (S : ShortComplex (ModuleCat R)) (z : S.g.hom.ker) :
    S.moduleCatHomologyIso.hom (cycleClass S z) = S.moduleCatToCycles.range.mkQ z := by
  have h := ConcreteCategory.congr_hom S.π_moduleCatCyclesIso_hom
    (S.moduleCatCyclesIso.inv z)
  have hz : S.moduleCatCyclesIso.hom (S.moduleCatCyclesIso.inv z) = z :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso.inv_hom_id z
  exact h.trans (congrArg S.moduleCatLeftHomologyData.π hz)

/-- Its image in the concrete quotient of the middle term by incoming
boundaries is the class of the same original vector. -/
theorem cycleClass_boundary (S : ShortComplex (ModuleCat R)) (z : S.g.hom.ker) :
    S.moduleCatOpcyclesIso.hom (S.homologyι (cycleClass S z)) = S.f.hom.range.mkQ z.val := by
  have h₀ := ConcreteCategory.congr_hom S.homology_π_ι (S.moduleCatCyclesIso.inv z)
  have h₁ := cycles_value S z
  have h₂ := ConcreteCategory.congr_hom S.pOpcycles_comp_moduleCatOpcyclesIso_hom z.val
  exact (congrArg S.moduleCatOpcyclesIso.hom h₀).trans
    ((congrArg (fun v => S.moduleCatOpcyclesIso.hom (S.pOpcycles v)) h₁).trans h₂)

def mapCycle {S T : ShortComplex (ModuleCat R)} (φ : S ⟶ T) (z : S.g.hom.ker) :
    T.g.hom.ker := by
  refine ⟨φ.τ₂ z.val, ?_⟩
  apply LinearMap.mem_ker.mpr
  exact (ConcreteCategory.congr_hom φ.comm₂₃ z.val).trans
    ((congrArg φ.τ₃ (LinearMap.mem_ker.mp z.property)).trans (map_zero _))

/-- Naturality on actual cycle representatives for the actual induced
homology map. In particular, a chain map's generator formula determines
the image of the corresponding homology class. -/
theorem cycleClass_naturality {S T : ShortComplex (ModuleCat R)} (φ : S ⟶ T)
    (z : S.g.hom.ker) :
    ShortComplex.homologyMap φ (cycleClass S z) = cycleClass T (mapCycle φ z) := by
  have hS := cycles_value S z
  have hT := cycles_value T (mapCycle φ z)
  have hN := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ)
    (S.moduleCatCyclesIso.inv z)
  have hvalues : T.iCycles (ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv z)) =
      T.iCycles (T.moduleCatCyclesIso.inv (mapCycle φ z)) :=
    hN.trans ((congrArg φ.τ₂ hS).trans hT.symm)
  have hcycles := (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance hvalues
  exact (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ)
    (S.moduleCatCyclesIso.inv z)).trans (congrArg T.homologyπ hcycles)

end CodexAIGC.HomologyCycleClassNormalization

#print axioms CodexAIGC.HomologyCycleClassNormalization.cycleClass_quotient
#print axioms CodexAIGC.HomologyCycleClassNormalization.cycleClass_boundary
#print axioms CodexAIGC.HomologyCycleClassNormalization.cycleClass_naturality
