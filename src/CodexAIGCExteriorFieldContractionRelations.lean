import CodexAIGCExteriorFieldContractionCofactor

/-! The actual linear and anticommutation relations of Clifford contractions.
Prepared source awaiting compilation. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FieldExteriorContraction
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

@[simp] theorem contraction_add (f g : Module.Dual K M) :
    contraction (f+g) = contraction f + contraction g :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K M))).map_add f g

@[simp] theorem contraction_smul (r : K) (f : Module.Dual K M) :
    contraction (r • f) = r • contraction f :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K M))).map_smul r f

theorem contraction_squared (f : Module.Dual K M) :
    (contraction f).comp (contraction f) = 0 := by
  apply LinearMap.ext
  intro x
  exact CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm K M)) (d := f) x

theorem contraction_anticommutation (f g : Module.Dual K M) :
    (contraction f).comp (contraction g) + (contraction g).comp (contraction f) = 0 := by
  apply LinearMap.ext
  intro x
  change CliffordAlgebra.contractLeft f (CliffordAlgebra.contractLeft g x) +
    CliffordAlgebra.contractLeft g (CliffordAlgebra.contractLeft f x) = 0
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

end CodexAIGC.MixedHodge.FieldExteriorContraction