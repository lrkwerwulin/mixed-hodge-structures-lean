import CodexAIGCPureUniversal

/-! Cohomology of an actual square-zero pair of rational pure Hodge morphisms
of the same weight. Purity follows from the proved kernel/cokernel structures. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open Complexification
variable {A B D : Type*} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
  [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  {k : ℤ} (HA : PureHodgeStructure A k) (HB : PureHodgeStructure B k)
  (HD : PureHodgeStructure D k) (f : PureHodgeMorphism HA HB)
  (g : PureHodgeMorphism HB HD) (hfg : g.linear.comp f.linear=0)

def pureCohomologyIncoming : PureHodgeMorphism HA g.kernel := g.kernelLift f hfg

abbrev PureCohomologyCarrier :=
  (LinearMap.ker g.linear) ⧸ LinearMap.range (pureCohomologyIncoming HA HB HD f g hfg).linear

def pureCohomology : PureHodgeStructure (PureCohomologyCarrier HA HB HD f g hfg) k :=
  (pureCohomologyIncoming HA HB HD f g hfg).cokernel

@[simp] theorem pureCohomology_hodge_step (p : ℤ) :
    (pureCohomology HA HB HD f g hfg).hodge.step p=
      ((HB.hodge.step p).comap ((LinearMap.ker g.linear).subtype.baseChange ℂ)).map
        ((LinearMap.range (pureCohomologyIncoming HA HB HD f g hfg).linear).mkQ.baseChange ℂ) := rfl

def pureCohomologyProjection :
    PureHodgeMorphism g.kernel (pureCohomology HA HB HD f g hfg) :=
  (pureCohomologyIncoming HA HB HD f g hfg).cokernelProjection

theorem pureCohomologyIncoming_range :
    LinearMap.range (pureCohomologyIncoming HA HB HD f g hfg).linear=
      (LinearMap.range f.linear).comap (LinearMap.ker g.linear).subtype := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,Subtype.ext ha⟩

@[simp] theorem pureCohomologyProjection_incoming :
    (pureCohomologyProjection HA HB HD f g hfg).linear.comp
      (pureCohomologyIncoming HA HB HD f g hfg).linear=0 := by
  apply LinearMap.ext
  intro x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

end CodexAIGC.MixedHodge
