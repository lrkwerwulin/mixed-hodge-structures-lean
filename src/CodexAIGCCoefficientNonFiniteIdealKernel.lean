import CodexAIGCCoefficientTypeZero
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! A finite coefficient Hodge category cannot have the quotient-map
kernel for a non-finitely-generated ideal. The proof uses the actual
categorical kernel universal property and actual type-(0,0) objects.
It is conditional on such an ideal; no concrete non-Noetherian real
subring or complete source counterexample is claimed by this module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientNonFiniteIdealKernel
open CategoryTheory CategoryTheory.Limits
variable {R : Subring ℝ}

def regular : CoefficientHodgeCat.{0} R := CoefficientTypeZero.object R R

def quotient (I : Ideal R) : CoefficientHodgeCat.{0} R :=
  CoefficientTypeZero.object R (R ⧸ I)

def quotientMorphism (I : Ideal R) : regular (R := R) ⟶ quotient I :=
  CoefficientTypeZero.map I.mkQ

theorem ideal_fg_of_hasKernel (I : Ideal R) [HasKernel (quotientMorphism I)] : I.FG := by
  let q := quotientMorphism I
  let ι := kernel.ι q
  let l : (kernel q).carrier →ₗ[R] R := ι.linear
  have hrange : LinearMap.range l = (I : Submodule R R) := by
    apply le_antisymm
    · rintro r ⟨x, rfl⟩
      have h := congrArg (fun f => f.linear x) (kernel.condition q)
      change I.mkQ (ι.linear x) = 0 at h
      exact (Submodule.Quotient.mk_eq_zero I).mp h
    · intro a ha
      let f : regular (R := R) ⟶ regular (R := R) :=
        CoefficientTypeZero.map (a • (LinearMap.id : R →ₗ[R] R))
      have hf : f ≫ q = 0 := by
        apply CoefficientHodgeMorphism.linear_ext
        change I.mkQ.comp (a • (LinearMap.id : R →ₗ[R] R)) = 0
        apply LinearMap.ext
        intro r
        change I.mkQ (a * r) = 0
        apply (Submodule.Quotient.mk_eq_zero I).mpr
        simpa only [smul_eq_mul, mul_comm] using I.smul_mem r ha
      let g := kernel.lift q f hf
      refine ⟨g.linear (1 : R), ?_⟩
      have h := congrArg (fun φ => φ.linear (1 : R)) (kernel.lift_ι q f hf)
      change l (g.linear (1 : R)) = a * 1 at h
      simpa only [mul_one] using h
  have hfg := Submodule.fg_range l
  rwa [hrange] at hfg

theorem no_hasKernel (I : Ideal R) (hI : ¬ I.FG) : ¬ HasKernel (quotientMorphism I) := by
  intro h
  letI := h
  exact hI (ideal_fg_of_hasKernel I)

theorem not_abelian (I : Ideal R) (hI : ¬ I.FG) :
    ¬ Nonempty (Abelian (CoefficientHodgeCat.{0} R)) := by
  rintro ⟨h⟩
  letI := h
  exact no_hasKernel I hI inferInstance

end CodexAIGC.MixedHodge.CoefficientNonFiniteIdealKernel
