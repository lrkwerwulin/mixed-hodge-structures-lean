import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Spectrum.Prime.Module

/-! The stalk support of an actual associated sheaf on a spectrum. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CommRingCat

namespace CodexAIGC.Stacks

universe u

/-- On an affine scheme the support of the associated sheaf, read
on its actual stalks, is the support of the original module. -/
theorem nontrivial_tildeStalk_iff_mem_support {A : CommRingCat.{u}} (M : ModuleCat.{u} A)
    (q : PrimeSpectrum A) :
    Nontrivial ((tilde M).presheaf.stalk q) ↔ q ∈ Module.support A M := by
  let e := IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
    (StructureSheaf.toStalkₗ A M q) (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M)
  change Nontrivial ↑(TopCat.Presheaf.stalk (moduleStructurePresheaf A M).presheaf q)
    ↔ Nontrivial (LocalizedModule q.asIdeal.primeCompl M)
  exact e.toEquiv.nontrivial_congr

/-- The support of an actual associated sheaf of a finite module is closed. -/
theorem isClosed_tildeStalkSupport {A : CommRingCat.{u}} (M : ModuleCat.{u} A) [Module.Finite A M] :
    IsClosed {q : Spec A | Nontrivial ((tilde M).presheaf.stalk q)} := by
  have heq : {q : Spec A | Nontrivial ((tilde M).presheaf.stalk q)} = Module.support A M :=
    Set.ext (nontrivial_tildeStalk_iff_mem_support M)
  rw [heq]
  exact Module.isClosed_support

end CodexAIGC.Stacks

#print axioms CodexAIGC.Stacks.nontrivial_tildeStalk_iff_mem_support
#print axioms CodexAIGC.Stacks.isClosed_tildeStalkSupport

