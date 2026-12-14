import CodexAIGCModuleSubcomplexFiltrationRanges
import CodexAIGCBifilteredComplex
import CodexAIGCNativeFilteredCochain

/-! Prepared, unverified: actual bounded families of module subcomplexes
are realized in the project's genuine termwise filtrations. These are
actual ranges of inclusion arrows, with differential stability derived
from the chain-map equation, rather than supplied separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}

def increasing (W : ℤ → Subobject C) (hW : Monotone W)
    (hbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W b).arrow.f i)) (i : ℤ) : IncreasingFiltration K (C.X i) where
  step a := termRange (W a) i
  monotone a b hab := termRange_mono (hW hab) i
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := hbound i
    letI := hb
    exact ⟨a,b,termRange_eq_bot (W a) i ha,termRange_eq_top (W b) i⟩

def decreasing (F : ℤ → Subobject C) (hF : Antitone F)
    (hbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsIso ((F a).arrow.f i) ∧
      IsZero ((F b : CochainComplex (ModuleCat K) ℤ).X i))
    (i : ℤ) : DecreasingFiltration K (C.X i) where
  step a := termRange (F a) i
  antitone a b hab := termRange_mono (hF hab) i
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := hbound i
    letI := ha
    exact ⟨a,b,termRange_eq_top (F a) i,termRange_eq_bot (F b) i hb⟩

def weighted (W : ℤ → Subobject C) (hW : Monotone W)
    (hbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W b).arrow.f i)) : WeightedCochainComplex K where
  complex := C
  weight := increasing W hW hbound
  weight_preserves i j a := termRange_differential (W a) i j

def bifiltered (W F : ℤ → Subobject C) (hW : Monotone W) (hF : Antitone F)
    (hWbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W b).arrow.f i))
    (hFbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsIso ((F a).arrow.f i) ∧
      IsZero ((F b : CochainComplex (ModuleCat K) ℤ).X i)) : BifilteredCochainComplex K where
  toWeightedCochainComplex := weighted W hW hWbound
  filtration := decreasing F hF hFbound
  filtration_preserves i j p := termRange_differential (F p) i j

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
