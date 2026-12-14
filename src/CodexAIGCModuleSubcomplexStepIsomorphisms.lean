import CodexAIGCModuleSubcomplexFiltrationRealization
import CodexAIGCGenericCohomologyWeightRange

/-! Actual subcomplex representatives and the actual range subcomplexes
of their inclusion arrows have canonical chain isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}

def termRangeEquiv (P : Subobject C) (i : ℤ) :
    (P : CochainComplex (ModuleCat K) ℤ).X i ≃ₗ[K] termRange P i :=
  LinearEquiv.ofInjective (P.arrow.f i).hom
    ((ModuleCat.mono_iff_injective (P.arrow.f i)).mp inferInstance)

@[simp] lemma termRangeEquiv_val (P : Subobject C) (i : ℤ)
    (x : (P : CochainComplex (ModuleCat K) ℤ).X i) :
    (termRangeEquiv P i x).val = (P.arrow.f i).hom x := rfl

def weightedStepIso (W : ℤ → Subobject C) (hW : Monotone W)
    (hbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W b).arrow.f i)) (a : ℤ) :
    (W a : CochainComplex (ModuleCat K) ℤ) ≅
      (weighted W hW hbound).weightSubcomplex a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (termRangeEquiv (W a) i).toModuleIso) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (C.d i j).hom (((W a).arrow.f i).hom x) =
        ((W a).arrow.f j).hom
          (((W a : CochainComplex (ModuleCat K) ℤ).d i j).hom x)
      exact congrArg (fun f : (W a : CochainComplex (ModuleCat K) ℤ).X i ⟶ C.X j =>
        f.hom x) ((W a).arrow.comm i j))

@[reassoc] lemma weightedStepIso_inclusion
    (W : ℤ → Subobject C) (hW : Monotone W)
    (hbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W b).arrow.f i)) (a : ℤ) :
    (weightedStepIso W hW hbound a).hom ≫
      ((weighted W hW hbound).weightInclusion a).chainMap = (W a).arrow := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

def hodgeStepIso (W F : ℤ → Subobject C) (hW : Monotone W) (hF : Antitone F)
    (hWbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W b).arrow.f i))
    (hFbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsIso ((F a).arrow.f i) ∧
      IsZero ((F b : CochainComplex (ModuleCat K) ℤ).X i)) (p : ℤ) :
    (F p : CochainComplex (ModuleCat K) ℤ) ≅
      (bifiltered W F hW hF hWbound hFbound).filtrationSubcomplex p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (termRangeEquiv (F p) i).toModuleIso) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (C.d i j).hom (((F p).arrow.f i).hom x) =
        ((F p).arrow.f j).hom
          (((F p : CochainComplex (ModuleCat K) ℤ).d i j).hom x)
      exact congrArg (fun f : (F p : CochainComplex (ModuleCat K) ℤ).X i ⟶ C.X j =>
        f.hom x) ((F p).arrow.comm i j))

@[reassoc] lemma hodgeStepIso_inclusion
    (W F : ℤ → Subobject C) (hW : Monotone W) (hF : Antitone F)
    (hWbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((W b).arrow.f i))
    (hFbound : ∀ i : ℤ, ∃ a b : ℤ,
      IsIso ((F a).arrow.f i) ∧
      IsZero ((F b : CochainComplex (ModuleCat K) ℤ).X i)) (p : ℤ) :
    (hodgeStepIso W F hW hF hWbound hFbound p).hom ≫
      (bifiltered W F hW hF hWbound hFbound).filtrationInclusion p = (F p).arrow := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
