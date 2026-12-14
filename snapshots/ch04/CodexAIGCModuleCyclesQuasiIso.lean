import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory

namespace CodexAIGC.ModuleCyclesQuasiIso

variable {R : Type} [Ring R]

private def cycle (S : ShortComplex (ModuleCat R)) {x : S.X₂} (hx : S.g x = 0) :
    S.cycles :=
  S.moduleCatCyclesIso.inv ⟨x,hx⟩

private theorem cycle_value (S : ShortComplex (ModuleCat R)) {x : S.X₂} (hx : S.g x = 0) :
    S.iCycles (cycle S hx) = x := by
  exact ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles ⟨x,hx⟩

private def representative (S : ShortComplex (ModuleCat R)) {x : S.X₂} (hx : S.g x = 0) :
    S.homology :=
  S.homologyπ (cycle S hx)

private theorem representative_value (S : ShortComplex (ModuleCat R))
    {x : S.X₂} (hx : S.g x = 0) :
    S.homologyι (representative S hx) = S.pOpcycles x := by
  have he := ConcreteCategory.congr_hom S.homology_π_ι (cycle S hx)
  change S.homologyι (representative S hx) = S.pOpcycles (S.iCycles (cycle S hx)) at he
  rwa [cycle_value S hx] at he

private theorem representative_surjective (S : ShortComplex (ModuleCat R))
    (y : S.homology) : ∃ (x : S.X₂) (hx : S.g x = 0), representative S hx = y := by
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance y
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective S.moduleCatCyclesIso.inv).mp inferInstance z
  exact ⟨x.val,x.property,congrArg (fun q => S.homologyπ q) hx |>.trans hz⟩

private theorem representative_eq (S : ShortComplex (ModuleCat R))
    {x y : S.X₂} (hx : S.g x = 0) (hy : S.g y = 0) :
    representative S hx = representative S hy ↔ x-y ∈ LinearMap.range S.f.hom := by
  let hι := (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [← hι.eq_iff, representative_value S hx, representative_value S hy]
  exact S.moduleCat_pOpcycles_eq_iff x y

private theorem representative_zero (S : ShortComplex (ModuleCat R))
    {x : S.X₂} (hx : S.g x = 0) :
    representative S hx = 0 ↔ x ∈ LinearMap.range S.f.hom := by
  let hι := (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [← hι.eq_iff, representative_value S hx, map_zero]
  exact S.moduleCat_pOpcycles_eq_zero_iff x

private theorem map_mem_cycles {S T : ShortComplex (ModuleCat R)} (φ : S ⟶ T)
    {x : S.X₂} (hx : S.g x = 0) : T.g (φ.τ₂ x) = 0 := by
  have hh := ConcreteCategory.congr_hom φ.comm₂₃ x
  change T.g (φ.τ₂ x) = φ.τ₃ (S.g x) at hh
  simpa only [hx,map_zero] using hh

private theorem map_representative {S T : ShortComplex (ModuleCat R)} (φ : S ⟶ T)
    {x : S.X₂} (hx : S.g x = 0) :
    ShortComplex.homologyMap φ (representative S hx) = representative T (map_mem_cycles φ hx) := by
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [representative_value]
  have he := ConcreteCategory.congr_hom (ShortComplex.π_homologyMap_ι φ) (cycle S hx)
  change T.homologyι (ShortComplex.homologyMap φ (representative S hx)) =
    T.pOpcycles (φ.τ₂ (S.iCycles (cycle S hx))) at he
  rwa [cycle_value S hx] at he

/-- A morphism of short complexes of modules is a quasi-isomorphism when
its map on cycles detects boundaries and covers all classes modulo boundaries. -/
theorem quasiIso {S T : ShortComplex (ModuleCat R)} (φ : S ⟶ T)
    (hInj : ∀ x : S.X₂, S.g x = 0 → (∃ y : T.X₁, T.f y = φ.τ₂ x) →
      ∃ y : S.X₁, S.f y = x)
    (hSurj : ∀ y : T.X₂, T.g y = 0 →
      ∃ x : S.X₂, S.g x = 0 ∧ ∃ z : T.X₁, T.f z = φ.τ₂ x - y) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · change Function.Injective (ShortComplex.homologyMap φ).hom
    rw [← LinearMap.ker_eq_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro q hq
    change ShortComplex.homologyMap φ q = 0 at hq
    obtain ⟨x,hx,rfl⟩ := representative_surjective S q
    rw [map_representative φ hx, representative_zero] at hq
    exact (representative_zero S hx).2 (hInj x hx hq)
  · intro q
    obtain ⟨y,hy,rfl⟩ := representative_surjective T q
    obtain ⟨x,hx,z,hz⟩ := hSurj y hy
    refine ⟨representative S hx,?_⟩
    rw [map_representative φ hx, representative_eq]
    exact ⟨z,hz⟩

#print axioms quasiIso

end CodexAIGC.ModuleCyclesQuasiIso
