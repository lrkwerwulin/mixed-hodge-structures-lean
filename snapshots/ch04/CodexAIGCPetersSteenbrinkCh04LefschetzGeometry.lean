import CodexAIGCPetersSteenbrinkCh04Sec05Geometry
import CodexAIGCPetersSteenbrinkCh04SheafCohomology

/-! Genuine incidence/blow-up model and Lefschetz condition. The input
contains no monodromy, splitting or spectral-sequence conclusions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def pencilLinearMap {N : ℕ}
    (ell : Fin 2 → ((Fin (N+1) → ℂ) →ₗ[ℂ] ℂ)) :
    (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.pi ell

structure LefschetzPencil where
  original : ProjectiveVariety
  connected : ConnectedSpace original.variety.analytic.space
  fiberDimension : ℕ
  dimension : original.variety.analytic.dimension=fiberDimension+1
  embedding : ProjectiveEmbedding original.variety
  equations : Fin 2 → ((Fin (embedding.dimension+1) → ℂ) →ₗ[ℂ] ℂ)
  independent : LinearIndependent ℂ equations
  base : ProjectiveVariety
  baseInclusion : VarietyMorphism base.variety original.variety
  baseClosed : AlgebraicGeometry.IsClosedImmersion baseInclusion.algebraic
  baseCodimension : base.variety.analytic.dimension+2=original.variety.analytic.dimension ∨
    IsEmpty base.variety.analytic.space
  baseLocus : ∀ x : original.variety.analytic.space,
    (∃ b, baseInclusion.analyticMap b=x) ↔
      ∀ a : Fin 2, ((standardProjectiveModel embedding.dimension).lines
        (embedding.map.analyticMap x)).val ≤ LinearMap.ker (equations a)
  total : ProjectiveVariety
  totalDimension : total.variety.analytic.dimension=fiberDimension+1
  blowdown : VarietyMorphism total.variety original.variety
  map : VarietyMorphism total.variety (standardProjectiveVariety 1)
  incidenceEmbedding : total.variety.scheme ⟶
    pullback original.variety.toBase (standardProjectiveVariety 1).toBase
  incidenceClosed : AlgebraicGeometry.IsClosedImmersion incidenceEmbedding
  incidenceFirst : incidenceEmbedding ≫
    pullback.fst original.variety.toBase (standardProjectiveVariety 1).toBase =
      blowdown.algebraic
  incidenceSecond : incidenceEmbedding ≫
    pullback.snd original.variety.toBase (standardProjectiveVariety 1).toBase = map.algebraic
  incidenceLocus : ∀ (x : original.variety.analytic.space)
    (t : (standardProjectiveVariety 1).analytic.space),
    (∃ z, blowdown.analyticMap z=x ∧ map.analyticMap z=t) ↔
      (((standardProjectiveModel embedding.dimension).lines
        (embedding.map.analyticMap x)).val.map (pencilLinearMap equations)) ≤
          ((standardProjectiveModel 1).lines t).val
  criticalCount : ℕ
  criticalPoint : Fin criticalCount ↪ total.variety.analytic.space
  distinctCriticalValues : Function.Injective (fun i => map.analyticMap (criticalPoint i))
  regularSubmersion : ∀ x : total.variety.analytic.space,
    x ∉ Set.range criticalPoint →
      ∃ e : Chart total.variety.analytic, x ∈ e.val.source ∧
      ∃ g : Chart (standardProjectiveVariety 1).analytic,
        map.analyticMap x ∈ g.val.source ∧
        Function.Surjective
          (fderiv ℂ (fun z => g.val (map.analyticMap (e.val.symm z))) (e.val x))
  quadraticCriticalPoint : ∀ i : Fin criticalCount,
    ∃ e : Chart total.variety.analytic,
      criticalPoint i ∈ e.val.source ∧ e.val (criticalPoint i)=0 ∧
    ∃ g : Chart (standardProjectiveVariety 1).analytic,
      map.analyticMap (criticalPoint i) ∈ g.val.source ∧
      g.val (map.analyticMap (criticalPoint i))=0 ∧
      ∀ y ∈ e.val.source,
        map.analyticMap y ∈ g.val.source ∧
        g.val (map.analyticMap y)
          (Fin.cast (standardProjectiveModel 1).dimension.symm (0 : Fin 1)) =
          ∑ j : Fin total.variety.analytic.dimension, (e.val y j)^2

def LefschetzPencil.criticalValues (P : LefschetzPencil) :
    Set (standardProjectiveVariety 1).analytic.space :=
  Set.range (fun i => P.map.analyticMap (P.criticalPoint i))

def LefschetzPencil.regularOpen (P : LefschetzPencil) :
    Opens (standardProjectiveVariety 1).analytic.space :=
  ⟨P.criticalValuesᶜ, (Set.finite_range _).isClosed.isOpen_compl⟩

def LefschetzPencil.regularInclusion (P : LefschetzPencil) := openToSpace P.regularOpen

def LefschetzPencil.regularTotalOpen (P : LefschetzPencil) :
    Opens P.total.variety.analytic.space :=
  Opens.comap P.map.analyticMap.hom P.regularOpen

def LefschetzPencil.regularTopologicalMap (P : LefschetzPencil) :
    TopCat.of P.regularTotalOpen ⟶ TopCat.of P.regularOpen :=
  TopCat.ofHom ⟨fun z => ⟨P.map.analyticMap z.val,z.property⟩,by fun_prop⟩

structure OpenVarietyModel (X : SmoothVariety) (O : Opens X.analytic.space) where
  variety : SmoothVariety
  inclusion : VarietyMorphism variety X
  openImmersion : AlgebraicGeometry.IsOpenImmersion inclusion.algebraic
  analyticEquiv : variety.analytic.space ≃ₜ O
  inclusion_eq : ∀ x, inclusion.analyticMap x=(analyticEquiv x).val

structure RegularPencilFamily (P : LefschetzPencil) where
  base : OpenVarietyModel (standardProjectiveVariety 1) P.regularOpen
  total : OpenVarietyModel P.total.variety P.regularTotalOpen
  map : VarietyMorphism total.variety base.variety
  algebraicSquare : total.inclusion.algebraic ≫ P.map.algebraic =
    map.algebraic ≫ base.inclusion.algebraic
  analyticSquare : total.inclusion.analyticMap ≫ P.map.analyticMap =
    map.analyticMap ≫ base.inclusion.analyticMap
  smoothProjective : SmoothProjectiveMorphism map

theorem exists_regularPencilFamily (P : LefschetzPencil) :
    Nonempty (RegularPencilFamily P) := by sorry

def regularPencilFamily (P : LefschetzPencil) :=
  Classical.choice (exists_regularPencilFamily P)

/-- Nonzero annihilator of the parameter line; its scalar choice does not
change the hyperplane section. -/
theorem exists_parameterAnnihilator (t : (standardProjectiveVariety 1).analytic.space) :
    ∃ ell : (Fin 2 → ℂ) →ₗ[ℂ] ℂ, ell ≠ 0 ∧
      LinearMap.ker ell=((standardProjectiveModel 1).lines t).val := by
  let L := ((standardProjectiveModel 1).lines t).val
  have hL : Module.finrank ℂ L = 1 := ((standardProjectiveModel 1).lines t).property
  have hV : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  have hq := L.finrank_quotient_add_finrank
  rw [hL, hV] at hq
  have hq' : Module.finrank ℂ ((Fin 2 → ℂ) ⧸ L) = 1 := Nat.add_right_cancel hq
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hq'
  let ell := e.symm.toLinearMap.comp L.mkQ
  refine ⟨ell, ?_, ?_⟩
  · have he : Function.Surjective ell := e.symm.surjective.comp L.mkQ_surjective
    intro hh
    obtain ⟨x, hx⟩ := he 1
    rw [hh] at hx
    exact zero_ne_one hx
  · ext x
    change e.symm (L.mkQ x) = 0 ↔ x ∈ L
    rw [← e.symm.map_zero, e.symm.injective.eq_iff]
    exact Submodule.Quotient.mk_eq_zero _

def parameterAnnihilator (t : (standardProjectiveVariety 1).analytic.space) :=
  Classical.choose (exists_parameterAnnihilator t)

def pencilFiberEquation (P : LefschetzPencil)
    (t : (standardProjectiveVariety 1).analytic.space) :=
  (parameterAnnihilator t).comp (pencilLinearMap P.equations)

/-- Independence of the two pencil generators makes each fiber equation nonzero. -/
theorem pencilFiberEquation_ne_zero (P : LefschetzPencil)
    (t : (standardProjectiveVariety 1).analytic.space) : pencilFiberEquation P t ≠ 0 := by
  let l := parameterAnnihilator t
  let b := Pi.basisFun ℂ (Fin 2)
  let a := fun i : Fin 2 => l (b i)
  have hl (v : Fin 2 → ℂ) : l v = ∑ i : Fin 2, v i * a i := by
    calc
      _ = l (∑ i, b.repr v i • b i) := congrArg l (b.sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul, b, Pi.basisFun_repr, smul_eq_mul, a]
  intro h
  have hsum : ∑ i : Fin 2, a i • P.equations i = 0 := by
    apply LinearMap.ext
    intro v
    have hh := LinearMap.congr_fun h v
    change l (pencilLinearMap P.equations v) = 0 at hh
    rw [hl] at hh
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    simpa only [pencilLinearMap, LinearMap.pi_apply, mul_comm] using hh
  have ha := Fintype.linearIndependent_iff.1 P.independent a hsum
  have hz : l = 0 := by
    apply LinearMap.ext
    intro v
    rw [hl]
    simp [ha]
  exact (Classical.choose_spec (exists_parameterAnnihilator t)).1 hz

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
