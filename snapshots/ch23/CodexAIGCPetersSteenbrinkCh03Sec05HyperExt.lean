import CodexAIGCPetersSteenbrinkCh03Sec05AbsoluteExtStatements
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The hyper-Ext spectral sequence and the edge maps of (III–17)
are attached to the standard Postnikov truncations in the derived
category of mixed Hodge structures. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05.HyperExt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

local instance : HasDerivedCategory (MHSCat.{0} R) := HasDerivedCategory.standard _

abbrev DerivedMHS := DerivedCategory (MHSCat.{0} R)

abbrev standardTruncation :=
  DerivedCategory.TStructure.t (C := MHSCat.{0} R)

abbrev tateObject (U : TateZeroObject R) :=
  (DerivedCategory.singleFunctor (MHSCat.{0} R) 0).obj U.object

abbrev derivedHom (U : TateZeroObject R) (D : DerivedMHS R) (n : ℤ) :=
  tateObject R U ⟶ D⟦n⟧

def derivedHomMap (U : TateZeroObject R) {D E : DerivedMHS R} (f : D ⟶ E) (n : ℤ) :
    derivedHom R U D n →+ derivedHom R U E n :=
  Preadditive.rightComp _ ((shiftFunctor (DerivedMHS R) n).map f)

abbrev derivedCohomology (D : DerivedMHS R) (q : ℤ) :=
  (DerivedCategory.homologyFunctor (MHSCat.{0} R) q).obj D

/-- For `a≤b`, this is the actual Postnikov interval `a≤i<b`.
Mathlib's E₂ convention uses the window `[q,q+1)` at `(p,q)`. -/
def truncationWindow (D : DerivedMHS R) (a b : ℤ) : DerivedMHS R :=
  ((standardTruncation R).truncGELE a (b-1)).obj D

def windowInclusion (D : DerivedMHS R) (a b c : ℤ) (h : b ≤ c) :
    truncationWindow R D a b ⟶ truncationWindow R D a c :=
  ((standardTruncation R).truncGE a).map
    (((standardTruncation R).natTransTruncLEOfLE (b-1) (c-1) (by omega)).app D)

def windowProjection (D : DerivedMHS R) (a b c : ℤ) (h : a ≤ b) :
    truncationWindow R D a c ⟶ truncationWindow R D b c :=
  ((standardTruncation R).natTransTruncGEOfLE a b h).app
    (((standardTruncation R).truncLE (c-1)).obj D)

/-- The distinguished triangles of the actual truncation windows fix
the long exact sequence from which the derived spectral sequence is made. -/
theorem exists_windowTriangle (D : DerivedMHS R) (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ δ : truncationWindow R D b c ⟶ (truncationWindow R D a b)⟦(1 : ℤ)⟧,
      Triangle.mk (windowInclusion R D a b c hbc)
        (windowProjection R D a b c hab) δ ∈ distTriang (DerivedMHS R) := by
  sorry

structure PostnikovSpectralObject (U : TateZeroObject R) (D : DerivedMHS R) where
  spectral : Abelian.SpectralObject AddCommGrpCat EInt
  windowIso : ∀ (a b : ℤ) (h : a ≤ b) (n : ℤ),
    (spectral.H n).obj (ComposableArrows.mk₁
      (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using h))) ≅
      AddCommGrpCat.of (derivedHom R U (truncationWindow R D a b) n)
  inclusion_agrees : ∀ (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (n : ℤ),
    let f : (a : EInt) ⟶ (b : EInt) := homOfLE (by simpa using hab)
    let g : (b : EInt) ⟶ (c : EInt) := homOfLE (by simpa using hbc)
    (spectral.H n).map (ComposableArrows.twoδ₂Toδ₁ f g
      (homOfLE (by simpa using hab.trans hbc)) (Subsingleton.elim _ _)) ≫
        (windowIso a c (hab.trans hbc) n).hom =
      (windowIso a b hab n).hom ≫
        AddCommGrpCat.ofHom (derivedHomMap R U (windowInclusion R D a b c hbc) n)
  projection_agrees : ∀ (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (n : ℤ),
    let f : (a : EInt) ⟶ (b : EInt) := homOfLE (by simpa using hab)
    let g : (b : EInt) ⟶ (c : EInt) := homOfLE (by simpa using hbc)
    (spectral.H n).map (ComposableArrows.twoδ₁Toδ₀ f g
      (homOfLE (by simpa using hab.trans hbc)) (Subsingleton.elim _ _)) ≫
        (windowIso b c hbc n).hom =
      (windowIso a c (hab.trans hbc) n).hom ≫
        AddCommGrpCat.ofHom (derivedHomMap R U (windowProjection R D a b c hab) n)
  connecting_agrees : ∀ (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (n : ℤ),
    let f : (a : EInt) ⟶ (b : EInt) := homOfLE (by simpa using hab)
    let g : (b : EInt) ⟶ (c : EInt) := homOfLE (by simpa using hbc)
    ∃ δ : truncationWindow R D b c ⟶ (truncationWindow R D a b)⟦(1 : ℤ)⟧,
      (Triangle.mk (windowInclusion R D a b c hbc)
        (windowProjection R D a b c hab) δ ∈ distTriang (DerivedMHS R)) ∧
      ∀ x : (spectral.H n).obj (ComposableArrows.mk₁ g),
        (windowIso a b hab (n+1)).hom (spectral.δ f g n (n+1) rfl x) =
          (windowIso b c hbc n).hom x ≫ (shiftFunctor (DerivedMHS R) n).map δ ≫
            (shiftFunctorAdd' (DerivedMHS R) (1 : ℤ) n (n+1) (by omega)).inv.app
              (truncationWindow R D a b)
  abutment : ∀ n : ℤ, (spectral.H n).obj (ComposableArrows.mk₁
    (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≅ AddCommGrpCat.of (derivedHom R U D n)

theorem exists_postnikovSpectralObject (U : TateZeroObject R) (D : DerivedMHS R) :
    Nonempty (PostnikovSpectralObject R U D) := by
  sorry

theorem hyperExt_secondPage (U : TateZeroObject R) (D : DerivedMHS R)
    (S : PostnikovSpectralObject R U D) (p : ℕ) (q : ℤ) :
    Nonempty ((S.spectral.E₂SpectralSequence.page 2).X ((p : ℤ), q) ≅
      AddCommGrpCat.of (Abelian.Ext U.object (derivedCohomology R D q) p)) := by
  sorry

def cohomologyShiftIso (D : DerivedMHS R) (n : ℤ) :
    derivedCohomology R (D⟦n⟧) 0 ≅ derivedCohomology R D n :=
  ((DerivedCategory.homologyFunctor (MHSCat.{0} R) 0).shiftIso n 0 n (by omega)).app D

/-- The right edge in (III–17) uses the standard shift isomorphism
and degree-zero cohomology of the actual shifted derived morphism. -/
def rightEdge (U : TateZeroObject R) (D : DerivedMHS R) (n : ℤ) :
    derivedHom R U D n →+ (U.object ⟶ derivedCohomology R D n) where
  toFun h := ((DerivedCategory.singleFunctorCompHomologyFunctorIso (MHSCat.{0} R) 0).app U.object).inv ≫
    (DerivedCategory.homologyFunctor (MHSCat.{0} R) 0).map h ≫ (cohomologyShiftIso R D n).hom
  map_zero' := by simp
  map_add' := by simp [Preadditive.add_comp, Preadditive.comp_add]

def abutmentFiltration (U : TateZeroObject R) (D : DerivedMHS R) (a n : ℤ) :
    AddSubgroup (derivedHom R U D n) :=
  (derivedHomMap R U (((standardTruncation R).truncLEι a).app D) n).range

abbrev abutmentGraded (U : TateZeroObject R) (D : DerivedMHS R) (q n : ℤ) :=
  (abutmentFiltration R U D q n) ⧸
    (abutmentFiltration R U D (q-1) n).comap (abutmentFiltration R U D q n).subtype

/-- Bounded cohomological support gives convergence to the filtration
by the actual Postnikov images, not just an unrelated abutment group. -/
theorem hyperExt_converges (U : TateZeroObject R) (D : DerivedMHS R)
    (S : PostnikovSpectralObject R U D)
    (hb : ∃ a b : ℤ, ∀ q : ℤ, (q < a ∨ b < q) → IsZero (derivedCohomology R D q)) :
    (∀ n : ℤ, ∃ a b : ℤ,
      (∀ q < a, abutmentFiltration R U D q n = ⊥) ∧
      (∀ q, b ≤ q → abutmentFiltration R U D q n = ⊤)) ∧
    ∃ (r₀ : ℤ) (h₀ : 2 ≤ r₀), ∀ (r : ℤ) (hr : r₀ ≤ r), ∀ p q : ℤ,
      Nonempty ((S.spectral.E₂SpectralSequence.page r (h₀.trans hr)).X (p,q) ≅
        AddCommGrpCat.of (abutmentGraded R U D q (p+q))) := by
  sorry

theorem hyperExt_negativeColumn (U : TateZeroObject R) (D : DerivedMHS R)
    (S : PostnikovSpectralObject R U D) (p q : ℤ) (hp : p < 0) :
    IsZero ((S.spectral.E₂SpectralSequence.page 2).X (p,q)) := by
  sorry

/-- A concrete source for the two edges, with the inclusion obtained
by the actual map from the `≤ n−1` truncation. -/
theorem postnikov_twoEdges (hR : IntegralOrFieldCoeff R) (U : TateZeroObject R)
    (D : DerivedMHS R)
    (hb : ∃ a b : ℤ, ∀ q : ℤ, (q < a ∨ b < q) → IsZero (derivedCohomology R D q)) (n : ℤ) :
    ∃ (e₁ : Abelian.Ext U.object (derivedCohomology R D (n-1)) 1 ≃+
        derivedHom R U (((standardTruncation R).truncLE (n-1)).obj D) n),
      let i := (derivedHomMap R U (((standardTruncation R).truncLEι (n-1)).app D) n).comp e₁.toAddMonoidHom
      Function.Injective i ∧ Function.Exact i (rightEdge R U D n) ∧
        Function.Surjective (rightEdge R U D n) := by
  sorry

/-- The absolute comparison for the marked complex uses a single
derived object, its cohomology, and its actual postnikov filtration. -/
structure AbsoluteDerivedComparison (U : TateZeroObject R)
    (H : GeneralCoefficientMixedHodgeComplex R) (T : NormalizedAbsoluteTent R H) where
  object : DerivedMHS R
  cohomologyIso : ∀ n : ℤ, derivedCohomology R object n ≅ hodgeCohomologyObject R H n
  comparison : ∀ n : ℤ,
    NormalizedAbsoluteTent.absoluteHodgeCohomology R H T n ≃+ derivedHom R U object n

def absoluteRightEdge {U : TateZeroObject R} {H : GeneralCoefficientMixedHodgeComplex R}
    {T : NormalizedAbsoluteTent R H} (P : AbsoluteDerivedComparison R U H T) (n : ℤ) :
    NormalizedAbsoluteTent.absoluteHodgeCohomology R H T n →+
      (U.object ⟶ hodgeCohomologyObject R H n) :=
  (Preadditive.rightComp _ (P.cohomologyIso n).hom).comp
    ((rightEdge R U P.object n).comp (P.comparison n).toAddMonoidHom)

def absoluteFiltration {U : TateZeroObject R} {H : GeneralCoefficientMixedHodgeComplex R}
    {T : NormalizedAbsoluteTent R H} (P : AbsoluteDerivedComparison R U H T) (a n : ℤ) :
    AddSubgroup (NormalizedAbsoluteTent.absoluteHodgeCohomology R H T n) :=
  (abutmentFiltration R U P.object a n).comap (P.comparison n).toAddMonoidHom

abbrev absoluteGraded {U : TateZeroObject R} {H : GeneralCoefficientMixedHodgeComplex R}
    {T : NormalizedAbsoluteTent R H} (P : AbsoluteDerivedComparison R U H T) (q n : ℤ) :=
  (absoluteFiltration R P q n) ⧸
    (absoluteFiltration R P (q-1) n).comap (absoluteFiltration R P q n).subtype

/-- The full spectral sequence for an arbitrary mixed Hodge complex,
with the absolute comparison cone as its abutment, the actual Postnikov
filtration, and the two edges of (III–17). -/
structure AbsoluteHyperExtSpectralSequence (U : TateZeroObject R)
    (H : GeneralCoefficientMixedHodgeComplex R) where
  tent : NormalizedAbsoluteTent R H
  derived : AbsoluteDerivedComparison R U H tent
  postnikov : PostnikovSpectralObject R U derived.object
  secondPage : ∀ (p : ℕ) (q : ℤ),
    Nonempty ((postnikov.spectral.E₂SpectralSequence.page 2).X ((p : ℤ),q) ≅
      AddCommGrpCat.of (hyperExtE2 R U H p q))
  convergence : ∃ (r₀ : ℤ) (h₀ : 2 ≤ r₀), ∀ (r : ℤ) (hr : r₀ ≤ r), ∀ p q : ℤ,
    Nonempty ((postnikov.spectral.E₂SpectralSequence.page r (h₀.trans hr)).X (p,q) ≅
      AddCommGrpCat.of (ULift.{1} (absoluteGraded R derived q (p+q))))
  edges : ∀ n : ℤ, AbsoluteHodgeHyperExtShortExact R U H tent n
  projection_actual : ∀ n, (edges n).projection = absoluteRightEdge R derived n
  inclusion_filtration : ∀ n, (edges n).inclusion.range = absoluteFiltration R derived (n-1) n

theorem absolute_hyperExt_spectralSequence (hR : IntegralOrFieldCoeff R)
    (U : TateZeroObject R) (H : GeneralCoefficientMixedHodgeComplex R)
    (hb : ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → IsZero (H.source.complex.homology n))
    (hp : WeightGradedPolarizable R H) :
    Nonempty (AbsoluteHyperExtSpectralSequence R U H) := by
  sorry

theorem marked_hyperExt (U : TateZeroObject R) (C : CochainComplex (MHSCat.{0} R) ℤ)
    (hboundedBelow : ∃ a : ℤ, C.IsStrictlyGE a)
    (hboundedAbove : ∃ b : ℤ, C.IsStrictlyLE b)
    (hpol : ∀ i m : ℤ,
      Nonempty (FieldPolarization ((C.X i).hodge.fieldHodge.gradedPure m))) :
    ∃ (H : GeneralCoefficientMixedHodgeComplex R) (T : NormalizedAbsoluteTent R H)
      (P : AbsoluteDerivedComparison R U H T),
      Nonempty (CoefficientMarkingPresentation R C H T) ∧
      P.object = DerivedCategory.Q.obj C ∧
      Nonempty (PostnikovSpectralObject R U P.object) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05.HyperExt
