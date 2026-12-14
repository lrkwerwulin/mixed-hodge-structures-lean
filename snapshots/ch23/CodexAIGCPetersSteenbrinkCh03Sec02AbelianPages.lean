import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Exact

/-! The spectral pages in 3.11–3.12 in an arbitrary abelian category.
Cycles use the actual pullback of a weight step, and pages are the
cokernels of the intersections with the actual boundaries. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_02.AbelianPages

open CategoryTheory CategoryTheory.Limits

variable {A : Type*} [Category A] [Abelian A]

private def termSubobject {C : CochainComplex A ℤ} (P : Subobject C) (n : ℤ) : Subobject (C.X n) :=
  imageSubobject (P.arrow.f n)

structure FilteredCochain where
  complex : CochainComplex A ℤ
  step : ℤ → Subobject complex
  monotone : Monotone step

namespace FilteredCochain

variable (C : FilteredCochain (A := A))

def weight (a n : ℤ) : Subobject (C.complex.X n) := termSubobject (C.step a) n

def IsBiregular : Prop :=
  ∀ n : ℤ, (∃ a : ℤ, C.weight a n = ⊥) ∧ (∃ b : ℤ, C.weight b n = ⊤)

def cycles (r : ℕ) (a n : ℤ) : Subobject (C.complex.X n) :=
  C.weight a n ⊓ (Subobject.pullback (C.complex.d n (n+1))).obj (C.weight (a-r) (n+1))

def boundaries (r : ℕ) (a n : ℤ) : Subobject (C.complex.X n) :=
  C.weight (a-1) n ⊔ imageSubobject ((C.weight (a+r-1) (n-1)).arrow ≫ C.complex.d (n-1) n)

private def pageDenominator (r : ℕ) (a n : ℤ) : Subobject (C.cycles r a n : A) :=
  (Subobject.pullback (C.cycles r a n).arrow).obj (C.boundaries r a n)

def page (r : ℕ) (a n : ℤ) : A := cokernel (C.pageDenominator r a n).arrow

def classMap (r : ℕ) (a n : ℤ) : (C.cycles r a n : A) ⟶ C.page r a n :=
  cokernel.π (C.pageDenominator r a n).arrow

/-- The page morphism of an ambient arrow is induced by its factorization
on the cycle subobject and descends through the page denominator. -/
private def pageMapOn {D : FilteredCochain (A := A)} {r : ℕ} {a n b m : ℤ}
    (f : C.complex.X n ⟶ D.complex.X m)
    (hZ : (D.cycles r b m).Factors ((C.cycles r a n).arrow ≫ f))
    (hB : (C.pageDenominator r a n).arrow ≫
      (D.cycles r b m).factorThru ((C.cycles r a n).arrow ≫ f) hZ ≫ D.classMap r b m = 0) :
    C.page r a n ⟶ D.page r b m :=
  cokernel.desc _ ((D.cycles r b m).factorThru ((C.cycles r a n).arrow ≫ f) hZ ≫
    D.classMap r b m) (by simpa only [Category.assoc] using hB)

def pageDifferential (r : ℕ) (a n : ℤ) : C.page r a n ⟶ C.page r (a-r) (n+1) :=
  C.pageMapOn (C.complex.d n (n+1)) (by sorry) (by sorry)

def pageIncoming (r : ℕ) (a n : ℤ) : C.page r (a+r) (n-1) ⟶ C.page r a n :=
  C.pageDifferential r (a+r) (n-1) ≫ eqToHom (by
    rw [show a+(r : ℤ)-r=a by omega, show n-1+1=n by omega])

def pageShortComplex (r : ℕ) (a n : ℤ) : ShortComplex A :=
  ShortComplex.mk (C.pageIncoming r a n) (C.pageDifferential r a n) (by sorry)

private def nextCyclesToPage (r : ℕ) (a n : ℤ) : (C.cycles (r+1) a n : A) ⟶ C.page r a n :=
  Subobject.ofLE _ _ (by sorry) ≫ C.classMap r a n

private def nextCyclesToHomology (r : ℕ) (a n : ℤ) :
    (C.cycles (r+1) a n : A) ⟶ (C.pageShortComplex r a n).homology :=
  (C.pageShortComplex r a n).liftCycles (C.nextCyclesToPage r a n) (by sorry) ≫
    (C.pageShortComplex r a n).homologyπ

/-- The usual page recursion, calibrated by the actual cycle class. -/
theorem exists_pageRecursion (r : ℕ) (a n : ℤ) :
    ∃! e : C.page (r+1) a n ≅ (C.pageShortComplex r a n).homology,
      C.classMap (r+1) a n ≫ e.hom = C.nextCyclesToHomology r a n := by
  sorry

def pageRecursion (r : ℕ) (a n : ℤ) := Classical.choose (C.exists_pageRecursion r a n)

def restrictTo (P : Subobject C.complex) : FilteredCochain (A := A) where
  complex := P
  step a := (Subobject.pullback P.arrow).obj (C.step a)
  monotone := by sorry

def quotientBy (P : Subobject C.complex) : FilteredCochain (A := A) where
  complex := cokernel P.arrow
  step a := imageSubobject ((C.step a).arrow ≫ cokernel.π P.arrow)
  monotone := by sorry

/-- The two page maps are induced by the genuine subcomplex inclusion
and the genuine quotient map on the original complexes. -/
def subcomplexPageMap (P : Subobject C.complex) (r : ℕ) (a n : ℤ) :
    (C.restrictTo P).page r a n ⟶ C.page r a n :=
  (C.restrictTo P).pageMapOn (P.arrow.f n) (by sorry) (by sorry)

def quotientPageMap (P : Subobject C.complex) (r : ℕ) (a n : ℤ) :
    C.page r a n ⟶ (C.quotientBy P).page r a n :=
  C.pageMapOn ((cokernel.π P.arrow).f n) (by sorry) (by sorry)

end FilteredCochain

structure BifilteredCochain extends FilteredCochain (A := A) where
  hodge : ℤ → Subobject complex
  antitone : Antitone hodge

namespace BifilteredCochain

variable (C : BifilteredCochain (A := A))

def directStep (r : ℕ) (a n p : ℤ) : Subobject (C.page r a n) :=
  imageSubobject (C.subcomplexPageMap (C.hodge p) r a n)

def dualDirectStep (r : ℕ) (a n p : ℤ) : Subobject (C.page r a n) :=
  kernelSubobject (C.quotientPageMap (C.hodge p) r a n)

/-- Begin with the filtration on E₀ and take the actual induced
filtration on the homology giving the next page at every step. -/
def inductiveStep (r : ℕ) (a n p : ℤ) : Subobject (C.page r a n) :=
  Nat.rec (motive := fun j => Subobject (C.page j a n))
    (C.directStep 0 a n p)
    (fun j prior =>
      let S := C.pageShortComplex j a n
      let P := (Subobject.pullback S.iCycles).obj prior
      imageSubobject (P.arrow ≫ S.homologyπ ≫ (C.pageRecursion j a n).inv))
    r

def PageDifferentialStrict (r : ℕ) : Prop :=
  ∀ a n p : ℤ, imageSubobject ((C.inductiveStep r a n p).arrow ≫ C.pageDifferential r a n) =
    imageSubobject (C.pageDifferential r a n) ⊓ C.inductiveStep r (a-r) (n+1) p

theorem lemma_3_11_1 (r : ℕ) (hr : r ≤ 1) (a n p : ℤ) :
    C.directStep r a n p = C.inductiveStep r a n p ∧
      C.inductiveStep r a n p = C.dualDirectStep r a n p := by
  sorry

theorem lemma_3_11_2 (r : ℕ) (a n p : ℤ) :
    C.directStep r a n p ≤ C.inductiveStep r a n p ∧
      C.inductiveStep r a n p ≤ C.dualDirectStep r a n p := by
  sorry

def pageFiltrationSequence (r : ℕ) (a n p : ℤ) : ShortComplex A :=
  ShortComplex.mk (C.subcomplexPageMap (C.hodge p) r a n)
    (C.quotientPageMap (C.hodge p) r a n) (by sorry)

/-- Formula (III–7) and equality of the actual three filtration steps. -/
theorem theorem_3_12_1 (hW : C.IsBiregular) (r₀ r : ℕ) (h : ∀ j ≤ r₀, C.PageDifferentialStrict j)
    (hr : r ≤ r₀+1) (a n p : ℤ) :
    (C.pageFiltrationSequence r a n p).ShortExact ∧
      C.directStep r a n p = C.inductiveStep r a n p ∧
      C.inductiveStep r a n p = C.dualDirectStep r a n p := by
  sorry

private def stableCycles (a n : ℤ) : Subobject (C.complex.X n) :=
  C.weight a n ⊓ kernelSubobject (C.complex.d n (n+1))

private def stableBoundaries (a n : ℤ) : Subobject (C.complex.X n) :=
  C.weight (a-1) n ⊔ imageSubobject (C.complex.d (n-1) n)

def cohomologyWeight (a n : ℤ) : Subobject (C.complex.homology n) :=
  imageSubobject (HomologicalComplex.homologyMap (C.step a).arrow n)

private def cohomologyWeightInclusion (a n : ℤ) :
    (C.cohomologyWeight (a-1) n : A) ⟶ (C.cohomologyWeight a n : A) :=
  Subobject.ofLE _ _ (by sorry)

def cohomologyWeightGrade (a n : ℤ) : A := cokernel (C.cohomologyWeightInclusion a n)

def cohomologyHodgeOnWeightGrade (a n p : ℤ) : Subobject (C.cohomologyWeightGrade a n) :=
  let F := imageSubobject (HomologicalComplex.homologyMap (C.hodge p).arrow n)
  let P := (Subobject.pullback (C.cohomologyWeight a n).arrow).obj F
  imageSubobject (P.arrow ≫ cokernel.π (C.cohomologyWeightInclusion a n))

private def stableCycleToWeightGrade (a n : ℤ) : (C.stableCycles a n : A) ⟶ C.cohomologyWeightGrade a n :=
  let S := C.complex.sc' (n-1) n (n+1)
  let cycle := S.liftCycles (C.stableCycles a n).arrow (by sorry)
  let q := C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)
  let cls := cycle ≫ S.homologyπ ≫ q.inv
  (C.cohomologyWeight a n).factorThru cls (by sorry) ≫ cokernel.π (C.cohomologyWeightInclusion a n)

/-- The E∞ identification is the one obtained by using the same cycle
in the original complex and passing to its weight-graded cohomology. -/
theorem exists_stablePageComparison (hW : C.IsBiregular) (a n : ℤ) :
    ∃ N : ℕ, ∀ r ≥ N,
      ∃ (hZ : C.cycles r a n = C.stableCycles a n),
        C.boundaries r a n = C.stableBoundaries a n ∧
        ∃! e : C.page r a n ≅ C.cohomologyWeightGrade a n,
          C.classMap r a n ≫ e.hom = eqToHom (congrArg (fun P : Subobject (C.complex.X n) => (P : A)) hZ) ≫
            C.stableCycleToWeightGrade a n := by
  sorry

def pulledBackCohomologyHodge (r : ℕ) (a n p : ℤ)
    (e : C.page r a n ≅ C.cohomologyWeightGrade a n) : Subobject (C.page r a n) :=
  (Subobject.pullback e.hom).obj (C.cohomologyHodgeOnWeightGrade a n p)

theorem lemma_3_11_3 (r : ℕ) (a n p : ℤ) (hZ : C.cycles r a n = C.stableCycles a n)
    (hB : C.boundaries r a n = C.stableBoundaries a n)
    (e : C.page r a n ≅ C.cohomologyWeightGrade a n)
    (he : C.classMap r a n ≫ e.hom = eqToHom (congrArg (fun P : Subobject (C.complex.X n) => (P : A)) hZ) ≫
      C.stableCycleToWeightGrade a n) :
    C.directStep r a n p ≤ C.pulledBackCohomologyHodge r a n p e ∧
      C.pulledBackCohomologyHodge r a n p e ≤ C.dualDirectStep r a n p := by
  sorry

theorem theorem_3_12_2 (hW : C.IsBiregular) (h : ∀ r, C.PageDifferentialStrict r)
    (r : ℕ) (a n p : ℤ) (hZ : C.cycles r a n = C.stableCycles a n)
    (hB : C.boundaries r a n = C.stableBoundaries a n)
    (e : C.page r a n ≅ C.cohomologyWeightGrade a n)
    (he : C.classMap r a n ≫ e.hom = eqToHom (congrArg (fun P : Subobject (C.complex.X n) => (P : A)) hZ) ≫
      C.stableCycleToWeightGrade a n) :
    C.directStep r a n p = C.pulledBackCohomologyHodge r a n p e ∧
      C.inductiveStep r a n p = C.pulledBackCohomologyHodge r a n p e ∧
      C.dualDirectStep r a n p = C.pulledBackCohomologyHodge r a n p e := by
  sorry

def hodgeAsWeight : FilteredCochain (A := A) where
  complex := C.complex
  step a := C.hodge (-a)
  monotone := by
    intro a b hab
    exact C.antitone (by omega)

theorem theorem_3_12_3_F_degenerates (hW : C.IsBiregular) (h : ∀ r, C.PageDifferentialStrict r)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) : C.hodgeAsWeight.pageDifferential r a n = 0 := by
  sorry

private def hodgeGradeInclusion (r : ℕ) (a n p : ℤ) :
    (C.inductiveStep r a n (p+1) : A) ⟶ (C.inductiveStep r a n p : A) :=
  Subobject.ofLE _ _ (by sorry)

def hodgeGradeOfPage (r : ℕ) (a n p : ℤ) : A := cokernel (C.hodgeGradeInclusion r a n p)

def filteredHodgeGrade (p : ℤ) : FilteredCochain (A := A) :=
  (C.restrictTo (C.hodge p)).quotientBy ((Subobject.pullback (C.hodge p).arrow).obj (C.hodge (p+1)))

private def pageToHodgeGrade (r : ℕ) (a n p : ℤ) :=
  (C.restrictTo (C.hodge p)).quotientPageMap
    ((Subobject.pullback (C.hodge p).arrow).obj (C.hodge (p+1))) r a n

private def pageToInductiveStep (r : ℕ) (a n p : ℤ) :=
  (C.inductiveStep r a n p).factorThru (C.subcomplexPageMap (C.hodge p) r a n) (by sorry)

def hodgeGradeDifferential (r : ℕ) (a n p : ℤ) :
    C.hodgeGradeOfPage r a n p ⟶ C.hodgeGradeOfPage r (a-r) (n+1) p :=
  let d := (C.inductiveStep r (a-r) (n+1) p).factorThru
    ((C.inductiveStep r a n p).arrow ≫ C.pageDifferential r a n) (by sorry)
  cokernel.desc (C.hodgeGradeInclusion r a n p)
    (d ≫ cokernel.π (C.hodgeGradeInclusion r (a-r) (n+1) p)) (by sorry)

theorem theorem_3_12_3_gradedPages (hW : C.IsBiregular) (h : ∀ r, C.PageDifferentialStrict r) (r : ℕ) (p : ℤ) :
    ∃ e : ∀ a n : ℤ, C.hodgeGradeOfPage r a n p ≅ (C.filteredHodgeGrade p).page r a n,
      (∀ a n, C.pageToInductiveStep r a n p ≫ cokernel.π (C.hodgeGradeInclusion r a n p) ≫
        (e a n).hom = C.pageToHodgeGrade r a n p) ∧
      ∀ a n, C.hodgeGradeDifferential r a n p ≫ (e (a-r) (n+1)).hom =
        (e a n).hom ≫ (C.filteredHodgeGrade p).pageDifferential r a n := by
  sorry

end BifilteredCochain
end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_02.AbelianPages
