import CodexAIGCPetersSteenbrinkCh03Complete

/-! The induction assertions, canonical squares and cohomology
sequence used in the proofs of 3.11--3.12, in an actual abelian category. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Spectral
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_02.AbelianPages
variable {A : Type*} [Category A] [Abelian A] (C : BifilteredCochain (A := A))

def termOf (P : Subobject C.complex) (n : ℤ) : Subobject (C.complex.X n) :=
  imageSubobject (P.arrow.f n)

def successorStep (r : ℕ) (a n : ℤ) (P : Subobject (C.page r a n)) :
    Subobject (C.page (r+1) a n) :=
  let S := C.pageShortComplex r a n
  let Q := (Subobject.pullback S.iCycles).obj P
  imageSubobject (Q.arrow ≫ S.homologyπ ≫ (C.pageRecursion r a n).inv)

theorem p3_11_direct_differential (r : ℕ) (a n p : ℤ) :
    imageSubobject ((C.directStep r a n p).arrow ≫ C.pageDifferential r a n) ≤
      C.directStep r (a-r) (n+1) p := by sorry

theorem p3_11_dual_differential (r : ℕ) (a n p : ℤ) :
    imageSubobject ((C.dualDirectStep r a n p).arrow ≫ C.pageDifferential r a n) ≤
      C.dualDirectStep r (a-r) (n+1) p := by sorry

/-- The five inclusions in the induction paragraph, including the
two intermediate induced filtrations G and G*. -/
theorem p3_11_successor_sandwich (r : ℕ) (a n p : ℤ) :
    C.directStep (r+1) a n p ≤ successorStep C r a n (C.directStep r a n p) ∧
    successorStep C r a n (C.directStep r a n p) ≤ C.inductiveStep (r+1) a n p ∧
    C.inductiveStep (r+1) a n p ≤ successorStep C r a n (C.dualDirectStep r a n p) ∧
    successorStep C r a n (C.dualDirectStep r a n p) ≤ C.dualDirectStep (r+1) a n p := by sorry

theorem p3_12_subcomplex_naturality (P : Subobject C.complex) (r : ℕ) (a n : ℤ) :
    (C.restrictTo P).pageDifferential r a n ≫ C.subcomplexPageMap P r (a-r) (n+1) =
      C.subcomplexPageMap P r a n ≫ C.pageDifferential r a n := by sorry

theorem p3_12_quotient_naturality (P : Subobject C.complex) (r : ℕ) (a n : ℤ) :
    C.pageDifferential r a n ≫ C.quotientPageMap P r (a-r) (n+1) =
      C.quotientPageMap P r a n ≫ (C.quotientBy P).pageDifferential r a n := by sorry

theorem p3_12_induction (hW : C.IsBiregular) (r : ℕ)
    (hs : ∀ j ≤ r, C.PageDifferentialStrict j) (a n p : ℤ) :
    Mono (C.subcomplexPageMap (C.hodge p) (r+1) a n) ∧
      imageSubobject (C.subcomplexPageMap (C.hodge p) (r+1) a n) =
        C.inductiveStep (r+1) a n p := by sorry

/-- The image/kernel intersection identity that prevents new kernel
classes from appearing on passing from E_r to E_(r+1). -/
theorem p3_12_boundary_intersection (r : ℕ) (hs : C.PageDifferentialStrict r)
    (a n p : ℤ) (hF : C.directStep r a n p = C.inductiveStep r a n p)
    (hF' : C.directStep r (a-r) (n+1) p = C.inductiveStep r (a-r) (n+1) p) :
    imageSubobject ((C.directStep r a n p).arrow ≫ C.pageDifferential r a n) =
      imageSubobject (C.pageDifferential r a n) ⊓ C.directStep r (a-r) (n+1) p := by sorry

def cohomologyFiltrationSequence (p n : ℤ) : ShortComplex A :=
  ShortComplex.mk (HomologicalComplex.homologyMap (C.hodge p).arrow n)
    (HomologicalComplex.homologyMap (cokernel.π (C.hodge p).arrow) n) (by sorry)

theorem p3_12_cohomology_exact (hW : C.IsBiregular)
    (hs : ∀ r, C.PageDifferentialStrict r) (p n : ℤ) :
    (cohomologyFiltrationSequence C p n).ShortExact := by sorry

/-- The last paragraph of 3.12: a boundary lying in F^p is already
the boundary of a cochain in F^p. This is actual cochain strictness. -/
theorem p3_12_cochain_strict (hW : C.IsBiregular)
    (hs : ∀ r, C.PageDifferentialStrict r) (p n : ℤ) :
    imageSubobject ((termOf C (C.hodge p) n).arrow ≫ C.complex.d n (n+1)) =
      imageSubobject (C.complex.d n (n+1)) ⊓ termOf C (C.hodge p) (n+1) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Spectral
