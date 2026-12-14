import CodexAIGCSec02ResidueChangeNormal
import CodexAIGCSec02ResidueNumeratorChartChange
import CodexAIGCSec02ResidueOrderedChartRatios
import CodexAIGCSec02ResidueStratumTangents

/-! Local values in the actual pointwise residue law are independent of
the chart and the holomorphic numerator used to compute them. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace
open scoped BigOperators

namespace CodexAIGC.Sec02ResidueCoordinateIndependence

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
variable {a : LogarithmicForm D V (I.card+q)} {y : (intersectionModel D I).analytic.space}

private abbrev M := (intersectionModel D I).analytic
private abbrev c (b : LocalNumerator D I q V a y) := b.chart.adapted.chart

private abbrev normal (b : LocalNumerator D I q V a y) (i : Fin I.card) : Fin X.dimension :=
  Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i

private abbrev standard (b : LocalNumerator D I q V a y) (i : Fin I.card) : Coordinates X :=
  Pi.single (normal b i) 1

private abbrev tangent (b : LocalNumerator D I q V a y) (e : Chart (M (D := D) (I := I)))
    (v : Coordinates (M (D := D) (I := I))) : Coordinates X :=
  fderiv ℂ (fun z => (c b).val ((intersectionModel D I).map (e.val.symm z))) (e.val y) v

private abbrev numerator (b : LocalNumerator D I q V a y) :=
  b.numerator.val (c b) ((c b).val ((intersectionModel D I).map y))

set_option maxHeartbeats 550000 in
theorem independent (b b' : LocalNumerator D I q V a y)
    (e : Chart (M (D := D) (I := I))) (he : y ∈ e.val.source)
    (v : Fin q → Coordinates (M (D := D) (I := I))) :
    numerator b (Fin.addCases (standard b) (fun i => tangent b e (v i))) =
      numerator b' (Fin.addCases (standard b') (fun i => tangent b' e (v i))) := by
  obtain ⟨r, hr, hE, hL⟩ := Sec02ResidueOrderedChartRatios.coordinate_units b b'
  let x := (intersectionModel D I).map y
  let z₀ := (c b).val x
  let L := fderiv ℂ (fun z => (c b').val ((c b).val.symm z)) z₀
  let s (i : Fin I.card) := r i z₀
  let N' (i : Fin I.card) := L (standard b i)
  let T (i : Fin q) := tangent b e (v i)
  let T' (i : Fin q) := tangent b' e (v i)
  have hϕ (i : Fin q) : L (T i) = T' i :=
    Sec02ResidueStratumTangents.chain_rule b b' e he (v i)
  have ht (i : Fin q) (j : Fin I.card) : T' i (normal b' j) = 0 :=
    Sec02ResidueStratumTangents.normal_zero b' e he (v i) j
  have hi (d : LocalNumerator D I q V a y) : Function.Injective (normal d) :=
    fun _ _ h => Fin.ext (congrArg (fun k : Fin X.dimension => k.val) h)
  have hd (i j : Fin I.card) : (N' i - s i • standard b' i) (normal b' j) = 0 := by
    change L (standard b i) (normal b' j) - s i * standard b' i (normal b' j) = 0
    have hpoint : L (standard b i) (normal b' j) = s j * standard b i (normal b j) :=
      hL j (standard b i)
    rw [hpoint]
    by_cases h : i = j
    · subst j
      simp [standard]
    · have hn : ∀ d : LocalNumerator D I q V a y, normal d j ≠ normal d i :=
        fun d e => h ((hi d e).symm)
      simp [standard, Pi.single_eq_of_ne (hn b)]
  let w : Fin (I.card+q) → Coordinates X := Fin.addCases (standard b) T
  let w' : Fin (I.card+q) → Coordinates X := Fin.addCases N' T'
  have hvec : (fun k => L (w k)) = w' := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [w,w',N']
    · simpa [w,w'] using hϕ j
  have htr : numerator b' (fun k => L (w k)) = (∏ i, s i) * numerator b w :=
    Sec02ResidueNumeratorChartChange.transform b b' r (fun i => (hr i).1) hE w
  rw [hvec] at htr
  have hstd : numerator b' (Fin.addCases N' T') =
      (∏ i, s i) • numerator b' (Fin.addCases (standard b') T') :=
    Sec02ResidueNormalAnnihilation.change_normal_vectors b' N' T' s hd ht
  have hn : (∏ i, s i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hr i).2)
  exact mul_left_cancel₀ hn (htr.symm.trans hstd)

#print axioms independent

end CodexAIGC.Sec02ResidueCoordinateIndependence
