import CodexAIGCSec02ResidueNormalAnnihilation

/-! Ordered changes of normal directions in the actual residue formula.
Tangential corrections disappear, and scaling the normals multiplies the
value by the product of the diagonal factors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open scoped BigOperators

namespace CodexAIGC.Sec02ResidueNormalAnnihilation

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw
open AlternatingCoordinateExpansion ComplexAlternatingWedge TopologicalSpace

set_option maxHeartbeats 480000 in
private theorem ordered_directions {d m q : ℕ} (F : ComplexAlternatingWedge.Alt (m+q) (E d))
    (ι : Fin m → Fin d)
    (annihilates : ∀ j (v : Fin (m+q) → E d), (∀ i, v i (ι j) = 0) → F v = 0)
    (N N' : Fin m → E d) (T : Fin q → E d) (s : Fin m → ℂ)
    (hN : ∀ i j, i ≠ j → N i (ι j) = 0)
    (hD : ∀ i j, (N' i - s i • N i) (ι j) = 0)
    (hT : ∀ i j, T i (ι j) = 0) :
    F (Fin.addCases N' T) = (∏ i, s i) • F (Fin.addCases N T) := by
  classical
  let P : Fin (m+q) → E d := Fin.addCases (fun i => s i • N i) T
  let Q : Fin (m+q) → E d := Fin.addCases (fun i => N' i - s i • N i) (fun _ => 0)
  have hsum : Fin.addCases N' T = P + Q := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp [P, Q, Pi.add_apply]
    · simp [P, Q, Pi.add_apply]
  have hp (u : Finset (Fin (m+q))) (hu : u ≠ Finset.univ) : F (u.piecewise P Q) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, k ∉ u := by
      by_contra! h
      exact hu (Finset.eq_univ_of_forall h)
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) k hk
    · apply annihilates j
      intro l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · by_cases hi : Fin.castAdd q i ∈ u
        · have hij : i ≠ j := fun hij => hj (hij ▸ hi)
          simp [Finset.piecewise, hi, P, hN i j hij]
        · simpa [Finset.piecewise, hi, Q] using hD i j
      · by_cases hi : Fin.natAdd m i ∈ u
        · simp [Finset.piecewise, hi, P, hT i j]
        · simp [Finset.piecewise, hi, Q]
    · exact F.toAlternatingMap.map_coord_zero (Fin.natAdd m j) (by simp [Finset.piecewise, hj, Q])
  have hpq : F (P + Q) = F P := by
    change F.toAlternatingMap (P + Q) = F.toAlternatingMap P
    rw [AlternatingMap.map_add_univ]
    calc
      _ = F.toAlternatingMap ((Finset.univ : Finset (Fin (m+q))).piecewise P Q) :=
        Finset.sum_eq_single (Finset.univ : Finset (Fin (m+q))) (fun u _ hu => hp u hu)
          (fun hu => (hu (Finset.mem_univ _)).elim)
      _ = _ := by congr 1; funext i; simp [Finset.piecewise]
  let scale : Fin (m+q) → ℂ := Fin.addCases s (fun _ => 1)
  let vectors : Fin (m+q) → E d := Fin.addCases N T
  have hs : P = fun k => scale k • vectors k := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [P,scale,vectors]
  rw [hsum, hpq, hs, ContinuousAlternatingMap.map_smul_univ, Fin.prod_univ_add]
  simp [scale, vectors]

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
variable {a : LogarithmicForm D V (I.card+q)} {y : (intersectionModel D I).analytic.space}

theorem change_normal_vectors (b : LocalNumerator D I q V a y)
    (N' : Fin I.card → Coordinates X) (T : Fin q → Coordinates X) (s : Fin I.card → ℂ)
    (hD : ∀ i j, (N' i - s i • (Pi.single
      (Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i) 1 : Coordinates X))
      (Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) j) = 0)
    (hT : ∀ i j, T i (Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) j) = 0) :
    let F := b.numerator.val b.chart.adapted.chart
      (b.chart.adapted.chart.val ((intersectionModel D I).map y))
    F (Fin.addCases N' T) = (∏ i, s i) •
      F (Fin.addCases
        (fun i => Pi.single (Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i) 1) T) := by
  let normal (i : Fin I.card) : Fin X.dimension :=
    Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i
  let N (i : Fin I.card) : Coordinates X := Pi.single (normal i) 1
  let F := b.numerator.val b.chart.adapted.chart
    (b.chart.adapted.chart.val ((intersectionModel D I).map y))
  have hi : Function.Injective normal := fun i j h => Fin.ext (congrArg (fun k : Fin X.dimension => k.val) h)
  have hN (i j : Fin I.card) (hij : i ≠ j) : N i (normal j) = 0 :=
    Pi.single_eq_of_ne (fun h => hij (hi h.symm)) _
  exact ordered_directions F normal (vanishes_on_tangent_tuple b) N N' T s hN hD hT

#print axioms change_normal_vectors

end CodexAIGC.Sec02ResidueNormalAnnihilation
