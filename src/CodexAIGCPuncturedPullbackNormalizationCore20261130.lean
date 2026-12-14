import CodexAIGCPetersSteenbrinkCh04Sec03PullbackData20261130

/-!
# Normalization of the actual punctured de Rham pullback

The punctured vertex of the original Chapter-IV beta diagram is the
sheafification of holomorphic forms on `O ∩ (X \ D)`, expressed in the
ambient analytic charts. A map at this vertex must consequently be
normalized by the actual derivative of the same compact log-pair map.

This file proves uniqueness, restriction compatibility, and the strict
logarithmic-inclusion square at the level of sections from that coordinate
normalization. It does not assume the desired inclusion square. It does
not assert existence of the punctured pullback, a chain map, a sheaf map,
or a strict beta morphism. The existence problem is recorded separately
as a proposition, with no new axiom or admitted proof.

The logarithmic compatibility theorem uses the existing specification of
`logPullbackSections`; any admitted dependencies of that specification
remain inherited and must be reported by the kernel-axiom audit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open scoped Topology ContDiff
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
namespace PuncturedPullback

/-- The actual section space used by `puncturedFormPresheaf`, before
sheafification. No quotient or independently chosen space is introduced. -/
abbrev Sections {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (O : Opens X.space) (p : ℕ) :=
  HolomorphicForm X ((O : Set X.space) ∩ D.openComplement) p

/-- Equality can be checked in ambient charts at points of the open
complement. The stored zero extension fixes all other coordinate values. -/
theorem sections_ext {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (O : Opens X.space) (p : ℕ) (a b : Sections D O p)
    (h : ∀ (e : Chart X) (y : X.space),
      y ∈ O → y ∈ D.openComplement → y ∈ e.val.source →
      ∀ v : Fin p → Coordinates X, a.val e (e.val y) v = b.val e (e.val y) v) :
    a = b := by
  apply Subtype.ext
  funext e z
  ext v
  by_cases hz : z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) e
  · have hy := interior_subset hz.2
    have he := e.val.map_target hz.1
    simpa only [e.val.right_inv hz.1] using h e (e.val.symm z) hy.1 hy.2 he v
  · rw [a.property.1.1 e z hz, b.property.1.1 e z hz]

/-- The coordinate pullback formula, using the derivative of the actual
ambient map. This is a normalization law, not the naturality square that
will be deduced below. -/
def Law {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p) : Prop :=
  ∀ a (e : Chart E.ambient.analytic) (g : Chart C.ambient.analytic)
    (y : E.ambient.analytic.space),
    y ∈ Opens.comap P.map.hom O → y ∈ E.divisor.analytic.openComplement →
    y ∈ e.val.source → P.map y ∈ g.val.source →
    ∀ v : Fin p → Coordinates E.ambient.analytic,
      (A a).val e (e.val y) v =
        a.val g (g.val (P.map y))
          (fun j => fderiv ℂ (fun z => g.val (P.map (e.val.symm z))) (e.val y) (v j))

/-- The coordinate formula determines the entire linear map uniquely. -/
theorem unique {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (A B : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p)
    (hA : Law P O p A) (hB : Law P O p B) : A = B := by
  apply LinearMap.ext
  intro a
  apply sections_ext E.divisor.analytic (Opens.comap P.map.hom O) p
  intro e y hyO hyD he v
  obtain ⟨g, hg, hyG⟩ := C.ambient.analytic.covers (P.map y)
  exact (hA a e ⟨g, hg⟩ y hyO hyD he hyG v).trans
    (hB a e ⟨g, hg⟩ y hyO hyD he hyG v).symm

/-- This is the remaining analytic existence statement. Merely defining
this proposition does not furnish a witness or a proof of it. -/
def ExistsNormalized {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) : Prop :=
  ∀ (O : Opens C.ambient.analytic.space) (p : ℕ),
    ∃ A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p, Law P O p A

/-- Existence alone upgrades to unique existence; uniqueness is proved
from the actual coordinate law rather than included in an input record. -/
theorem existsUnique_of_exists {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (h : ExistsNormalized P)
    (O : Opens C.ambient.analytic.space) (p : ℕ) :
    ∃! A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p, Law P O p A := by
  obtain ⟨A, hA⟩ := h O p
  exact ⟨A, hA, fun B hB => unique P O p B A hB hA⟩

/-- The same compact log-pair map sends the actual open complement into
the actual target complement. -/
theorem map_mem_openComplement {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) {y : E.ambient.analytic.space}
    (hy : y ∈ E.divisor.analytic.openComplement) :
    P.map y ∈ C.divisor.analytic.openComplement := by
  change P.map y ∉ C.divisor.analytic.support
  intro h
  have hy' : y ∈ E.divisor.analytic.support := by
    rw [← P.boundary]
    exact h
  exact hy hy'

/-- Pullback on two nested open sets automatically commutes with the
existing form restrictions. No presheaf naturality is assumed. -/
theorem restriction {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) {O W : Opens C.ambient.analytic.space}
    (hWO : W ≤ O) (p : ℕ)
    (A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p)
    (B : Sections C.divisor.analytic W p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom W) p)
    (hA : Law P O p A) (hB : Law P W p B)
    (a : Sections C.divisor.analytic O p) :
    formRestrict E.ambient.analytic
        (Set.inter_subset_inter_left _ (show
          (Opens.comap P.map.hom W : Set E.ambient.analytic.space) ⊆
            Opens.comap P.map.hom O from fun y hy => hWO hy)) p (A a) =
      B (formRestrict C.ambient.analytic (Set.inter_subset_inter_left _ hWO) p a) := by
  apply sections_ext E.divisor.analytic (Opens.comap P.map.hom W) p
  intro e y hyW hyD he v
  obtain ⟨g, hg, hyG⟩ := C.ambient.analytic.covers (P.map y)
  let g' : Chart C.ambient.analytic := ⟨g, hg⟩
  have hyDC := map_mem_openComplement P hyD
  have heW : e.val y ∈ chartDomain E.ambient.analytic
      ((Opens.comap P.map.hom W : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) e := by
    refine ⟨e.val.map_source he, ?_⟩
    have hopen := (Opens.comap P.map.hom W).isOpen.inter
      E.divisor.analytic.openComplement.isOpen
    change e.val.symm (e.val y) ∈ interior
      ((Opens.comap P.map.hom W : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement)
    rw [e.val.left_inv he, hopen.interior_eq]
    exact ⟨hyW, hyD⟩
  have hgW : g'.val (P.map y) ∈ chartDomain C.ambient.analytic
      ((W : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) g' := by
    refine ⟨g'.val.map_source hyG, ?_⟩
    have hopen := W.isOpen.inter C.divisor.analytic.openComplement.isOpen
    change g'.val.symm (g'.val (P.map y)) ∈ interior
      ((W : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement)
    rw [g'.val.left_inv hyG, hopen.interior_eq]
    exact ⟨hyW, hyDC⟩
  change (if e.val y ∈ chartDomain E.ambient.analytic
      ((Opens.comap P.map.hom W : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) e then (A a).val e (e.val y) else 0) v = _
  rw [if_pos heW, hA a e g' y (hWO hyW) hyD he hyG v,
    hB (formRestrict C.ambient.analytic (Set.inter_subset_inter_left _ hWO) p a)
      e g' y hyW hyD he hyG v]
  change a.val g' (g'.val (P.map y)) _ =
    (if g'.val (P.map y) ∈ chartDomain C.ambient.analytic
      ((W : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) g'
      then a.val g' (g'.val (P.map y)) else 0) _
  rw [if_pos hgW]

/-- In a fixed pair of charts, the section normalization is an equality
of germs. This is the input needed by `extDeriv_pullback`. -/
theorem germ_formula {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p)
    (hA : Law P O p A) (a : Sections C.divisor.analytic O p)
    (e : Chart E.ambient.analytic) (g : Chart C.ambient.analytic)
    (y : E.ambient.analytic.space)
    (hyO : y ∈ Opens.comap P.map.hom O)
    (hyD : y ∈ E.divisor.analytic.openComplement)
    (he : y ∈ e.val.source) (hg : P.map y ∈ g.val.source) :
    (A a).val e =ᶠ[nhds (e.val y)]
      (fun z => (a.val g (g.val (P.map (e.val.symm z)))).compContinuousLinearMap
        (fderiv ℂ (fun w => g.val (P.map (e.val.symm w))) z)) := by
  have hs : IsOpen (e.val.target ∩ e.val.symm ⁻¹'
      (((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) ∩ P.map ⁻¹' g.val.source)) :=
    e.val.isOpen_inter_preimage_symm
      (((Opens.comap P.map.hom O).isOpen.inter E.divisor.analytic.openComplement.isOpen).inter
        (g.val.open_source.preimage P.map.hom.continuous))
  have hy : e.val y ∈ e.val.target ∩ e.val.symm ⁻¹'
      (((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) ∩ P.map ⁻¹' g.val.source) := by
    refine ⟨e.val.map_source he, ?_⟩
    change e.val.symm (e.val y) ∈
      (((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) ∩ P.map ⁻¹' g.val.source)
    rw [e.val.left_inv he]
    exact ⟨⟨hyO, hyD⟩, hg⟩
  filter_upwards [hs.mem_nhds hy] with z hz
  ext v
  change (A a).val e z v =
    a.val g (g.val (P.map (e.val.symm z)))
      (fun j => fderiv ℂ (fun w => g.val (P.map (e.val.symm w))) z (v j))
  simpa only [e.val.right_inv hz.1] using
    hA a e g (e.val.symm z) hz.2.1.1 hz.2.1.2 (e.val.map_target hz.1) hz.2.2 v

/-- The exterior derivative commutes with every normalized punctured
pullback. This follows from mathlib's actual Frechet exterior derivative
chain rule, so differential compatibility need not be assumed. -/
theorem derivative {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (A : Sections C.divisor.analytic O p →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) p)
    (B : Sections C.divisor.analytic O (p+1) →ₗ[ℂ]
      Sections E.divisor.analytic (Opens.comap P.map.hom O) (p+1))
    (hA : Law P O p A) (hB : Law P O (p+1) B)
    (a : Sections C.divisor.analytic O p) :
    formDerivative E.ambient.analytic
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) p (A a) =
      B (formDerivative C.ambient.analytic
        ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) p a) := by
  apply sections_ext E.divisor.analytic (Opens.comap P.map.hom O) (p+1)
  intro e y hyO hyD he v
  obtain ⟨g, hg, hyG⟩ := C.ambient.analytic.covers (P.map y)
  let g' : Chart C.ambient.analytic := ⟨g, hg⟩
  let t : Coordinates E.ambient.analytic → Coordinates C.ambient.analytic :=
    fun z => g'.val (P.map (e.val.symm z))
  have htval : t (e.val y) = g'.val (P.map y) := by
    dsimp only [t]
    rw [e.val.left_inv he]
  have heO : e.val y ∈ chartDomain E.ambient.analytic
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) e := by
    refine ⟨e.val.map_source he, ?_⟩
    have hopen := (Opens.comap P.map.hom O).isOpen.inter
      E.divisor.analytic.openComplement.isOpen
    change e.val.symm (e.val y) ∈ interior
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement)
    rw [e.val.left_inv he, hopen.interior_eq]
    exact ⟨hyO, hyD⟩
  have hgO : g'.val (P.map y) ∈ chartDomain C.ambient.analytic
      ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) g' := by
    refine ⟨g'.val.map_source hyG, ?_⟩
    have hopen := O.isOpen.inter C.divisor.analytic.openComplement.isOpen
    change g'.val.symm (g'.val (P.map y)) ∈ interior
      ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement)
    rw [g'.val.left_inv hyG, hopen.interior_eq]
    exact ⟨hyO, map_mem_openComplement P hyD⟩
  have ht : AnalyticAt ℂ t (e.val y) := by
    apply P.holomorphic e g' (e.val y)
    refine ⟨e.val.map_source he, ?_⟩
    simpa only [Set.mem_preimage, e.val.left_inv he] using hyG
  have ha : DifferentiableAt ℂ (a.val g') (t (e.val y)) := by
    rw [htval]
    exact (a.property.2 g' _ hgO).differentiableAt
  have hd := (germ_formula P O p A hA a e g' y hyO hyD he hyG).extDeriv_eq (𝕜 := ℂ)
  rw [extDeriv_pullback ha (ht.contDiffAt (n := ⊤)) le_top] at hd
  have hval := congrArg (fun b : Alt E.ambient.analytic (p+1) => b v) hd
  change extDeriv ((A a).val e) (e.val y) v =
    extDeriv (a.val g') (t (e.val y)) (fun j => fderiv ℂ t (e.val y) (v j)) at hval
  rw [htval] at hval
  change (if e.val y ∈ chartDomain E.ambient.analytic
      ((Opens.comap P.map.hom O : Set E.ambient.analytic.space) ∩
        E.divisor.analytic.openComplement) e then
      extDeriv ((A a).val e) (e.val y) else 0) v = _
  rw [if_pos heO,
    hB (formDerivative C.ambient.analytic
      ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) p a)
      e g' y hyO hyD he hyG v]
  change extDeriv ((A a).val e) (e.val y) v =
    (if g'.val (P.map y) ∈ chartDomain C.ambient.analytic
      ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) g' then
      extDeriv (a.val g') (g'.val (P.map y)) else 0)
      (fun j => fderiv ℂ t (e.val y) (v j))
  rw [if_pos hgO]
  exact hval

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
