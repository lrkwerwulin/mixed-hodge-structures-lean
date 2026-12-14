import CodexAIGCProjectiveSchemeGeometry
import CodexAIGCStacksProjPoint
import CodexAIGCProjectiveLineTopology
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ProjectiveSchemePoints

open CodexAIGC.StacksProjPolyChart CodexAIGC.ProjectiveSchemeGeometry
open CodexAIGC.ProjectiveLineCoordinates

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

abbrev polynomialProj (n : ℕ) := Proj (polyGrading ℂ n)

abbrev ComplexPoint (n : ℕ) :=
  {p : Spec (.of ℂ) ⟶ polynomialProj n // p ≫ structureMap ℂ n = 𝟙 _}

def evaluate {ι : Type} (v : ι → ℂ) : MvPolynomial ι ℂ →+* ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ) v

@[simp] theorem evaluate_C {ι : Type} (v : ι → ℂ) (r : ℂ) : evaluate v (MvPolynomial.C r) = r := by
  simp [evaluate]

@[simp] theorem evaluate_X {ι : Type} (v : ι → ℂ) (i : ι) : evaluate v (MvPolynomial.X i) = v i := by
  simp [evaluate]

def chartSpecIso (i : Fin (n+1)) :
    Spec (.of (Away (polyGrading ℂ n) (MvPolynomial.X i))) ≅ Spec (.of (MvPolynomial (Fin n) ℂ)) :=
  Scheme.Spec.mapIso (chartRingEquiv ℂ n i).toCommRingCatIso.op

def affineι (i : Fin (n+1)) : Spec (.of (MvPolynomial (Fin n) ℂ)) ⟶ polynomialProj n :=
  (chartSpecIso i).inv ≫ Proj.awayι (polyGrading ℂ n) (MvPolynomial.X i) (X_mem_one ℂ n i) Nat.one_pos

instance (i : Fin (n+1)) : IsOpenImmersion (affineι i) := by
  unfold affineι
  infer_instance

theorem affineι_over (i : Fin (n+1)) : affineι i ≫ structureMap ℂ n =
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ)) := by
  rw [affineι, Category.assoc, awayι_over]
  change Spec.map (CommRingCat.ofHom (chartRingEquiv ℂ n i).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (coeffToAway ℂ n i)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply congrArg CommRingCat.ofHom
  apply RingHom.ext
  intro r
  change (chartRingEquiv ℂ n i).symm (coeffToAway ℂ n i r) = MvPolynomial.C r
  rw [← chartRingEquiv_C, RingEquiv.symm_apply_apply]

def chartUnit (v : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : v i ≠ 0) :
    IsUnit (evaluate v (MvPolynomial.X i)) := by
  rw [evaluate_X]
  exact isUnit_iff_ne_zero.mpr hi

def pointOnChart (v : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : v i ≠ 0) : Spec (.of ℂ) ⟶ polynomialProj n :=
  StacksProjPoint.point (polyGrading ℂ n) (evaluate v) (MvPolynomial.X i)
    (X_mem_one ℂ n i) Nat.one_pos (chartUnit v i hi)

theorem pointOnChart_indep (v : Fin (n+1) → ℂ) (i k : Fin (n+1)) (hi : v i ≠ 0) (hk : v k ≠ 0) :
    pointOnChart v i hi = pointOnChart v k hk :=
  StacksProjPoint.point_indep (polyGrading ℂ n) (evaluate v) (X_mem_one ℂ n i)
    (X_mem_one ℂ n k) Nat.one_pos Nat.one_pos (chartUnit v i hi) (chartUnit v k hk)

theorem awayEval_chartRingEquiv (v : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : v i ≠ 0) :
    (StacksProjPoint.awayEval (polyGrading ℂ n) (evaluate v) (MvPolynomial.X i) (chartUnit v i hi)).comp
      (chartRingEquiv ℂ n i).toRingHom = evaluate (fun j : Fin n => v (i.succAbove j) / v i) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply]
    change StacksProjPoint.awayEval (polyGrading ℂ n) (evaluate v) (MvPolynomial.X i) (chartUnit v i hi)
      (chartRingEquiv ℂ n i (MvPolynomial.C r)) = _
    rw [chartRingEquiv_C, coeffToAway_eq_mk, StacksProjPoint.awayEval_mk]
    simp
  · intro j
    rw [RingHom.comp_apply]
    change StacksProjPoint.awayEval (polyGrading ℂ n) (evaluate v) (MvPolynomial.X i) (chartUnit v i hi)
      (chartRingEquiv ℂ n i (MvPolynomial.X j)) = _
    rw [chartRingEquiv_X, chartCoord, StacksProjPoint.awayEval_mk]
    simp only [evaluate_X, pow_one, Units.val_inv_eq_inv_val, IsUnit.unit_spec, div_eq_mul_inv]
    rfl

theorem pointOnChart_coordinates (v : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : v i ≠ 0) :
    pointOnChart v i hi = Spec.map (CommRingCat.ofHom (evaluate (fun j : Fin n => v (i.succAbove j) / v i))) ≫ affineι i := by
  unfold pointOnChart StacksProjPoint.point affineι
  rw [← Category.assoc]
  change Spec.map (CommRingCat.ofHom
      (StacksProjPoint.awayEval (polyGrading ℂ n) (evaluate v) (MvPolynomial.X i) (chartUnit v i hi))) ≫ _ =
    (Spec.map (CommRingCat.ofHom (evaluate (fun j : Fin n => v (i.succAbove j) / v i))) ≫
      Spec.map (CommRingCat.ofHom (chartRingEquiv ℂ n i).symm.toRingHom)) ≫ _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h := congrArg (fun f : MvPolynomial (Fin n) ℂ →+* ℂ =>
    f.comp (chartRingEquiv ℂ n i).symm.toRingHom) (awayEval_chartRingEquiv v i hi)
  have he : (chartRingEquiv ℂ n i).toRingHom.comp (chartRingEquiv ℂ n i).symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun a => (chartRingEquiv ℂ n i).apply_symm_apply a
  rw [RingHom.comp_assoc, he, RingHom.comp_id] at h
  rw [h]

theorem pointOnChart_over (v : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : v i ≠ 0) :
    pointOnChart v i hi ≫ structureMap ℂ n = 𝟙 _ := by
  rw [pointOnChart_coordinates, Category.assoc, affineι_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (evaluate (fun j : Fin n => v (i.succAbove j) / v i)).comp MvPolynomial.C = RingHom.id ℂ := by
    ext r
    simp
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

theorem pointOnChart_mem_basicOpen (v : Fin (n+1) → ℂ) (i k : Fin (n+1)) (hi : v i ≠ 0) :
    pointOnChart v i hi (IsLocalRing.closedPoint ℂ) ∈
      Proj.basicOpen (polyGrading ℂ n) (MvPolynomial.X k) ↔ v k ≠ 0 := by
  let F := StacksProjPoint.awayEval (polyGrading ℂ n) (evaluate v) (MvPolynomial.X i) (chartUnit v i hi)
  let f := Proj.awayι (polyGrading ℂ n) (MvPolynomial.X i) (X_mem_one ℂ n i) Nat.one_pos
  unfold pointOnChart StacksProjPoint.point
  rw [Scheme.Hom.comp_apply]
  change Spec.map (CommRingCat.ofHom F) (IsLocalRing.closedPoint ℂ) ∈
      (f ⁻¹ᵁ Proj.basicOpen (polyGrading ℂ n) (MvPolynomial.X k)) ↔ _
  dsimp only [f]
  rw [Proj.awayι_preimage_basicOpen _ (X_mem_one ℂ n i) Nat.one_pos (X_mem_one ℂ n k) Nat.one_pos]
  change PrimeSpectrum.comap F (IsLocalRing.closedPoint ℂ) ∈
    PrimeSpectrum.basicOpen (Away.isLocalizationElem (X_mem_one ℂ n i) (X_mem_one ℂ n k)) ↔ v k ≠ 0
  rw [PrimeSpectrum.mem_basicOpen]
  change F (Away.isLocalizationElem (X_mem_one ℂ n i) (X_mem_one ℂ n k)) ∉
    IsLocalRing.maximalIdeal ℂ ↔ v k ≠ 0
  have h : F (Away.isLocalizationElem (X_mem_one ℂ n i) (X_mem_one ℂ n k)) = v k * (v i)⁻¹ := by
    dsimp only [Away.isLocalizationElem, F]
    rw [StacksProjPoint.awayEval_mk]
    simp only [pow_one, evaluate_X, Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, h]
  exact ⟨fun hm hk => hm (by simp [hk]), fun hk => mul_ne_zero hk (inv_ne_zero hi)⟩

def pointOfLine (L : Line ℂ n) : ComplexPoint n :=
  let i := Classical.choose (chartSource_covers L)
  let hi := Classical.choose_spec (chartSource_covers L)
  let v := normalized i ⟨L, hi⟩
  have hv : v i ≠ 0 := by simp [v]
  ⟨pointOnChart v i hv, pointOnChart_over v i hv⟩

theorem pointOfLine_onChart (L : Line ℂ n) {v : Fin (n+1) → ℂ} (hv : v ∈ L.val)
    (i : Fin (n+1)) (hi : v i ≠ 0) : (pointOfLine L).val = pointOnChart v i hi := by
  let k := Classical.choose (chartSource_covers L)
  let hk := Classical.choose_spec (chartSource_covers L)
  let w := normalized k ⟨L, hk⟩
  have hw : w k ≠ 0 := by simp [w]
  have hvn : v ≠ 0 := fun h => hi (congrFun h i)
  have hs : spanLine (⟨v, hvn⟩ : NonzeroVector ℂ n) = L := Subtype.ext (span_eq_of_mem hv hvn)
  have hsource : spanLine (⟨v, hvn⟩ : NonzeroVector ℂ n) ∈ chartSource k := by
    rw [hs]
    exact hk
  have hvk : v k ≠ 0 := (spanLine_mem_source k ⟨v, hvn⟩).1 hsource
  have ratio : (fun j : Fin n => w (k.succAbove j) / w k) =
      (fun j : Fin n => v (k.succAbove j) / v k) := by
    funext j
    exact (coordinates_ratio k ⟨L, hk⟩ (normalized_mem k ⟨L, hk⟩) hw j).symm.trans
      (coordinates_ratio k ⟨L, hk⟩ hv hvk j)
  change pointOnChart w k hw = _
  calc
    pointOnChart w k hw = pointOnChart v k hvk := by
      rw [pointOnChart_coordinates w k hw, pointOnChart_coordinates v k hvk, ratio]
    _ = pointOnChart v i hi := pointOnChart_indep v k i hvk hi

theorem pointOfLine_chartSource (L : Line ℂ n) (i : Fin (n+1)) :
    (pointOfLine L).val (IsLocalRing.closedPoint ℂ) ∈
      Proj.basicOpen (polyGrading ℂ n) (MvPolynomial.X i) ↔ L ∈ chartSource i := by
  obtain ⟨k, v, hv, hk⟩ := chartSource_covers L
  rw [pointOfLine_onChart L hv k hk, pointOnChart_mem_basicOpen v k i hk]
  have hne : v ≠ 0 := fun h => hk (congrFun h k)
  have hs : spanLine (⟨v, hne⟩ : NonzeroVector ℂ n) = L := Subtype.ext (span_eq_of_mem hv hne)
  rw [← hs]
  exact (spanLine_mem_source i ⟨v, hne⟩).symm

theorem pointOfLine_injective : Function.Injective (pointOfLine (n := n)) := by
  intro L M hp
  obtain ⟨i, hi⟩ := chartSource_covers L
  have hM : M ∈ chartSource i := by
    rw [← pointOfLine_chartSource, ← hp]
    exact (pointOfLine_chartSource L i).2 hi
  obtain ⟨v, hv, hn⟩ := hi
  obtain ⟨w, hw, hm⟩ := hM
  have he := congrArg Subtype.val hp
  rw [pointOfLine_onChart L hv i hn, pointOfLine_onChart M hw i hm,
    pointOnChart_coordinates v i hn, pointOnChart_coordinates w i hm, cancel_mono] at he
  have hp' : evaluate (fun j : Fin n => v (i.succAbove j) / v i) =
      evaluate (fun j : Fin n => w (i.succAbove j) / w i) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hcoords : coordinates i ⟨L, ⟨v, hv, hn⟩⟩ = coordinates i ⟨M, ⟨w, hw, hm⟩⟩ := by
    funext j
    rw [coordinates_ratio i _ hv hn, coordinates_ratio i _ hw hm]
    simpa only [evaluate_X] using DFunLike.congr_fun hp' (MvPolynomial.X j)
  exact congrArg Subtype.val ((chart i).injective hcoords)

end CodexAIGC.ProjectiveSchemePoints
