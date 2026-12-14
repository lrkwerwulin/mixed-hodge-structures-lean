import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Subobject.FactorThru
import Mathlib.CategoryTheory.Subobject.Limits

/-! Construct a genuine subcomplex from differential-stable degreewise subobjects. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.SubcomplexOfDegreeSubobjects

def CanonicalCondition {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) (K : Subobject C) : Prop :=
  ∀ n : ℤ, (n < m → IsIso (K.arrow.f n)) ∧
    (n = m → imageSubobject (K.arrow.f n) = kernelSubobject (C.d n (n+1))) ∧
    (m < n → IsZero ((K : CochainComplex A ℤ).X n))

theorem isIso_of_image_top {A : Type*} [Category A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) [Mono f] (h : imageSubobject f = ⊤) : IsIso f :=
  (Subobject.isIso_iff_mk_eq_top f).2 ((imageSubobject_mono f).symm.trans h)

theorem isZero_of_image_bot {A : Type*} [Category A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) [Mono f] (h : imageSubobject f = ⊥) : IsZero X :=
  (isZero_zero A).of_iso (isoZeroOfMonoEqZero
    ((Subobject.mk_eq_bot_iff_zero).1 ((imageSubobject_mono f).symm.trans h)))

theorem exists_subcomplex {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (S : ∀ n : ℤ, Subobject (C.X n))
    (hd : ∀ n, (S (n+1)).Factors ((S n).arrow ≫ C.d n (n+1))) :
    ∃ K : Subobject C, ∀ n, imageSubobject (K.arrow.f n) = S n := by
  let d (n : ℤ) : (S n : A) ⟶ (S (n+1) : A) :=
    (S (n+1)).factorThru ((S n).arrow ≫ C.d n (n+1)) (hd n)
  have d_arrow (n : ℤ) : d n ≫ (S (n+1)).arrow = (S n).arrow ≫ C.d n (n+1) :=
    (S (n+1)).factorThru_arrow _ _
  let E : CochainComplex A ℤ := CochainComplex.of (fun n => (S n : A)) d (by
    intro n
    apply (cancel_mono (S (n+1+1)).arrow).1
    rw [Category.assoc, d_arrow, ← Category.assoc, d_arrow, Category.assoc, C.d_comp_d,
      comp_zero, zero_comp])
  let ι : E ⟶ C := CochainComplex.ofHom (fun n => (S n).arrow) (by
    intro n
    simpa only [E, CochainComplex.of_d] using (d_arrow n).symm)
  letI : Mono ι := HomologicalComplex.mono_of_mono_f _ (fun _ => inferInstance)
  let K := Subobject.mk ι
  let e : (K : CochainComplex A ℤ) ≅ E := Subobject.underlyingIso ι
  refine ⟨K, ?_⟩
  intro n
  have h : e.hom.f n ≫ (S n).arrow = K.arrow.f n :=
    HomologicalComplex.congr_hom (Subobject.underlyingIso_hom_comp_eq_mk ι) n
  rw [← h, imageSubobject_iso_comp, imageSubobject_mono, Subobject.mk_arrow]

theorem exists_lift {A : Type*} [Category A] [Abelian A]
    {C D : CochainComplex A ℤ} (u : C ⟶ D) (S : Subobject C) (T : Subobject D)
    (h : ∀ n, ∃ l : (S : CochainComplex A ℤ).X n ⟶ (T : CochainComplex A ℤ).X n,
      l ≫ T.arrow.f n = S.arrow.f n ≫ u.f n) :
    ∃! v : (S : CochainComplex A ℤ) ⟶ (T : CochainComplex A ℤ),
      v ≫ T.arrow = S.arrow ≫ u := by
  classical
  let l n := Classical.choose (h n)
  have hl n : l n ≫ T.arrow.f n = S.arrow.f n ≫ u.f n := Classical.choose_spec (h n)
  let v : (S : CochainComplex A ℤ) ⟶ (T : CochainComplex A ℤ) :=
    { f := l
      comm' := by
        intro i j hij
        apply (cancel_mono (T.arrow.f j)).1
        rw [Category.assoc, ← T.arrow.comm i j, ← Category.assoc, hl i,
          Category.assoc, u.comm i j, ← Category.assoc, S.arrow.comm i j,
          Category.assoc, ← hl j, ← Category.assoc] }
  have hv : v ≫ T.arrow = S.arrow ≫ u := by
    apply HomologicalComplex.hom_ext
    intro n
    exact hl n
  refine ⟨v, hv, ?_⟩
  intro w hw
  exact (cancel_mono T.arrow).1 (hw.trans hv.symm)

theorem le_of_component_le {A : Type*} [Category A] [Abelian A]
    {C : CochainComplex A ℤ} (S T : Subobject C)
    (h : ∀ n, imageSubobject (S.arrow.f n) ≤ imageSubobject (T.arrow.f n)) : S ≤ T := by
  obtain ⟨v, hv, _⟩ := exists_lift (𝟙 C) S T (by
    intro n
    have hn : Subobject.mk (S.arrow.f n) ≤ Subobject.mk (T.arrow.f n) := by
      simpa only [imageSubobject_mono] using h n
    refine ⟨Subobject.ofMkLEMk (S.arrow.f n) (T.arrow.f n) hn, ?_⟩
    simpa only [HomologicalComplex.id_f, Category.comp_id] using
      Subobject.ofMkLEMk_comp hn)
  exact Subobject.le_of_comm v (by simpa using hv)

theorem exists_stupid_subcomplex {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (p : ℤ) :
    ∃ K : Subobject C, ∀ n : ℤ,
      (p ≤ n → IsIso (K.arrow.f n)) ∧
      (n < p → IsZero ((K : CochainComplex A ℤ).X n)) := by
  let S (n : ℤ) : Subobject (C.X n) := if p ≤ n then ⊤ else ⊥
  have hd : ∀ n, (S (n+1)).Factors ((S n).arrow ≫ C.d n (n+1)) := by
    intro n
    by_cases h : p ≤ n+1
    · rw [show S (n+1) = ⊤ from if_pos h]
      exact Subobject.top_factors _
    · have hn : ¬ p ≤ n := by omega
      rw [show S (n+1) = ⊥ from if_neg h,
        show S n = ⊥ from if_neg hn, Subobject.bot_arrow, zero_comp]
      exact Subobject.factors_zero
  obtain ⟨A, hA⟩ := CodexAIGC.SubcomplexOfDegreeSubobjects.exists_subcomplex C S hd
  refine ⟨A, fun n => ⟨?_, ?_⟩⟩
  · intro hn
    exact CodexAIGC.SubcomplexOfDegreeSubobjects.isIso_of_image_top (A.arrow.f n)
      ((hA n).trans (if_pos hn))
  · intro hn
    exact CodexAIGC.SubcomplexOfDegreeSubobjects.isZero_of_image_bot (A.arrow.f n)
      ((hA n).trans (if_neg (by omega)))

theorem stupid_antitone {A : Type*} [Category A] [Abelian A]
    {C : CochainComplex A ℤ} (p q : ℤ) (hpq : p ≤ q) (K L : Subobject C)
    (hK : ∀ n : ℤ, (p ≤ n → IsIso (K.arrow.f n)) ∧
      (n < p → IsZero ((K : CochainComplex A ℤ).X n)))
    (hL : ∀ n : ℤ, (q ≤ n → IsIso (L.arrow.f n)) ∧
      (n < q → IsZero ((L : CochainComplex A ℤ).X n))) : L ≤ K := by
  apply le_of_component_le
  intro n
  by_cases hq : q ≤ n
  · letI := (hK n).1 (le_trans hpq hq)
    have ht : imageSubobject (K.arrow.f n) = ⊤ := by
      rw [imageSubobject_mono, Subobject.mk_eq_top_of_isIso]
    rw [ht]
    exact le_top
  · rw [(hL n).2 (by omega) |>.eq_of_src (L.arrow.f n) 0, imageSubobject_zero]
    exact bot_le

theorem exists_canonical_subcomplex {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) :
    ∃ K : Subobject C, ∀ n : ℤ,
      (n < m → IsIso (K.arrow.f n)) ∧
      (n = m → imageSubobject (K.arrow.f n) = kernelSubobject (C.d n (n+1))) ∧
      (m < n → IsZero ((K : CochainComplex A ℤ).X n)) := by
  let S (n : ℤ) : Subobject (C.X n) :=
    if n < m then ⊤ else if n = m then kernelSubobject (C.d n (n+1)) else ⊥
  have hd : ∀ n, (S (n+1)).Factors ((S n).arrow ≫ C.d n (n+1)) := by
    intro n
    by_cases h : n+1 < m
    · rw [show S (n+1) = ⊤ from if_pos h]
      exact Subobject.top_factors _
    · by_cases he : n+1 = m
      · rw [show S (n+1) = kernelSubobject (C.d (n+1) (n+1+1)) from
          (if_neg h).trans (if_pos he)]
        exact kernelSubobject_factors _ _ (by rw [Category.assoc, C.d_comp_d, comp_zero])
      · have hn : ¬ n < m := by omega
        by_cases heq : n = m
        · rw [show S (n+1) = ⊥ from (if_neg h).trans (if_neg he),
            show S n = kernelSubobject (C.d n (n+1)) from (if_neg hn).trans (if_pos heq)]
          exact (Subobject.bot_factors_iff_zero _).2 (kernelSubobject_arrow_comp _)
        · rw [show S (n+1) = ⊥ from (if_neg h).trans (if_neg he),
            show S n = ⊥ from (if_neg hn).trans (if_neg heq),
            Subobject.bot_arrow, zero_comp]
          exact Subobject.factors_zero
  obtain ⟨A, hA⟩ := CodexAIGC.SubcomplexOfDegreeSubobjects.exists_subcomplex C S hd
  refine ⟨A, fun n => ⟨?_, ?_, ?_⟩⟩
  · intro hn
    exact CodexAIGC.SubcomplexOfDegreeSubobjects.isIso_of_image_top (A.arrow.f n)
      ((hA n).trans (if_pos hn))
  · intro hn
    change imageSubobject (A.arrow.f n) = _
    simpa only [S, if_neg (show ¬ n < m from by omega), if_pos hn] using hA n
  · intro hn
    exact CodexAIGC.SubcomplexOfDegreeSubobjects.isZero_of_image_bot (A.arrow.f n)
      ((hA n).trans (by simp only [S, if_neg (show ¬ n < m from by omega),
        if_neg (show ¬ n = m from by omega)]))

theorem canonical_term_image {A : Type*} [Category A] [Abelian A]
    {C : CochainComplex A ℤ} (m : ℤ) (K : Subobject C)
    (h : ∀ n : ℤ, (n < m → IsIso (K.arrow.f n)) ∧
      (n = m → imageSubobject (K.arrow.f n) = kernelSubobject (C.d n (n+1))) ∧
      (m < n → IsZero ((K : CochainComplex A ℤ).X n))) (n : ℤ) :
    imageSubobject (K.arrow.f n) =
      if n < m then ⊤ else if n = m then kernelSubobject (C.d n (n+1)) else ⊥ := by
  by_cases hn : n < m
  · letI := (h n).1 hn
    rw [if_pos hn, imageSubobject_mono]
    exact Subobject.mk_eq_top_of_isIso _
  · rw [if_neg hn]
    by_cases he : n = m
    · rw [if_pos he]
      exact (h n).2.1 he
    · rw [if_neg he]
      have hz := (h n).2.2 (show m < n from by omega)
      rw [hz.eq_of_src (K.arrow.f n) 0, imageSubobject_zero]

theorem canonical_mono {A : Type*} [Category A] [Abelian A]
    {C : CochainComplex A ℤ} (a b : ℤ) (hab : a ≤ b) (K L : Subobject C)
    (hK : ∀ n : ℤ, (n < a → IsIso (K.arrow.f n)) ∧
      (n = a → imageSubobject (K.arrow.f n) = kernelSubobject (C.d n (n+1))) ∧
      (a < n → IsZero ((K : CochainComplex A ℤ).X n)))
    (hL : ∀ n : ℤ, (n < b → IsIso (L.arrow.f n)) ∧
      (n = b → imageSubobject (L.arrow.f n) = kernelSubobject (C.d n (n+1))) ∧
      (b < n → IsZero ((L : CochainComplex A ℤ).X n))) : K ≤ L := by
  apply le_of_component_le
  intro n
  rw [canonical_term_image a K hK n, canonical_term_image b L hL n]
  by_cases ha : n < a
  · simp only [if_pos ha, if_pos (show n < b from by omega), le_refl]
  · rw [if_neg ha]
    by_cases hea : n = a
    · rw [if_pos hea]
      by_cases heab : a = b
      · have hn : n = b := hea.trans heab
        rw [if_neg (show ¬ n < b from by omega), if_pos hn]
      · rw [if_pos (show n < b from by omega)]
        exact le_top
    · rw [if_neg hea]
      exact bot_le

theorem canonical_lift {A : Type*} [Category A] [Abelian A]
    {C D : CochainComplex A ℤ} (u : C ⟶ D) (m : ℤ) (K : Subobject C) (L : Subobject D)
    (hK : ∀ n : ℤ, (n < m → IsIso (K.arrow.f n)) ∧
      (n = m → imageSubobject (K.arrow.f n) = kernelSubobject (C.d n (n+1))) ∧
      (m < n → IsZero ((K : CochainComplex A ℤ).X n)))
    (hL : ∀ n : ℤ, (n < m → IsIso (L.arrow.f n)) ∧
      (n = m → imageSubobject (L.arrow.f n) = kernelSubobject (D.d n (n+1))) ∧
      (m < n → IsZero ((L : CochainComplex A ℤ).X n))) :
    ∃! v : (K : CochainComplex A ℤ) ⟶ (L : CochainComplex A ℤ),
      v ≫ L.arrow = K.arrow ≫ u := by
  apply exists_lift
  intro n
  obtain hn | he | hn := lt_trichotomy n m
  · letI := (hL n).1 hn
    refine ⟨(K.arrow.f n ≫ u.f n) ≫ inv (L.arrow.f n), ?_⟩
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · have hKf : (kernelSubobject (C.d n (n+1))).Factors (K.arrow.f n) := by
      rw [← (hK n).2.1 he, imageSubobject_mono]
      exact Subobject.mk_factors_self _
    have hzero := (kernelSubobject_factors_iff (C.d n (n+1)) (K.arrow.f n)).1 hKf
    have hLf : (Subobject.mk (L.arrow.f n)).Factors (K.arrow.f n ≫ u.f n) := by
      rw [← imageSubobject_mono, (hL n).2.1 he]
      apply kernelSubobject_factors
      rw [Category.assoc, u.comm n (n+1), ← Category.assoc, hzero, zero_comp]
    exact (Subobject.mk_factors_iff _ _).1 hLf
  · have hz := (hK n).2.2 hn
    refine ⟨0, ?_⟩
    rw [zero_comp, hz.eq_of_src (K.arrow.f n) 0, zero_comp]

end CodexAIGC.SubcomplexOfDegreeSubobjects
