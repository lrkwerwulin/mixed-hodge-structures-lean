import CodexAIGCNativeGodementSectionsSubquotients
import CodexAIGCNativeSheafFilteredComplexData
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.WeightGradedConcentration

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData

variable {R : Type} [CommRing R] {X : TopCat}
variable {K : Complex R X} (W : Increasing R X K)

def sequence (a : ℤ) : ShortComplex (Complex R X) :=
  ShortComplex.mk (W.gradedInclusion a) (W.gradedProjection a)
    (W.gradedInclusion_projection a)

theorem shortExact (a : ℤ) : (sequence W a).ShortExact :=
  nativeSubobjectQuotientSequence_shortExact R X (W.step (a - 1)) (W.step a)
    (W.monotone (show a - 1 ≤ a by omega))

/-- Vanishing of the two adjacent cohomology sheaves of the grade gives the
canonical isomorphism on the cohomology of successive weight steps. -/
theorem isIso_successor (a n : ℤ)
    (hprev : IsZero ((W.graded a).homology (n-1)))
    (hcurr : IsZero ((W.graded a).homology n)) :
    IsIso (homologyMap (W.gradedInclusion a) n) := by
  let S := sequence W a
  have hS : S.ShortExact := shortExact W a
  have hn : (ComplexShape.up ℤ).Rel (n-1) n := by
    change n-1+1 = n
    omega
  let u := hS.δ (n-1) n hn
  have hu : u = 0 := hprev.eq_of_src _ _
  let v := homologyMap S.g n
  have hv : v = 0 := hcurr.eq_of_tgt _ _
  letI : Mono (homologyMap S.f n) := (hS.homology_exact₁ (n-1) n hn).mono_g hu
  letI : Epi (homologyMap S.f n) := (hS.homology_exact₂ n).epi_f hv
  exact isIso_of_mono_of_epi (homologyMap S.f n)

/-- If the successive grades are concentrated in their own degrees,
the actual weight step has no cohomology above its index. The induction
starts from the original degreewise lower bound. -/
theorem step_homology_zero (m n : ℤ) (hm : m < n)
    (hG : ∀ a j : ℤ, j ≠ a → IsZero ((W.graded a).homology j)) :
    IsZero ((W.step m : Complex R X).homology n) := by
  obtain ⟨d, hd⟩ := W.degree_lower n
  let b := min d m
  let u := Subobject.ofLE (W.step b) (W.step d) (W.monotone (min_le_left d m))
  have hz : IsZero ((W.step b : Complex R X).X n) := IsZero.of_mono (u.f n) hd
  have hbase : IsZero ((W.step b : Complex R X).homology n) :=
    ((W.step b : Complex R X).sc n).isZero_homology_of_isZero_X₂ hz
  let P (k : ℤ) (_ : b ≤ k) := k ≤ m →
    IsZero ((W.step k : Complex R X).homology n)
  have hnext (k : ℤ) (hk : b ≤ k) (ih : P k hk) :
      P (k+1) (by omega) := by
    intro hkm
    let S := sequence W (k+1)
    have hS : S.ShortExact := shortExact W (k+1)
    have h₁ : IsZero (S.X₁.homology n) := by
      change IsZero ((W.step (k+1-1) : Complex R X).homology n)
      rw [show k+1-1 = k by omega]
      exact ih (by omega)
    have h₃ : IsZero (S.X₃.homology n) := hG (k+1) n (by omega)
    have hf : homologyMap S.f n = 0 := h₁.eq_of_src _ _
    have hg : homologyMap S.g n = 0 := h₃.eq_of_tgt _ _
    exact (hS.homology_exact₂ n).isZero_X₂ hf hg
  exact Int.leInduction (motive := P) (fun _ => hbase) hnext m (min_le_right d m) le_rfl

/-- The inclusion between weight steps is an isomorphism in every degree
at or below the smaller index if all intervening grades are concentrated. -/
theorem isIso_transition (a b n : ℤ) (hab : a ≤ b) (hn : n ≤ a)
    (hG : ∀ q j : ℤ, j ≠ q → IsZero ((W.graded q).homology j)) :
    IsIso (homologyMap (Subobject.ofLE (W.step a) (W.step b) (W.monotone hab)) n) := by
  let P (j : ℤ) (h : a ≤ j) :=
    IsIso (homologyMap (Subobject.ofLE (W.step a) (W.step j) (W.monotone h)) n)
  have hbase : P a le_rfl := by
    unfold P
    rw [Subobject.ofLE_refl, homologyMap_id]
    infer_instance
  have hnext (j : ℤ) (hj : a ≤ j) (ih : P j hj) : P (j+1) (by omega) := by
    let u := Subobject.ofLE (W.step a) (W.step j) (W.monotone hj)
    let v := Subobject.ofLE (W.step j) (W.step (j+1)) (W.monotone (show j ≤ j+1 by omega))
    letI : IsIso (homologyMap u n) := ih
    have hv (l : ℤ) (hl : l = j+1-1) (hle : l ≤ j+1) :
        IsIso (homologyMap (Subobject.ofLE (W.step l) (W.step (j+1)) (W.monotone hle)) n) := by
      subst l
      exact isIso_successor W (j+1) n
        (hG (j+1) (n-1) (by omega)) (hG (j+1) n (by omega))
    letI : IsIso (homologyMap v n) := hv j (by omega) (by omega)
    have hu : u ≫ v = Subobject.ofLE (W.step a) (W.step (j+1)) (W.monotone (show a ≤ j+1 by omega)) :=
      Subobject.ofLE_comp_ofLE _ _ _ _ _
    change IsIso (homologyMap (Subobject.ofLE (W.step a) (W.step (j+1)) _) n)
    rw [← hu, homologyMap_comp]
    infer_instance
  exact Int.leInduction (motive := P) hbase hnext b hab

private theorem component_isIso_of_le {a b n : ℤ} (hab : a ≤ b)
    (ha : IsIso ((W.step a).arrow.f n)) :
    IsIso ((W.step b).arrow.f n) := by
  let u := Subobject.ofLE (W.step a) (W.step b) (W.monotone hab)
  let v := (W.step b).arrow
  have hh : u.f n ≫ v.f n = (W.step a).arrow.f n :=
    HomologicalComplex.congr_hom (Subobject.ofLE_arrow (W.monotone hab)) n
  letI : IsIso (u.f n ≫ v.f n) := hh.symm ▸ ha
  letI : Epi (v.f n) := epi_of_epi (u.f n) (v.f n)
  exact isIso_of_mono_of_epi (v.f n)

/-- The original weight step computes the ambient cohomology in degrees at
or below its index. Only the three degreewise upper bounds needed for
homology enter the argument. -/
theorem isIso_ambient (a n : ℤ) (hn : n ≤ a)
    (hG : ∀ q j : ℤ, j ≠ q → IsZero ((W.graded q).homology j)) :
    IsIso (homologyMap (W.step a).arrow n) := by
  obtain ⟨p, hp⟩ := W.degree_upper ((ComplexShape.up ℤ).prev n)
  obtain ⟨q, hq⟩ := W.degree_upper n
  obtain ⟨r, hr⟩ := W.degree_upper ((ComplexShape.up ℤ).next n)
  let b := max a (max p (max q r))
  have hab : a ≤ b := le_max_left _ _
  let f := (W.step b).arrow
  let F := shortComplexFunctor (ModuleSheaf R X) (.up ℤ) n
  let v := F.map f
  have h₁ : IsIso (f.f ((ComplexShape.up ℤ).prev n)) := component_isIso_of_le W (show p ≤ b by dsimp [b]; omega) hp
  have h₂ : IsIso (f.f n) := component_isIso_of_le W (show q ≤ b by dsimp [b]; omega) hq
  have h₃ : IsIso (f.f ((ComplexShape.up ℤ).next n)) := component_isIso_of_le W (show r ≤ b by dsimp [b]; omega) hr
  have h₁' : Epi v.τ₁ := by
    change Epi (f.f ((ComplexShape.up ℤ).prev n))
    letI := h₁
    exact inferInstanceAs (Epi (f.f ((ComplexShape.up ℤ).prev n)))
  have h₃' : Mono v.τ₃ := by
    change Mono (f.f ((ComplexShape.up ℤ).next n))
    letI := h₃
    exact inferInstanceAs (Mono (f.f ((ComplexShape.up ℤ).next n)))
  letI : IsIso (homologyMap f n) :=
    ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' v h₁' h₂ h₃'
  let u := Subobject.ofLE (W.step a) (W.step b) (W.monotone hab)
  letI : IsIso (homologyMap u n) := isIso_transition W a b n hab hn hG
  have hh : u ≫ f = (W.step a).arrow := Subobject.ofLE_arrow (W.monotone hab)
  rw [← hh, homologyMap_comp]
  infer_instance

#print axioms isIso_successor
#print axioms step_homology_zero
#print axioms isIso_ambient

end CodexAIGC.WeightGradedConcentration

