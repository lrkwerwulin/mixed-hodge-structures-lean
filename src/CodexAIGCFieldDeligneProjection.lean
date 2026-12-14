import CodexAIGCFieldDeligneDefinition
import CodexAIGCFieldPureDecomposition
import CodexAIGCFieldAmbientGradedComparison

noncomputable section
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

namespace FieldMixedHodgeStructure

/-- The genuine quotient projection from the ambient complex weight subspace. -/
def weightProjection (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    H.weight.fieldComplexify.step n →ₗ[ℂ] FieldComplexification.Carrier (K:=K) (H.weight.Graded n) :=
  (FieldAmbientGraded.ambientGradedComparison (H.weight.step n) (H.weight.step (n - 1))
    (H.weight.predecessor_le n)).toLinearMap.comp
      (gradedClass (H.weight.fieldComplexify.step n) (H.weight.fieldComplexify.step (n - 1)))

@[simp] theorem weightProjection_baseChange (H : FieldMixedHodgeStructure K V) (n : ℤ)
    (x : FieldComplexification.Carrier (K:=K) (H.weight.step n)) :
    H.weightProjection n (Submodule.toBaseChange.toLinearEquiv ℂ (H.weight.step n) x) =
      FieldAmbientGraded.complexGradedProjection (H.weight.step n) (H.weight.step (n - 1)) x :=
  FieldAmbientGraded.ambientGradedComparison_class _ _ (H.weight.predecessor_le n) x

@[simp] theorem weightProjection_eq_zero (H : FieldMixedHodgeStructure K V) (n : ℤ)
    (x : H.weight.fieldComplexify.step n) :
    H.weightProjection n x = 0 ↔ (x : FieldComplexification.Carrier (K:=K) V) ∈ H.weight.fieldComplexify.step (n - 1) := by
  change FieldAmbientGraded.ambientGradedComparison _ _ (H.weight.predecessor_le n) (gradedClass _ _ x) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero _

/-- The projection intertwines the real conjugation induced on the weight quotient. -/
theorem weightProjection_conjugation (H : FieldMixedHodgeStructure K V) (n : ℤ)
    (x : H.weight.fieldComplexify.step n) :
    H.weightProjection n (FieldAmbientGraded.ambientNumeratorConj (H.weight.step n) x) =
      conj (H.weightProjection n x) := by
  exact FieldAmbientGraded.ambientGradedComparison_conjugation _ _ (H.weight.predecessor_le n) (gradedClass _ _ x)

/-- Membership in the induced Hodge step means having an actual filtered ambient lift. -/
theorem mem_graded_hodge_iff (H : FieldMixedHodgeStructure K V) (n p : ℤ)
    (z : FieldComplexification.Carrier (K:=K) (H.weight.Graded n)) :
    z ∈ (H.gradedPure n).hodge.step p ↔
      ∃ x : H.weight.fieldComplexify.step n,
        (x : FieldComplexification.Carrier (K:=K) V) ∈ H.hodge.step p ∧ H.weightProjection n x = z := by
  have hstep : (H.gradedPure n).hodge.step p =
      ((H.hodge.step p).comap ((H.weight.step n).subtype.baseChange ℂ)).map
        (FieldAmbientGraded.complexGradedProjection (H.weight.step n) (H.weight.step (n-1))) := by
    rw [FieldAmbientGraded.complexGradedProjection_eq_baseChange]
    rfl
  rw [hstep]
  change z ∈ ((H.hodge.step p).comap ((H.weight.step n).subtype.baseChange ℂ)).map
    (FieldAmbientGraded.complexGradedProjection (H.weight.step n) (H.weight.step (n - 1))) ↔
      ∃ x : (H.weight.step n).baseChange ℂ,
        (x : FieldComplexification.Carrier (K:=K) V) ∈ H.hodge.step p ∧ H.weightProjection n x = z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Submodule.toBaseChange.toLinearEquiv ℂ (H.weight.step n) y, hy, ?_⟩
    exact H.weightProjection_baseChange n y
  · rintro ⟨x, hx, rfl⟩
    let e := Submodule.toBaseChange.toLinearEquiv ℂ (H.weight.step n)
    refine ⟨e.symm x, ?_, ?_⟩
    · change ((e (e.symm x) : (H.weight.step n).baseChange ℂ) : FieldComplexification.Carrier (K:=K) V) ∈ H.hodge.step p
      simpa using hx
    · rw [← H.weightProjection_baseChange n (e.symm x)]
      exact congrArg (fun y : (H.weight.step n).baseChange ℂ => H.weightProjection n y)
        (e.apply_symm_apply x)

theorem weightProjection_mem_hodge (H : FieldMixedHodgeStructure K V) (n p : ℤ)
    (x : H.weight.fieldComplexify.step n) (hx : (x : FieldComplexification.Carrier (K:=K) V) ∈ H.hodge.step p) :
    H.weightProjection n x ∈ (H.gradedPure n).hodge.step p :=
  (H.mem_graded_hodge_iff n p _).mpr ⟨x, hx, rfl⟩

theorem weightProjection_mem_conj_hodge (H : FieldMixedHodgeStructure K V) (n q : ℤ)
    (x : H.weight.fieldComplexify.step n)
    (hx : (x : FieldComplexification.Carrier (K:=K) V) ∈ conjSubmodule (H.hodge.step q)) :
    H.weightProjection n x ∈ conjSubmodule ((H.gradedPure n).hodge.step q) := by
  rw [mem_conjSubmodule] at hx ⊢
  rw [← H.weightProjection_conjugation n x]
  exact H.weightProjection_mem_hodge n q _ hx

/-- Purity of the actual graded quotient lowers a simultaneous Hodge/conjugate-Hodge vector. -/
theorem weight_reduction (H : FieldMixedHodgeStructure K V) (n p q : ℤ)
    (hpq : n < p + q) (x : FieldComplexification.Carrier (K:=K) V)
    (hxW : x ∈ H.weight.fieldComplexify.step n)
    (hxF : x ∈ H.hodge.step p)
    (hxG : x ∈ conjSubmodule (H.hodge.step q)) :
    x ∈ H.weight.fieldComplexify.step (n - 1) := by
  let y : H.weight.fieldComplexify.step n := ⟨x, hxW⟩
  have hF := H.weightProjection_mem_hodge n p y hxF
  have hG := H.weightProjection_mem_conj_hodge n q y hxG
  have hG' : H.weightProjection n y ∈
      conjSubmodule ((H.gradedPure n).hodge.step (n - p + 1)) :=
    Submodule.map_mono ((H.gradedPure n).hodge.antitone (by omega)) hG
  have hzero : H.weightProjection n y = 0 := by
    have hz := (H.gradedPure n).opposed p
    have hmem : H.weightProjection n y ∈
        (H.gradedPure n).hodge.step p ⊓ conjSubmodule ((H.gradedPure n).hodge.step (n - p + 1)) :=
      ⟨hF, hG'⟩
    rw [hz.inf_eq_bot] at hmem
    exact hmem
  exact (H.weightProjection_eq_zero n y).mp hzero

/-- Two ambient numerator vectors have the same class when their difference is lower weight. -/
theorem weightProjection_eq_of_sub_mem (H : FieldMixedHodgeStructure K V) (n : ℤ)
    (x y : H.weight.fieldComplexify.step n)
    (hxy : (x : FieldComplexification.Carrier (K:=K) V) - (y : FieldComplexification.Carrier (K:=K) V) ∈ H.weight.fieldComplexify.step (n - 1)) :
    H.weightProjection n x = H.weightProjection n y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (H.weightProjection_eq_zero n (x - y)).mpr hxy

/-- The Deligne correction terms vanish in the leading weight quotient. -/
theorem deligneLower_le_predecessor (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneLower p q ≤ H.weight.fieldComplexify.step (p + q - 1) :=
  (H.deligneLower_le_weight p q).trans (H.weight.fieldComplexify.monotone (by omega))

/-- The explicit Deligne formula projects into the actual pure graded Hodge component. -/
theorem deligne_weightProjection_mem_component (H : FieldMixedHodgeStructure K V) (p q : ℤ)
    (x : H.deligneComponent p q) :
    H.weightProjection (p + q) ⟨x, H.deligneComponent_le_weight p q x.property⟩ ∈
      (H.gradedPure (p + q)).component p q := by
  rw [(H.gradedPure (p + q)).component_on_weight p q rfl]
  constructor
  · exact H.weightProjection_mem_hodge (p + q) p _
      (H.deligneComponent_le_hodge p q x.property)
  · have henv : (x : FieldComplexification.Carrier (K:=K) V) ∈ H.deligneEnvelope p q := x.property.2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp henv
    let aW : H.weight.fieldComplexify.step (p + q) := ⟨a, ha.2⟩
    have hsub : (x : FieldComplexification.Carrier (K:=K) V) - a ∈ H.weight.fieldComplexify.step (p + q - 1) := by
      rw [← hab, add_sub_cancel_left]
      exact H.deligneLower_le_predecessor p q hb
    rw [H.weightProjection_eq_of_sub_mem (p + q) _ aW hsub]
    exact H.weightProjection_mem_conj_hodge (p + q) q aW ha.1

/-- The canonical linear map whose isomorphism property is the core of Deligne splitting. -/
def deligneProjection (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q →ₗ[ℂ] (H.gradedPure (p + q)).component p q :=
  ((H.weightProjection (p + q)).comp
    (Submodule.inclusion (H.deligneComponent_le_weight p q))).codRestrict
      ((H.gradedPure (p + q)).component p q) (H.deligne_weightProjection_mem_component p q)

/-- Shifting the second Hodge index absorbs the previous correction terms. -/
theorem deligneLower_le_shiftedEnvelope (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneLower p q ≤ H.deligneEnvelope p (q - 1) := by
  apply iSup_le
  intro j
  cases j with
  | zero =>
    simp only [Nat.cast_zero, sub_zero]
    apply le_sup_of_le_left
    apply inf_le_inf le_rfl
    exact H.weight.fieldComplexify.monotone (by omega)
  | succ j =>
    have hq : q - ((j + 1 : ℕ) : ℤ) - 1 = (q - 1) - (j : ℤ) - 1 := by omega
    have hw : p + q - ((j + 1 : ℕ) : ℤ) - 2 = p + (q - 1) - (j : ℤ) - 2 := by omega
    rw [hq, hw]
    exact le_sup_of_le_right (le_iSup (fun t : ℕ =>
      conjSubmodule (H.hodge.step ((q - 1) - (t : ℤ) - 1)) ⊓
        H.weight.fieldComplexify.step (p + (q - 1) - (t : ℤ) - 2)) j)

/-- The Deligne envelope at the preceding weight embeds in the shifted envelope. -/
theorem deligneEnvelope_predecessor_le (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneEnvelope p q ⊓ H.weight.fieldComplexify.step (p + q - 1) ≤
      H.deligneEnvelope p (q - 1) := by
  unfold deligneEnvelope
  have hL := H.deligneLower_le_predecessor p q
  rw [sup_comm, sup_inf_assoc_of_le _ hL]
  apply sup_le
  · exact H.deligneLower_le_shiftedEnvelope p q
  · apply le_sup_of_le_left
    apply le_inf
    · exact (inf_le_left.trans inf_le_left).trans
        (Submodule.map_mono (H.hodge.antitone (by omega)))
    · have hw : p + (q - 1) = p + q - 1 := by omega
      rw [hw]
      exact inf_le_right

/-- Purity eliminates the first lower-weight obstruction to the Deligne projection. -/
theorem deligne_predecessor_reduction (H : FieldMixedHodgeStructure K V) (p q : ℤ)
    (x : FieldComplexification.Carrier (K:=K) V) (hxI : x ∈ H.deligneComponent p q)
    (hxW : x ∈ H.weight.fieldComplexify.step (p + q - 1)) :
    x ∈ H.weight.fieldComplexify.step (p + q - 2) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxI.2
  have hbW : b ∈ H.weight.fieldComplexify.step (p + q - 2) := H.deligneLower_le_weight p q hb
  have hbW' : b ∈ H.weight.fieldComplexify.step (p + q - 1) :=
    H.weight.fieldComplexify.monotone (by omega) hbW
  have haW : a ∈ H.weight.fieldComplexify.step (p + q - 1) := by
    have heq : a = x - b := by rw [← hab, add_sub_cancel_right]
    rw [heq]
    exact Submodule.sub_mem _ hxW hbW'
  let xW : H.weight.fieldComplexify.step (p + q - 1) := ⟨x, hxW⟩
  let aW : H.weight.fieldComplexify.step (p + q - 1) := ⟨a, haW⟩
  have hsub : x - a ∈ H.weight.fieldComplexify.step ((p + q - 1) - 1) := by
    have heq : (p + q - 1) - 1 = p + q - 2 := by omega
    rw [heq, ← hab, add_sub_cancel_left]
    exact hbW
  have hF := H.weightProjection_mem_hodge (p + q - 1) p xW hxI.1.1
  have hG : H.weightProjection (p + q - 1) xW ∈
      conjSubmodule ((H.gradedPure (p + q - 1)).hodge.step q) := by
    rw [H.weightProjection_eq_of_sub_mem (p + q - 1) xW aW hsub]
    exact H.weightProjection_mem_conj_hodge (p + q - 1) q aW ha.1
  have hzero : H.weightProjection (p + q - 1) xW = 0 := by
    have hop := (H.gradedPure (p + q - 1)).opposed p
    have heq : (p + q - 1) - p + 1 = q := by omega
    rw [heq] at hop
    have hmem : H.weightProjection (p + q - 1) xW ∈
        (H.gradedPure (p + q - 1)).hodge.step p ⊓
          conjSubmodule ((H.gradedPure (p + q - 1)).hodge.step q) := ⟨hF, hG⟩
    rw [hop.inf_eq_bot] at hmem
    exact hmem
  have h := (H.weightProjection_eq_zero (p + q - 1) xW).mp hzero
  have heq : (p + q - 1) - 1 = p + q - 2 := by omega
  simpa only [heq] using h

/-- A kernel vector at one weight is a kernel vector in the shifted Deligne component. -/
theorem deligne_kernel_shift (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ⊓ H.weight.fieldComplexify.step (p + q - 1) ≤
      H.deligneComponent p (q - 1) ⊓ H.weight.fieldComplexify.step (p + (q - 1) - 1) := by
  intro x hx
  have hW := H.deligne_predecessor_reduction p q x hx.1 hx.2
  constructor
  · refine ⟨⟨hx.1.1.1, ?_⟩, ?_⟩
    · have heq : p + (q - 1) = p + q - 1 := by omega
      simpa only [heq] using hx.2
    · exact H.deligneEnvelope_predecessor_le p q ⟨hx.1.2, hx.2⟩
  · have heq : p + (q - 1) - 1 = p + q - 2 := by omega
    rw [heq]
    exact hW

/-- Repeated reduction to the separated bottom weight proves that the Deligne projection has no kernel. -/
theorem deligne_kernel_vector_eq_zero (H : FieldMixedHodgeStructure K V) (p q : ℤ)
    (x : FieldComplexification.Carrier (K:=K) V)
    (hx : x ∈ H.deligneComponent p q ⊓ H.weight.fieldComplexify.step (p + q - 1)) : x = 0 := by
  obtain ⟨a, b, ha, hb⟩ := H.weight.fieldComplexify.bounded
  have hlow : ∀ r : ℤ, r ≤ a - p → ∀ y : FieldComplexification.Carrier (K:=K) V,
      y ∈ H.deligneComponent p r ⊓ H.weight.fieldComplexify.step (p + r - 1) → y = 0 := by
    intro r hr y hy
    have hmem : y ∈ H.weight.fieldComplexify.step a :=
      H.weight.fieldComplexify.monotone (by omega) hy.2
    rw [ha] at hmem
    exact hmem
  by_cases hq : q ≤ a - p
  · exact hlow q hq x hx
  · have hup : ∀ r : ℤ, a - p ≤ r → ∀ y : FieldComplexification.Carrier (K:=K) V,
        y ∈ H.deligneComponent p r ⊓ H.weight.fieldComplexify.step (p + r - 1) → y = 0 := by
      apply Int.leInduction
      · exact hlow (a - p) le_rfl
      · intro r hr ih y hy
        have hshift := H.deligne_kernel_shift p (r + 1) hy
        have heq : r + 1 - 1 = r := by omega
        rw [heq] at hshift
        exact ih y hshift
    exact hup q (by omega) x hx

/-- The actual Deligne component meets the preceding weight subspace trivially. -/
theorem deligneComponent_disjoint_predecessor (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    Disjoint (H.deligneComponent p q) (H.weight.fieldComplexify.step (p + q - 1)) := by
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro x hx
  exact H.deligne_kernel_vector_eq_zero p q x hx

/-- Injectivity of the canonical projection is proved by genuine weight induction. -/
theorem deligneProjection_injective (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    Function.Injective (H.deligneProjection p q) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro x hx
  have hproj : H.weightProjection (p + q)
      ⟨x, H.deligneComponent_le_weight p q x.property⟩ = 0 :=
    congrArg (fun y : (H.gradedPure (p + q)).component p q => (y : FieldComplexification.Carrier (K:=K) (H.weight.Graded (p + q)))) hx
  have hW := (H.weightProjection_eq_zero (p + q) _).mp hproj
  apply Subtype.ext
  exact H.deligne_kernel_vector_eq_zero p q x ⟨x.property, hW⟩

/-- Conjugate filtered classes also admit actual conjugate-filtered lifts. -/
theorem mem_graded_conj_hodge_iff (H : FieldMixedHodgeStructure K V) (n q : ℤ)
    (z : FieldComplexification.Carrier (K:=K) (H.weight.Graded n)) :
    z ∈ conjSubmodule ((H.gradedPure n).hodge.step q) ↔
      ∃ x : H.weight.fieldComplexify.step n,
        (x : FieldComplexification.Carrier (K:=K) V) ∈ conjSubmodule (H.hodge.step q) ∧ H.weightProjection n x = z := by
  constructor
  · intro hz
    rw [mem_conjSubmodule] at hz
    obtain ⟨y, hy, hyproj⟩ := (H.mem_graded_hodge_iff n q (conj z)).mp hz
    refine ⟨FieldAmbientGraded.ambientNumeratorConj (H.weight.step n) y, ?_, ?_⟩
    · rw [mem_conjSubmodule]
      change conj (conj (y : FieldComplexification.Carrier (K:=K) V)) ∈ H.hodge.step q
      simpa only [conj_conj] using hy
    · rw [H.weightProjection_conjugation n y, hyproj, conj_conj]
  · rintro ⟨x, hx, rfl⟩
    exact H.weightProjection_mem_conj_hodge n q x hx

/-- Opposedness on the genuine graded quotient gives a three-term ambient weight decomposition. -/
theorem weight_step_le_hodge_conj_predecessor (H : FieldMixedHodgeStructure K V) (n p : ℤ) :
    H.weight.fieldComplexify.step n ≤
      (H.hodge.step p ⊓ H.weight.fieldComplexify.step n) ⊔
        (conjSubmodule (H.hodge.step (n - p + 1)) ⊓ H.weight.fieldComplexify.step n) ⊔
          H.weight.fieldComplexify.step (n - 1) := by
  intro x hxW
  let xW : H.weight.fieldComplexify.step n := ⟨x, hxW⟩
  have hproj : H.weightProjection n xW ∈
      (H.gradedPure n).hodge.step p ⊔ conjSubmodule ((H.gradedPure n).hodge.step (n - p + 1)) := by
    rw [((H.gradedPure n).opposed p).sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hproj
  obtain ⟨xa, hxa, hxaproj⟩ := (H.mem_graded_hodge_iff n p a).mp ha
  obtain ⟨xb, hxb, hxbproj⟩ := (H.mem_graded_conj_hodge_iff n (n - p + 1) b).mp hb
  let rW : H.weight.fieldComplexify.step n := xW - xa - xb
  have hrproj : H.weightProjection n rW = 0 := by
    change H.weightProjection n (xW - xa - xb) = 0
    rw [map_sub, map_sub, hxaproj, hxbproj, ← hab]
    abel
  have hrW : (rW : FieldComplexification.Carrier (K:=K) V) ∈ H.weight.fieldComplexify.step (n - 1) :=
    (H.weightProjection_eq_zero n rW).mp hrproj
  have heq : (xa : FieldComplexification.Carrier (K:=K) V) + (xb : FieldComplexification.Carrier (K:=K) V) + (rW : FieldComplexification.Carrier (K:=K) V) = x := by
    change (xa : FieldComplexification.Carrier (K:=K) V) + (xb : FieldComplexification.Carrier (K:=K) V) + (x - (xa : FieldComplexification.Carrier (K:=K) V) - (xb : FieldComplexification.Carrier (K:=K) V)) = x
    abel
  rw [← heq]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨hxa, xa.property⟩ ⟨hxb, xb.property⟩) hrW

/-- The first correction term is the weight-two-lower conjugate step. -/
theorem deligneLower_first_le (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    conjSubmodule (H.hodge.step (q - 1)) ⊓ H.weight.fieldComplexify.step (p + q - 2) ≤
      H.deligneLower p q := by
  have h := le_iSup (fun j : ℕ => conjSubmodule (H.hodge.step (q - (j : ℤ) - 1)) ⊓
    H.weight.fieldComplexify.step (p + q - (j : ℤ) - 2)) 0
  unfold deligneLower
  simpa only [Nat.cast_zero, sub_zero] using h

/-- Correction terms at the previous weight appear among the successor correction terms. -/
theorem deligneLower_shift_le (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneLower p (q - 1) ≤ H.deligneLower p q := by
  apply iSup_le
  intro j
  have hq : (q - 1) - (j : ℤ) - 1 = q - ((j + 1 : ℕ) : ℤ) - 1 := by omega
  have hw : p + (q - 1) - (j : ℤ) - 2 = p + q - ((j + 1 : ℕ) : ℤ) - 2 := by omega
  rw [hq, hw]
  exact le_iSup (fun t : ℕ => conjSubmodule (H.hodge.step (q - (t : ℤ) - 1)) ⊓
    H.weight.fieldComplexify.step (p + q - (t : ℤ) - 2)) (j + 1)

/-- Weight induction absorbs every sufficiently low vector into a Hodge term and Deligne corrections. -/
theorem weight_lower_le_hodge_deligneLower (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.weight.fieldComplexify.step (p + q - 2) ≤ H.hodge.step p ⊔ H.deligneLower p q := by
  obtain ⟨a, b, ha, hb⟩ := H.weight.fieldComplexify.bounded
  have hlow : ∀ r : ℤ, r ≤ a - p + 2 →
      H.weight.fieldComplexify.step (p + r - 2) ≤ H.hodge.step p ⊔ H.deligneLower p r := by
    intro r hr
    have hle : H.weight.fieldComplexify.step (p + r - 2) ≤ H.weight.fieldComplexify.step a :=
      H.weight.fieldComplexify.monotone (by omega)
    rw [ha] at hle
    exact hle.trans bot_le
  by_cases hq : q ≤ a - p + 2
  · exact hlow q hq
  · have hup : ∀ r : ℤ, a - p + 2 ≤ r →
        H.weight.fieldComplexify.step (p + r - 2) ≤ H.hodge.step p ⊔ H.deligneLower p r := by
      apply Int.leInduction
      · exact hlow (a - p + 2) le_rfl
      · intro r hr ih
        have ht := H.weight_step_le_hodge_conj_predecessor (p + (r + 1) - 2) p
        have hidx : (p + (r + 1) - 2) - p + 1 = (r + 1) - 1 := by omega
        rw [hidx] at ht
        apply ht.trans
        apply sup_le
        · apply sup_le
          · exact inf_le_left.trans le_sup_left
          · exact (H.deligneLower_first_le p (r + 1)).trans le_sup_right
        · have hw : p + (r + 1) - 2 - 1 = p + r - 2 := by omega
          rw [hw]
          have hs := H.deligneLower_shift_le p (r + 1)
          have heq : r + 1 - 1 = r := by omega
          rw [heq] at hs
          exact ih.trans (sup_le_sup_left hs _)
    exact hup q (by omega)

/-- The Hodge correction can itself be kept inside the same ambient weight subspace. -/
theorem weight_lower_le_restricted_hodge_deligneLower (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.weight.fieldComplexify.step (p + q - 2) ≤
      (H.hodge.step p ⊓ H.weight.fieldComplexify.step (p + q - 2)) ⊔ H.deligneLower p q := by
  have hL := H.deligneLower_le_weight p q
  calc
    H.weight.fieldComplexify.step (p + q - 2) =
        H.weight.fieldComplexify.step (p + q - 2) ⊓ H.weight.fieldComplexify.step (p + q - 2) :=
      (inf_idem _).symm
    _ ≤ (H.hodge.step p ⊔ H.deligneLower p q) ⊓ H.weight.fieldComplexify.step (p + q - 2) :=
      inf_le_inf (H.weight_lower_le_hodge_deligneLower p q) le_rfl
    _ = H.deligneLower p q ⊔
        (H.hodge.step p ⊓ H.weight.fieldComplexify.step (p + q - 2)) := by
      rw [sup_comm, sup_inf_assoc_of_le _ hL]
    _ = _ := sup_comm _ _

/-- The preceding weight space is exhausted by a filtered term and the explicit Deligne envelope. -/
theorem weight_predecessor_le_hodge_envelope (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.weight.fieldComplexify.step (p + q - 1) ≤
      (H.hodge.step p ⊓ H.weight.fieldComplexify.step (p + q - 1)) ⊔ H.deligneEnvelope p q := by
  have ht := H.weight_step_le_hodge_conj_predecessor (p + q - 1) p
  have hq : (p + q - 1) - p + 1 = q := by omega
  have hw : (p + q - 1) - 1 = p + q - 2 := by omega
  rw [hq, hw] at ht
  apply ht.trans
  apply sup_le
  · apply sup_le
    · exact le_sup_left
    · apply le_sup_of_le_right
      apply le_sup_of_le_left
      exact inf_le_inf_left _ (H.weight.fieldComplexify.monotone (by omega))
  · apply (H.weight_lower_le_restricted_hodge_deligneLower p q).trans
    apply sup_le
    · apply le_sup_of_le_left
      exact inf_le_inf_left _ (H.weight.fieldComplexify.monotone (by omega))
    · exact le_sup_of_le_right le_sup_right

/-- Every pure graded component has a representative in Deligne's explicitly defined subspace. -/
theorem deligneProjection_surjective (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    Function.Surjective (H.deligneProjection p q) := by
  intro z
  have hz : (z : FieldComplexification.Carrier (K:=K) (H.weight.Graded (p + q))) ∈
      (H.gradedPure (p + q)).hodge.step p ⊓ conjSubmodule ((H.gradedPure (p + q)).hodge.step q) := by
    exact ⟨(H.gradedPure (p + q)).component_le_step p q z.property,
      (H.gradedPure (p + q)).component_le_conj_step p q z.property⟩
  obtain ⟨x, hxF, hxproj⟩ := (H.mem_graded_hodge_iff (p + q) p z).mp hz.1
  obtain ⟨y, hyG, hyproj⟩ := (H.mem_graded_conj_hodge_iff (p + q) q z).mp hz.2
  have hdproj : H.weightProjection (p + q) (x - y) = 0 := by
    rw [map_sub, hxproj, hyproj, sub_self]
  have hdW : (x : FieldComplexification.Carrier (K:=K) V) - (y : FieldComplexification.Carrier (K:=K) V) ∈
      H.weight.fieldComplexify.step (p + q - 1) :=
    (H.weightProjection_eq_zero (p + q) (x - y)).mp hdproj
  have hdcover := H.weight_predecessor_le_hodge_envelope p q hdW
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hdcover
  let v : FieldComplexification.Carrier (K:=K) V := (x : FieldComplexification.Carrier (K:=K) V) - a
  have hvF : v ∈ H.hodge.step p := Submodule.sub_mem _ hxF ha.1
  have haW : a ∈ H.weight.fieldComplexify.step (p + q) :=
    H.weight.fieldComplexify.monotone (by omega) ha.2
  have hvW : v ∈ H.weight.fieldComplexify.step (p + q) := Submodule.sub_mem _ x.property haW
  have hveq : v = (y : FieldComplexification.Carrier (K:=K) V) + b := by
    change (x : FieldComplexification.Carrier (K:=K) V) - a = (y : FieldComplexification.Carrier (K:=K) V) + b
    calc
      (x : FieldComplexification.Carrier (K:=K) V) - a = ((x : FieldComplexification.Carrier (K:=K) V) - (y : FieldComplexification.Carrier (K:=K) V)) + (y : FieldComplexification.Carrier (K:=K) V) - a := by abel
      _ = (a + b) + (y : FieldComplexification.Carrier (K:=K) V) - a := by rw [hab]
      _ = (y : FieldComplexification.Carrier (K:=K) V) + b := by abel
  have hvEnv : v ∈ H.deligneEnvelope p q := by
    rw [hveq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hyG, y.property⟩) hb
  let vI : H.deligneComponent p q := ⟨v, ⟨⟨hvF, hvW⟩, hvEnv⟩⟩
  refine ⟨vI, ?_⟩
  apply Subtype.ext
  change H.weightProjection (p + q) ⟨v, hvW⟩ = (z : FieldComplexification.Carrier (K:=K) (H.weight.Graded (p + q)))
  have hvsub : v - (x : FieldComplexification.Carrier (K:=K) V) ∈ H.weight.fieldComplexify.step (p + q - 1) := by
    have heq : v - (x : FieldComplexification.Carrier (K:=K) V) = -a := by dsimp [v]; abel
    rw [heq]
    exact Submodule.neg_mem _ ha.2
  exact (H.weightProjection_eq_of_sub_mem (p + q) ⟨v, hvW⟩ x hvsub).trans hxproj

/-- Deligne's weight-graded projection is a proved complex-linear isomorphism. -/
def deligneProjectionEquiv (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ≃ₗ[ℂ] (H.gradedPure (p + q)).component p q :=
  LinearEquiv.ofBijective (H.deligneProjection p q)
    ⟨H.deligneProjection_injective p q, H.deligneProjection_surjective p q⟩

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge












