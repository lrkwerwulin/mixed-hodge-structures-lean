import CodexAIGCFieldDeligneDecomposition
import CodexAIGCFieldDeligneProjection

/-! Weak conjugation for the actual Deligne formula (Lemma-Definition 3.4,
book p.64, split PDF page 4). The stronger lower-both-indices congruence and
uniqueness in Remark 3.5 (book p.65) are separate targets. Conjugacy is derived
from actual quotient conjugation and the proved projection equivalence. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge

open FieldComplexification

variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

namespace FieldMixedHodgeStructure

/-- Every conjugate component vector agrees with an actual component vector
in the genuine weight quotient; the difference has lower weight. -/
theorem conj_deligneComponent_lift_mod_predecessor (H : FieldMixedHodgeStructure K V)
    (p q : ℤ) (x : FieldComplexification.Carrier (K:=K) V) (hx : x ∈ conjSubmodule (H.deligneComponent q p)) :
    ∃ y, y ∈ H.deligneComponent p q ∧
      x - y ∈ H.weight.fieldComplexify.step (p + q - 1) := by
  have hxbar : conj x ∈ H.deligneComponent q p := (mem_conjSubmodule _ x).mp hx
  have hxbarW : conj x ∈ H.weight.fieldComplexify.step (p + q) := by
    simpa only [add_comm q p] using H.deligneComponent_le_weight q p hxbar
  have hxW : x ∈ H.weight.fieldComplexify.step (p + q) := by
    have h := (mem_conjSubmodule (H.weight.fieldComplexify.step (p + q)) x).mpr hxbarW
    simpa only [IncreasingFiltration.fieldComplexify_self_conjugation] using h
  let xW : H.weight.fieldComplexify.step (p + q) := ⟨x, hxW⟩
  let xbarW : H.weight.fieldComplexify.step (p + q) := ⟨conj x, hxbarW⟩
  let xbarI : H.deligneComponent q p := ⟨conj x, hxbar⟩
  have hzbar : H.weightProjection (p + q) xbarW ∈
      (H.gradedPure (p + q)).component q p := by
    have h := (H.deligneProjectionEquivOfWeight q p (p + q) (by omega) xbarI).property
    rw [H.deligneProjectionEquivOfWeight_coe] at h
    exact h
  have hconj : H.weightProjection (p + q) xW =
      conj (H.weightProjection (p + q) xbarW) := by
    rw [← H.weightProjection_conjugation (p + q) xbarW]
    congr 1
    apply Subtype.ext
    change x = conj (conj x)
    exact (conj_conj x).symm
  have hz : H.weightProjection (p + q) xW ∈ (H.gradedPure (p + q)).component p q := by
    rw [hconj, ← (H.gradedPure (p + q)).conj_component q p]
    apply (mem_conjSubmodule _ _).mpr
    simpa only [conj_conj] using hzbar
  let e := H.deligneProjectionEquiv p q
  let yI := e.symm ⟨H.weightProjection (p + q) xW, hz⟩
  let yW : H.weight.fieldComplexify.step (p + q) :=
    ⟨yI, H.deligneComponent_le_weight p q yI.property⟩
  have hyproj : H.weightProjection (p + q) yW = H.weightProjection (p + q) xW :=
    congrArg Subtype.val (e.apply_symm_apply ⟨H.weightProjection (p + q) xW, hz⟩)
  refine ⟨yI, yI.property, ?_⟩
  apply (H.weightProjection_eq_zero (p + q) (xW - yW)).mp
  rw [map_sub, hyproj, sub_self]

theorem conj_deligneComponent_le_sup_predecessor (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    conjSubmodule (H.deligneComponent q p) ≤
      H.deligneComponent p q ⊔ H.weight.fieldComplexify.step (p + q - 1) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := H.conj_deligneComponent_lift_mod_predecessor p q x hx
  exact Submodule.mem_sup.mpr ⟨y, hy, x - y, hxy, by abel⟩

theorem deligneComponent_le_conj_sup_predecessor (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ≤
      conjSubmodule (H.deligneComponent q p) ⊔ H.weight.fieldComplexify.step (p + q - 1) := by
  have h := Submodule.map_mono (f := conj.toLinearMap)
    (H.conj_deligneComponent_le_sup_predecessor q p)
  change conjSubmodule (conjSubmodule (H.deligneComponent p q)) ≤
    conjSubmodule (H.deligneComponent q p ⊔ H.weight.fieldComplexify.step (q + p - 1)) at h
  simpa only [conjSubmodule_conjSubmodule, conjSubmodule_sup,
    IncreasingFiltration.fieldComplexify_self_conjugation, add_comm q p] using h

/-- Deligne's weak splitting has actual triangular conjugation modulo the
preceding weight subspace, expressed as equality of ambient subspace sums. -/
theorem deligne_weak_conjugation (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ⊔ H.weight.fieldComplexify.step (p + q - 1) =
      conjSubmodule (H.deligneComponent q p) ⊔ H.weight.fieldComplexify.step (p + q - 1) := by
  apply le_antisymm
  · exact sup_le (H.deligneComponent_le_conj_sup_predecessor p q) le_sup_right
  · exact sup_le (H.conj_deligneComponent_le_sup_predecessor p q) le_sup_right

@[simp] theorem conj_mem_complex_weight (H : FieldMixedHodgeStructure K V) (n : ℤ) (x : FieldComplexification.Carrier (K:=K) V) :
    conj x ∈ H.weight.fieldComplexify.step n ↔ x ∈ H.weight.fieldComplexify.step n := by
  rw [← mem_conjSubmodule, IncreasingFiltration.fieldComplexify_self_conjugation]

/-- The explicit correction terms start two weights lower. Opposedness
therefore eliminates the first lower-weight discrepancy as well. -/
theorem conj_deligneComponent_lift_mod_two_lower (H : FieldMixedHodgeStructure K V)
    (p q : ℤ) (x : FieldComplexification.Carrier (K:=K) V) (hx : x ∈ conjSubmodule (H.deligneComponent q p)) :
    ∃ y, y ∈ H.deligneComponent p q ∧
      x - y ∈ H.weight.fieldComplexify.step (p + q - 2) := by
  obtain ⟨y, hy, hxyW⟩ := H.conj_deligneComponent_lift_mod_predecessor p q x hx
  have hxbar : conj x ∈ H.deligneComponent q p := (mem_conjSubmodule _ x).mp hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxbar.2
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp hy.2
  have hbW : b ∈ H.weight.fieldComplexify.step (p + q - 2) := by
    have h := H.deligneLower_le_weight q p hb
    have hi : q + p - 2 = p + q - 2 := by omega
    rwa [hi] at h
  have hcbW : conj b ∈ H.weight.fieldComplexify.step (p + q - 2) :=
    (H.conj_mem_complex_weight _ b).mpr hbW
  have hdW : d ∈ H.weight.fieldComplexify.step (p + q - 2) := H.deligneLower_le_weight p q hd
  have hcbW' : conj b ∈ H.weight.fieldComplexify.step (p + q - 1) :=
    H.weight.fieldComplexify.monotone (by omega) hcbW
  have hdW' : d ∈ H.weight.fieldComplexify.step (p + q - 1) :=
    H.weight.fieldComplexify.monotone (by omega) hdW
  have hxsum : conj a + conj b = x := by
    simpa only [map_add, conj_conj] using congrArg conj hab
  have hFrep : conj a - y ∈ H.hodge.step p :=
    (H.hodge.step p).sub_mem ((mem_conjSubmodule _ a).mp ha.1) hy.1.1
  have hGrep : x - c ∈ conjSubmodule (H.hodge.step q) :=
    (conjSubmodule (H.hodge.step q)).sub_mem ((mem_conjSubmodule _ x).mpr hxbar.1.1) hc.1
  have hFrepeq : conj a - y = (x - y) - conj b := by rw [← hxsum]; abel
  have hGrepeq : x - c = (x - y) + d := by rw [← hcd]; abel
  have hFrepW : conj a - y ∈ H.weight.fieldComplexify.step (p + q - 1) := by
    rw [hFrepeq]
    exact (H.weight.fieldComplexify.step _).sub_mem hxyW hcbW'
  have hGrepW : x - c ∈ H.weight.fieldComplexify.step (p + q - 1) := by
    rw [hGrepeq]
    exact (H.weight.fieldComplexify.step _).add_mem hxyW hdW'
  let w : H.weight.fieldComplexify.step (p + q - 1) := ⟨x - y, hxyW⟩
  let u : H.weight.fieldComplexify.step (p + q - 1) := ⟨conj a - y, hFrepW⟩
  let v : H.weight.fieldComplexify.step (p + q - 1) := ⟨x - c, hGrepW⟩
  have hwu : (w : FieldComplexification.Carrier (K:=K) V) - (u : FieldComplexification.Carrier (K:=K) V) ∈
      H.weight.fieldComplexify.step ((p + q - 1) - 1) := by
    have heq : (w : FieldComplexification.Carrier (K:=K) V) - (u : FieldComplexification.Carrier (K:=K) V) = conj b := by
      change (x - y) - (conj a - y) = conj b
      rw [← hxsum]; abel
    rw [heq]
    have hi : (p + q - 1) - 1 = p + q - 2 := by omega
    rwa [hi]
  have hwv : (w : FieldComplexification.Carrier (K:=K) V) - (v : FieldComplexification.Carrier (K:=K) V) ∈
      H.weight.fieldComplexify.step ((p + q - 1) - 1) := by
    have heq : (w : FieldComplexification.Carrier (K:=K) V) - (v : FieldComplexification.Carrier (K:=K) V) = -d := by
      change (x - y) - (x - c) = -d
      rw [← hcd]; abel
    rw [heq]
    have hi : (p + q - 1) - 1 = p + q - 2 := by omega
    rw [hi]
    exact (H.weight.fieldComplexify.step _).neg_mem hdW
  have hF : H.weightProjection (p + q - 1) w ∈ (H.gradedPure (p + q - 1)).hodge.step p := by
    rw [H.weightProjection_eq_of_sub_mem _ w u hwu]
    exact H.weightProjection_mem_hodge _ p u hFrep
  have hG : H.weightProjection (p + q - 1) w ∈
      conjSubmodule ((H.gradedPure (p + q - 1)).hodge.step q) := by
    rw [H.weightProjection_eq_of_sub_mem _ w v hwv]
    exact H.weightProjection_mem_conj_hodge _ q v hGrep
  have hop := (H.gradedPure (p + q - 1)).opposed p
  have hi : (p + q - 1) - p + 1 = q := by omega
  rw [hi] at hop
  have hzero : H.weightProjection (p + q - 1) w = 0 :=
    Submodule.disjoint_def.mp hop.disjoint _ hF hG
  have hw := (H.weightProjection_eq_zero (p + q - 1) w).mp hzero
  have hwindex : (p + q - 1) - 1 = p + q - 2 := by omega
  exact ⟨y, hy, by simpa only [hwindex] using hw⟩

theorem conj_deligneComponent_le_sup_two_lower (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    conjSubmodule (H.deligneComponent q p) ≤
      H.deligneComponent p q ⊔ H.weight.fieldComplexify.step (p + q - 2) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := H.conj_deligneComponent_lift_mod_two_lower p q x hx
  exact Submodule.mem_sup.mpr ⟨y, hy, x - y, hxy, by abel⟩

theorem deligne_conjugation_mod_two_lower (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ⊔ H.weight.fieldComplexify.step (p + q - 2) =
      conjSubmodule (H.deligneComponent q p) ⊔ H.weight.fieldComplexify.step (p + q - 2) := by
  have h := Submodule.map_mono (f := conj.toLinearMap)
    (H.conj_deligneComponent_le_sup_two_lower q p)
  change conjSubmodule (conjSubmodule (H.deligneComponent p q)) ≤
    conjSubmodule (H.deligneComponent q p ⊔ H.weight.fieldComplexify.step (q + p - 2)) at h
  have hback : H.deligneComponent p q ≤
      conjSubmodule (H.deligneComponent q p) ⊔ H.weight.fieldComplexify.step (p + q - 2) := by
    simpa only [conjSubmodule_conjSubmodule, conjSubmodule_sup,
      IncreasingFiltration.fieldComplexify_self_conjugation, add_comm q p] using h
  exact le_antisymm (sup_le hback le_sup_right)
    (sup_le (H.conj_deligneComponent_le_sup_two_lower p q) le_sup_right)

end FieldMixedHodgeStructure

end CodexAIGC.MixedHodge
