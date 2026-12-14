import CodexAIGCFieldDeligneConjugation
import CodexAIGCFieldBifilteredStrictness

/-! The two-index triangular condition and uniqueness for the actual Deligne splitting. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace FieldMixedHodgeStructure

def deligneFirstBelow (H : FieldMixedHodgeStructure K V) (p : ℤ) : Submodule ℂ (FieldComplexification.Carrier (K:=K) V) :=
  ⨆ i : ℤ × ℤ, ⨆ (_ : i.1<p), H.deligneComponent i.1 i.2

def deligneLowerBoth (H : FieldMixedHodgeStructure K V) (p q : ℤ) : Submodule ℂ (FieldComplexification.Carrier (K:=K) V) :=
  ⨆ i : ℤ × ℤ, ⨆ (_ : i.1<p ∧ i.2<q), H.deligneComponent i.1 i.2

theorem deligneFirstBelow_mono (H : FieldMixedHodgeStructure K V) {p q : ℤ} (h : p ≤ q) :
    H.deligneFirstBelow p  ≤  H.deligneFirstBelow q := by
  exact iSup_le fun i => iSup_le fun hi => le_iSup_of_le i (le_iSup_of_le (by omega) le_rfl)

private theorem conj_bifiltered_le_firstBelow_of_bound (H : FieldMixedHodgeStructure K V) (m n t : ℤ)
    (hn : n ≤ m)
    (ih : ∀ a b : ℤ, a+b ≤ m → conjSubmodule (H.deligneComponent a b)  ≤  H.deligneFirstBelow (b+1)) :
    conjSubmodule (H.hodge.step t) ⊓ H.weight.fieldComplexify.step n  ≤  H.deligneFirstBelow (n-t+1) := by
  rw [← IncreasingFiltration.fieldComplexify_self_conjugation H.weight n, ← conjSubmodule_inf,
    H.bifiltered_step_eq_iSup t n, conjSubmodule_iSup]
  refine iSup_le fun i => ?_
  exact (ih i.val.1 i.val.2 (by have := i.property; omega)).trans
    (H.deligneFirstBelow_mono (by have := i.property; omega))

private theorem conj_component_firstBelow_step (H : FieldMixedHodgeStructure K V) (m p q : ℤ)
    (hn : p+q=m+1)
    (ih : ∀ a b : ℤ, a+b ≤ m → conjSubmodule (H.deligneComponent a b)  ≤  H.deligneFirstBelow (b+1)) :
    conjSubmodule (H.deligneComponent q p)  ≤  H.deligneFirstBelow (p+1) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := H.conj_deligneComponent_lift_mod_predecessor p q x hx
  obtain ⟨c,hc,d,hd,hcd⟩ := Submodule.mem_sup.mp hy.2
  have hL : H.deligneLower p q  ≤  H.deligneFirstBelow p := by
    unfold deligneLower
    refine iSup_le fun j => ?_
    have h := H.conj_bifiltered_le_firstBelow_of_bound m (p+q-j-2) (q-j-1) (by omega) ih
    convert h using 1; congr 1; omega
  have hdB := hL hd
  have hxbar : x ∈ conjSubmodule (H.hodge.step q) :=
    (mem_conjSubmodule _ _).mpr (H.deligneComponent_le_hodge q p ((mem_conjSubmodule _ _).mp hx))
  have hxcW : x-c ∈ H.weight.fieldComplexify.step m := by
    have heq : x-c = (x-y)+d := by rw [← hcd]; abel
    rw [heq]
    exact (H.weight.fieldComplexify.step m).add_mem (by simpa [hn] using hxy)
      (H.weight.fieldComplexify.monotone (by omega) (H.deligneLower_le_weight p q hd))
  have hxc : x-c ∈ H.deligneFirstBelow p := by
    have h := H.conj_bifiltered_le_firstBelow_of_bound m m q le_rfl ih
    have hi : m-q+1=p := by omega
    rw [hi] at h
    exact h ⟨(conjSubmodule (H.hodge.step q)).sub_mem hxbar hc.1,hxcW⟩
  have hdiff : x-y ∈ H.deligneFirstBelow p := by
    have heq : x-y = (x-c)-d := by rw [← hcd]; abel
    rw [heq]
    exact (H.deligneFirstBelow p).sub_mem hxc hdB
  have hyB : y ∈ H.deligneFirstBelow (p+1) := by
    have hh : H.deligneComponent p q  ≤  H.deligneFirstBelow (p+1) :=
      le_iSup_of_le (p,q) (le_iSup_of_le (by omega) le_rfl)
    exact hh hy
  have hxEq : x=y+(x-y) := by abel
  rw [hxEq]
  exact Submodule.add_mem _ hyB (H.deligneFirstBelow_mono (by omega) hdiff)

/-- Conjugation cannot create a component with first index above the reflected first index. -/
theorem conj_deligneComponent_le_firstBelow (H : FieldMixedHodgeStructure K V) (a b : ℤ) :
    conjSubmodule (H.deligneComponent a b)  ≤  H.deligneFirstBelow (b+1) := by
  obtain ⟨c,d,hc,hd⟩ := H.weight.fieldComplexify.bounded
  have hlow : ∀ m : ℤ, m ≤ c → ∀ a b : ℤ, a+b ≤ m →
      conjSubmodule (H.deligneComponent a b)  ≤  H.deligneFirstBelow (b+1) := by
    intro m hm a b hab x hx
    have hw : x ∈ H.weight.fieldComplexify.step c := by
      have hh := H.deligneComponent_le_weight a b ((mem_conjSubmodule _ _).mp hx)
      have hh' : x ∈ H.weight.fieldComplexify.step (a+b) := (H.conj_mem_complex_weight _ x).mp hh
      exact H.weight.fieldComplexify.monotone (by omega) hh'
    rw [hc] at hw
    have hx0 : x=0 := hw
    rw [hx0]
    exact Submodule.zero_mem _
  by_cases hab : a+b ≤ c
  · exact hlow c le_rfl a b hab
  · have hup : ∀ m : ℤ, c ≤ m → ∀ a b : ℤ, a+b ≤ m →
        conjSubmodule (H.deligneComponent a b)  ≤  H.deligneFirstBelow (b+1) := by
      apply Int.leInduction
      · exact hlow c le_rfl
      · intro m hm ih a b hab
        by_cases hh : a+b ≤ m
        · exact ih a b hh
        · exact H.conj_component_firstBelow_step m b a (by omega) ih
    exact hup (a+b) (by omega) a b le_rfl

/-- The conjugate filtration on a weight step has the precise reflected first-index bound. -/
theorem conj_bifiltered_le_firstBelow (H : FieldMixedHodgeStructure K V) (n t : ℤ) :
    conjSubmodule (H.hodge.step t) ⊓ H.weight.fieldComplexify.step n  ≤  H.deligneFirstBelow (n-t+1) :=
  H.conj_bifiltered_le_firstBelow_of_bound n n t le_rfl (fun a b _ => H.conj_deligneComponent_le_firstBelow a b)

private theorem deligneLower_le_firstBelow (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneLower p q  ≤  H.deligneFirstBelow p := by
  unfold deligneLower
  refine iSup_le fun j => ?_
  have h := H.conj_bifiltered_le_firstBelow (p+q-j-2) (q-j-1)
  convert h using 1; congr 1; omega

private theorem conj_deligneLower_le_hodge_lowerBoth (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    conjSubmodule (H.deligneLower q p)  ≤  H.hodge.step p ⊔ H.deligneLowerBoth p q := by
  unfold deligneLower
  simp only [conjSubmodule_iSup, conjSubmodule_inf, conjSubmodule_conjSubmodule,
    IncreasingFiltration.fieldComplexify_self_conjugation]
  refine iSup_le fun j => ?_
  rw [H.bifiltered_step_eq_iSup]
  refine iSup_le fun i => ?_
  by_cases hi : p  ≤  i.val.1
  · exact (H.deligneComponent_le_hodge i.val.1 i.val.2).trans
      ((H.hodge.antitone hi).trans le_sup_left)
  · have hboth : i.val.1<p ∧ i.val.2<q := by have := i.property; omega
    have hh : H.deligneComponent i.val.1 i.val.2  ≤  H.deligneLowerBoth p q := by
      unfold deligneLowerBoth
      exact le_iSup_of_le i.val (le_iSup_of_le hboth le_rfl)
    exact hh.trans le_sup_right

private theorem hodge_disjoint_firstBelow (H : FieldMixedHodgeStructure K V) (p : ℤ) :
    Disjoint (H.hodge.step p) (H.deligneFirstBelow p) := by
  rw [H.deligne_hodge_eq_iSup]
  simp only [iSup_subtype]
  exact H.deligneComponents_isInternal.submodule_iSupIndep.disjoint_biSup_biSup
    (s := {i : ℤ × ℤ | p  ≤  i.1}) (t := {i : ℤ × ℤ | i.1<p})
    (Set.disjoint_left.mpr (by intro i hi hj; dsimp at hi hj; omega))

/-- The correction to a conjugate Deligne component is lower in both Hodge indices. -/
theorem conj_deligneComponent_lift_mod_lowerBoth (H : FieldMixedHodgeStructure K V) (p q : ℤ)
    (x : FieldComplexification.Carrier (K:=K) V) (hx : x ∈ conjSubmodule (H.deligneComponent q p)) :
    ∃ y, y ∈ H.deligneComponent p q ∧ x-y ∈ H.deligneLowerBoth p q := by
  obtain ⟨y,hy,hxy⟩ := H.conj_deligneComponent_lift_mod_predecessor p q x hx
  have hxbar := (mem_conjSubmodule _ _).mp hx
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hxbar.2
  have hxa : x=conj a+conj b := by simpa only [map_add,conj_conj] using (congrArg conj hab).symm
  have hxEnv : x ∈ H.hodge.step p ⊔ H.deligneLowerBoth p q := by
    rw [hxa]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ((mem_conjSubmodule _ _).mp ha.1))
      (H.conj_deligneLower_le_hodge_lowerBoth p q ⟨b,hb,rfl⟩)
  have hdEnv : x-y ∈ H.hodge.step p ⊔ H.deligneLowerBoth p q :=
    Submodule.sub_mem _ hxEnv (Submodule.mem_sup_left (H.deligneComponent_le_hodge p q hy))
  obtain ⟨c,hc,d,hd,hcd⟩ := Submodule.mem_sup.mp hy.2
  have hdB := H.deligneLower_le_firstBelow p q hd
  have hxcW : x-c ∈ H.weight.fieldComplexify.step (p+q-1) := by
    have heq : x-c=(x-y)+d := by rw [← hcd]; abel
    rw [heq]
    exact Submodule.add_mem _ hxy (H.deligneLower_le_predecessor p q hd)
  have hxG : x ∈ conjSubmodule (H.hodge.step q) :=
    (mem_conjSubmodule _ _).mpr (H.deligneComponent_le_hodge q p hxbar)
  have hxcB : x-c ∈ H.deligneFirstBelow p := by
    have h := H.conj_bifiltered_le_firstBelow (p+q-1) q
    have hi : p+q-1-q+1=p := by omega
    rw [hi] at h
    exact h ⟨Submodule.sub_mem _ hxG hc.1,hxcW⟩
  have hdiffB : x-y ∈ H.deligneFirstBelow p := by
    have heq : x-y=(x-c)-d := by rw [← hcd]; abel
    rw [heq]
    exact Submodule.sub_mem _ hxcB hdB
  have hL : H.deligneLowerBoth p q  ≤  H.deligneFirstBelow p :=
    iSup_le fun i => iSup_le fun hi => le_iSup_of_le i (le_iSup_of_le hi.1 le_rfl)
  have heq : (H.hodge.step p ⊔ H.deligneLowerBoth p q) ⊓ H.deligneFirstBelow p =
      H.deligneLowerBoth p q := by
    rw [sup_comm, sup_inf_assoc_of_le _ hL, (H.hodge_disjoint_firstBelow p).eq_bot, sup_bot_eq]
  refine ⟨y,hy,?_⟩
  rw [← heq]
  exact ⟨hdEnv,hdiffB⟩

theorem conj_deligneComponent_le_sup_lowerBoth (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    conjSubmodule (H.deligneComponent q p)  ≤  H.deligneComponent p q ⊔ H.deligneLowerBoth p q := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := H.conj_deligneComponent_lift_mod_lowerBoth p q x hx
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,hxy,by abel⟩

private theorem conj_lowerBoth_le (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    conjSubmodule (H.deligneLowerBoth q p)  ≤  H.deligneLowerBoth p q := by
  unfold deligneLowerBoth
  rw [conjSubmodule_iSup]
  refine iSup_le fun i => ?_
  rw [conjSubmodule_iSup]
  refine iSup_le fun hi => ?_
  refine (H.conj_deligneComponent_le_sup_lowerBoth i.2 i.1).trans (sup_le ?_ ?_)
  · exact le_iSup_of_le (i.2,i.1) (le_iSup_of_le ⟨hi.2,hi.1⟩ le_rfl)
  · exact iSup_le fun j => iSup_le fun hj =>
      le_iSup_of_le j (le_iSup_of_le (by omega) le_rfl)

/-- The lower-both-indices error space is itself conjugate after swapping its bounds. -/
theorem deligneLowerBoth_conjugate (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    conjSubmodule (H.deligneLowerBoth q p) = H.deligneLowerBoth p q := by
  apply le_antisymm (H.conj_lowerBoth_le p q)
  have h := Submodule.map_mono (f := conj.toLinearMap) (H.conj_lowerBoth_le q p)
  change conjSubmodule (conjSubmodule (H.deligneLowerBoth p q))  ≤ 
    conjSubmodule (H.deligneLowerBoth q p) at h
  simpa only [conjSubmodule_conjSubmodule] using h

/-- Deligne's full two-index triangular conjugation congruence (Remark 3.5). -/
theorem deligne_conjugation_mod_lowerBoth (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ⊔ H.deligneLowerBoth p q =
      conjSubmodule (H.deligneComponent q p) ⊔ H.deligneLowerBoth p q := by
  have h := Submodule.map_mono (f := conj.toLinearMap)
    (H.conj_deligneComponent_le_sup_lowerBoth q p)
  change conjSubmodule (conjSubmodule (H.deligneComponent p q))  ≤ 
    conjSubmodule (H.deligneComponent q p ⊔ H.deligneLowerBoth q p) at h
  rw [conjSubmodule_conjSubmodule, conjSubmodule_sup, H.deligneLowerBoth_conjugate p q] at h
  exact le_antisymm (sup_le h le_sup_right)
    (sup_le (H.conj_deligneComponent_le_sup_lowerBoth p q) le_sup_right)

/-- Uniqueness among bigradings recovering the actual filtrations and obeying the full triangular condition. -/
theorem deligneSplitting_unique (H : FieldMixedHodgeStructure K V)
    (J : ℤ → ℤ → Submodule ℂ (FieldComplexification.Carrier (K:=K) V))
    (hW : ∀ n, H.weight.fieldComplexify.step n =
      ⨆ i : {i : ℤ × ℤ // i.1+i.2 ≤ n}, J i.val.1 i.val.2)
    (hF : ∀ p, H.hodge.step p =
      ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, J i.val.1 i.val.2)
    (hT : ∀ p q, J p q  ≤  conjSubmodule (J q p) ⊔
      ⨆ i : ℤ × ℤ, ⨆ (_ : i.1<p ∧ i.2<q), J i.1 i.2) :
    ∀ p q, J p q = H.deligneComponent p q := by
  have hJW : ∀ r s, J r s  ≤  H.weight.fieldComplexify.step (r+s) := by
    intro r s
    rw [hW]
    exact le_iSup (fun i : {i : ℤ × ℤ // i.1+i.2 ≤ r+s} => J i.val.1 i.val.2) ⟨(r,s),le_rfl⟩
  have hJF : ∀ r s, J r s  ≤  H.hodge.step r := by
    intro r s
    rw [hF]
    exact le_iSup (fun i : {i : ℤ × ℤ // r ≤ i.1} => J i.val.1 i.val.2) ⟨(r,s),le_rfl⟩
  have hbar : ∀ r s, conjSubmodule (J s r)  ≤ 
      conjSubmodule (H.hodge.step s) ⊓ H.weight.fieldComplexify.step (r+s) := by
    intro r s
    apply le_inf
    · exact Submodule.map_mono (hJF s r)
    · have h := Submodule.map_mono (f := conj.toLinearMap) (hJW s r)
      change conjSubmodule (J s r)  ≤  conjSubmodule (H.weight.fieldComplexify.step (s+r)) at h
      simpa only [IncreasingFiltration.fieldComplexify_self_conjugation,add_comm s r] using h
  have hlowJ : ∀ p q r s, r<p → s<q → J r s  ≤  H.deligneLower p q := by
    intro p q
    obtain ⟨a,b,ha,hb⟩ := H.weight.fieldComplexify.bounded
    have hbase : ∀ m, m ≤ a → ∀ r s, r+s ≤ m → r<p → s<q → J r s  ≤  H.deligneLower p q := by
      intro m hm r s hrs _ _
      have hh : J r s ≤ H.weight.fieldComplexify.step a := (hJW r s).trans (H.weight.fieldComplexify.monotone (by omega))
      rw [ha] at hh
      exact hh.trans bot_le
    have hstep : ∀ m, (∀ r s, r+s ≤ m → r<p → s<q → J r s  ≤  H.deligneLower p q) →
        ∀ r s, r+s ≤ m+1 → r<p → s<q → J r s  ≤  H.deligneLower p q := by
      intro m ih r s hrs hr hs
      by_cases hweight : r+s ≤ m
      · exact ih r s hweight hr hs
      · refine (hT r s).trans (sup_le ?_ ?_)
        · let j : ℕ := (q-s-1).toNat
          have hj : (j : ℤ)=q-s-1 := Int.toNat_of_nonneg (by omega)
          have hh := hbar r s
          unfold deligneLower
          refine hh.trans (le_iSup_of_le j ?_)
          rw [hj]
          have hi : q-(q-s-1)-1=s := by omega
          rw [hi]
          exact inf_le_inf le_rfl (H.weight.fieldComplexify.monotone (by omega))
        · refine iSup_le fun i => iSup_le fun hi => ?_
          exact ih i.1 i.2 (by omega) (by omega) (by omega)
    have hup : ∀ m, a ≤ m → ∀ r s, r+s ≤ m → r<p → s<q → J r s  ≤  H.deligneLower p q := by
      apply Int.leInduction
      · exact hbase a le_rfl
      · intro m hm ih
        exact hstep m ih
    intro r s hr hs
    by_cases hw : r+s ≤ a
    · exact hbase a le_rfl r s hw hr hs
    · exact hup (r+s) (by omega) r s le_rfl hr hs
  have hle : ∀ p q, J p q  ≤  H.deligneComponent p q := by
    intro p q
    refine le_inf (le_inf (hJF p q) (hJW p q)) ?_
    change J p q ≤ (conjSubmodule (H.hodge.step q) ⊓ H.weight.fieldComplexify.step (p+q)) ⊔ H.deligneLower p q
    exact (hT p q).trans (sup_le ((hbar p q).trans le_sup_left) (iSup_le fun i => iSup_le fun hi =>
      (hlowJ p q i.1 i.2 hi.1 hi.2).trans le_sup_right))
  have htop : (⨆ i : ℤ × ℤ, J i.1 i.2) = ⊤ := by
    obtain ⟨a,b,ha,hb⟩ := H.weight.fieldComplexify.bounded
    apply top_unique
    rw [← hb,hW]
    exact iSup_le fun i => le_iSup (fun i : ℤ × ℤ => J i.1 i.2) i.val
  have heq := (H.deligneComponents_isInternal.submodule_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp
    (show (fun i : ℤ × ℤ => J i.1 i.2)  ≤  (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2) from fun i => hle i.1 i.2)
  intro p q
  exact congrFun heq (p,q)

/-- The congruence as stated in Remark 3.5 uniquely characterizes the canonical splitting. -/
theorem deligneSplitting_unique_of_congruence (H : FieldMixedHodgeStructure K V)
    (J : ℤ → ℤ → Submodule ℂ (FieldComplexification.Carrier (K:=K) V))
    (hW : ∀ n, H.weight.fieldComplexify.step n =
      ⨆ i : {i : ℤ × ℤ // i.1+i.2 ≤ n}, J i.val.1 i.val.2)
    (hF : ∀ p, H.hodge.step p =
      ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, J i.val.1 i.val.2)
    (hT : ∀ p q,
      J p q ⊔ (⨆ i : ℤ × ℤ, ⨆ (_ : i.1<p ∧ i.2<q), J i.1 i.2) =
      conjSubmodule (J q p) ⊔ (⨆ i : ℤ × ℤ, ⨆ (_ : i.1<p ∧ i.2<q), J i.1 i.2)) :
    ∀ p q, J p q = H.deligneComponent p q := by
  apply H.deligneSplitting_unique J hW hF
  intro p q
  rw [← hT p q]
  exact le_sup_left

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge








