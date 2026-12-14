import CodexAIGCSimplicialSubcomplexChainMV
import CodexAIGCModuleCochainFiniteGluing
import Mathlib.Order.CompleteLattice.Finset

/-! Finite-cover recursion in the actual dual cochains on simplicial
subcomplexes. Each induction step uses the actual subcomplex Mayer--Vietoris
short exact sequence, with no finite-generation premise on the union. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Classical

namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable (R : Type) [CommRing R] [IsNoetherianRing R] {X : SSet.{0}}

abbrev subcomplexDualCochain (A : X.Subcomplex) :=
  dualChainCochainComplex (A.toSSet.chainComplex (ModuleCat.of R R))

theorem moduleFinite_subcomplex_sup_zero (A B : X.Subcomplex)
    [Module.Finite R ((subcomplexDualCochain R A).homology 0)]
    [Module.Finite R ((subcomplexDualCochain R B).homology 0)] :
    Module.Finite R ((subcomplexDualCochain R (A ⊔ B)).homology 0) := by
  let S := (subcomplexChainMV R A B).op.map (dualChainFunctor R)
  letI : Module.Finite R (S.X₂.homology 0) :=
    moduleFinite_dualChain_biprod_homology R
      (A.toSSet.chainComplex (ModuleCat.of R R))
      (B.toSSet.chainComplex (ModuleCat.of R R)) 0
  exact moduleFinite_cochain_shortExact_zero R S (subcomplexDualCochainMV_shortExact R A B)

theorem moduleFinite_subcomplex_sup_succ (A B : X.Subcomplex) (n : ℕ)
    [Module.Finite R ((subcomplexDualCochain R A).homology (n+1))]
    [Module.Finite R ((subcomplexDualCochain R B).homology (n+1))]
    [Module.Finite R ((subcomplexDualCochain R (A ⊓ B)).homology n)] :
    Module.Finite R ((subcomplexDualCochain R (A ⊔ B)).homology (n+1)) := by
  let S := (subcomplexChainMV R A B).op.map (dualChainFunctor R)
  letI : Module.Finite R (S.X₂.homology (n+1)) :=
    moduleFinite_dualChain_biprod_homology R
      (A.toSSet.chainComplex (ModuleCat.of R R))
      (B.toSSet.chainComplex (ModuleCat.of R R)) (n+1)
  letI : Module.Finite R (S.X₃.homology n) := by
    change Module.Finite R ((subcomplexDualCochain R (A ⊓ B)).homology n)
    infer_instance
  exact moduleFinite_cochain_shortExact_succ R S
    (subcomplexDualCochainMV_shortExact R A B) n

namespace FiniteCover
variable {ι : Type}

def finiteSup (A : ι → X.Subcomplex) (s : Finset ι) : X.Subcomplex := ⨆ i ∈ s, A i
def finiteInf (A : ι → X.Subcomplex) (s : Finset ι) : X.Subcomplex := ⨅ i ∈ s, A i

theorem finiteSup_insert (A : ι → X.Subcomplex) (s : Finset ι) (a : ι) :
    finiteSup A (insert a s) = A a ⊔ finiteSup A s :=
  Finset.iSup_insert a s A

theorem finiteInf_insert (A : ι → X.Subcomplex) (s : Finset ι) (a : ι) :
    finiteInf A (insert a s) = A a ⊓ finiteInf A s :=
  Finset.iInf_insert a s A

theorem finiteInf_singleton (A : ι → X.Subcomplex) (a : ι) :
    finiteInf A {a} = A a := Finset.iInf_singleton a A

theorem inf_finiteSup (A : ι → X.Subcomplex) (s : Finset ι) (B : X.Subcomplex) :
    B ⊓ finiteSup A s = finiteSup (fun i => B ⊓ A i) s := by
  ext a σ
  simp only [finiteSup, Subfunctor.min_obj, Subfunctor.iSup_obj,
    Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hB, i, hi, hσ⟩
    exact ⟨i, hi, hB, hσ⟩
  · rintro ⟨i, hi, hB, hσ⟩
    exact ⟨hB, i, hi, hσ⟩

theorem finiteInf_inf (A : ι → X.Subcomplex) (t : Finset ι)
    (ht : t.Nonempty) (B : X.Subcomplex) :
    finiteInf (fun i => B ⊓ A i) t = B ⊓ finiteInf A t := by
  obtain ⟨b, hb⟩ := ht
  dsimp only [finiteInf]
  apply le_antisymm
  · exact le_inf ((iInf₂_le b hb).trans inf_le_left)
      (le_iInf₂ fun i hi => (iInf₂_le i hi).trans inf_le_right)
  · exact le_iInf₂ fun i hi => le_inf inf_le_left
      (inf_le_right.trans (iInf₂_le i hi))

theorem moduleFinite_finiteSup (s : Finset ι) (A : ι → X.Subcomplex)
    (hs : s.Nonempty)
    (h : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : ℕ,
      Module.Finite R ((subcomplexDualCochain R (finiteInf A t)).homology n)) :
    ∀ n : ℕ, Module.Finite R ((subcomplexDualCochain R (finiteSup A s)).homology n) := by
  classical
  revert hs h
  revert A
  induction s using Finset.induction_on with
  | empty =>
      intro A hs
      exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
      intro A hs h n
      have hA (k : ℕ) : Module.Finite R ((subcomplexDualCochain R (A a)).homology k) := by
        rw [← finiteInf_singleton A a]
        exact h {a} (by simp) (by simp) k
      by_cases hs' : s.Nonempty
      · have hrest : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ k : ℕ,
            Module.Finite R ((subcomplexDualCochain R (finiteInf A t)).homology k) := by
          intro t hts ht k
          exact h t (hts.trans (Finset.subset_insert a s)) ht k
        have hB := ih A hs' hrest
        let B : ι → X.Subcomplex := fun i => A a ⊓ A i
        have hinter : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ k : ℕ,
            Module.Finite R ((subcomplexDualCochain R (finiteInf B t)).homology k) := by
          intro t hts ht k
          change Module.Finite R
            ((subcomplexDualCochain R (finiteInf (fun i => A a ⊓ A i) t)).homology k)
          rw [finiteInf_inf A t ht (A a), ← finiteInf_insert A t a]
          exact h (insert a t) (Finset.insert_subset_insert a hts) (by simp) k
        have hI := ih B hs' hinter
        letI : Module.Finite R ((subcomplexDualCochain R (A a)).homology n) := hA n
        letI : Module.Finite R ((subcomplexDualCochain R (finiteSup A s)).homology n) := hB n
        cases n with
        | zero =>
            rw [finiteSup_insert]
            exact moduleFinite_subcomplex_sup_zero R (A a) (finiteSup A s)
        | succ k =>
            letI : Module.Finite R
                ((subcomplexDualCochain R (A a ⊓ finiteSup A s)).homology k) := by
              rw [inf_finiteSup A s (A a)]
              exact hI k
            rw [finiteSup_insert]
            exact moduleFinite_subcomplex_sup_succ R (A a) (finiteSup A s) k
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst s
        change Module.Finite R
          ((subcomplexDualCochain R (⨆ i ∈ ({a} : Finset ι), A i)).homology n)
        rw [Finset.iSup_singleton]
        exact hA n

end FiniteCover
end CodexAIGC.MixedHodge.NativeSingularCochains

#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleFinite_subcomplex_sup_zero
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleFinite_subcomplex_sup_succ
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.FiniteCover.finiteInf_inf
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.FiniteCover.moduleFinite_finiteSup
