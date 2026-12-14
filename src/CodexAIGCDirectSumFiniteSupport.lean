import CodexAIGCDirectSumSubspaces

/-! Actual finite-support restriction of an arbitrary direct sum. A zero
carrier outside a finite set gives a genuine equivalence, which transports
every family of subspaces exactly. No dimension or Hodge hypothesis is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped DirectSum
namespace CodexAIGC.MixedHodge.DirectSumFiniteSupport
variable {K I : Type*} [Field K] (V : I → Type*)
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [DecidableEq I] (s : Finset I)

def inclusion : (⨁ i : s, V i.val) →ₗ[K] ⨁ i : I, V i :=
  DirectSum.toModule K s _ (fun i => DirectSum.lof K I V i.val)

@[simp] theorem inclusion_lof (i : s) (x : V i.val) :
    inclusion (K := K) V s (DirectSum.lof K s (fun i => V i.val) i x) =
      DirectSum.lof K I V i.val x :=
  DirectSum.toModule_lof K (M := fun i : s => V i.val) i x

def coordinates : (⨁ i : I, V i) →ₗ[K] ∀ i : s, V i.val :=
  LinearMap.pi (fun i => DirectSum.component K I V i.val)

theorem coordinates_comp_inclusion :
    (coordinates (K := K) V s).comp (inclusion (K := K) V s) =
      (DirectSum.linearEquivFunOnFintype K s (fun i => V i.val)).toLinearMap := by
  classical
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro x
  funext i
  change inclusion (K := K) V s (DirectSum.lof K s (fun i => V i.val) j x) i.val =
    (DirectSum.lof K s (fun i => V i.val) j x) i
  rw [inclusion_lof]
  by_cases hij : i = j
  · subst j
    simp
  · have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hval,
      DirectSum.of_eq_of_ne _ _ _ hij]

theorem inclusion_injective : Function.Injective (inclusion (K := K) V s) := by
  intro x y hxy
  apply (DirectSum.linearEquivFunOnFintype K s (fun i => V i.val)).injective
  have h := congrArg (coordinates (K := K) V s) hxy
  simpa only [← LinearMap.comp_apply, coordinates_comp_inclusion,
    LinearEquiv.coe_coe] using h

theorem inclusion_surjective (hs : ∀ i, i ∉ s → Subsingleton (V i)) :
    Function.Surjective (inclusion (K := K) V s) := by
  classical
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i x =>
      by_cases hi : i ∈ s
      · exact ⟨DirectSum.lof K s (fun i => V i.val) ⟨i,hi⟩ x,
          inclusion_lof V s ⟨i,hi⟩ x⟩
      · letI := hs i hi
        refine ⟨0, ?_⟩
        rw [Subsingleton.elim x 0]
        simp
  | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a+b, by rw [map_add, ha, hb]⟩

def equiv (hs : ∀ i, i ∉ s → Subsingleton (V i)) :
    (⨁ i : s, V i.val) ≃ₗ[K] ⨁ i : I, V i :=
  LinearEquiv.ofBijective (inclusion (K := K) V s)
    ⟨inclusion_injective V s, inclusion_surjective V s hs⟩

theorem inclusion_subspace (hs : ∀ i, i ∉ s → Subsingleton (V i))
    (P : ∀ i, Submodule K (V i)) :
    (directSumSubspace (fun i : s => P i.val)).map (inclusion (K := K) V s) =
      directSumSubspace P := by
  classical
  rw [directSumSubspace_eq_iSup, Submodule.map_iSup, directSumSubspace_eq_iSup]
  have hc (i : s) : (inclusion (K := K) V s).comp (DirectSum.lof K s (fun i => V i.val) i) =
      DirectSum.lof K I V i.val := by
    apply LinearMap.ext
    intro x
    exact inclusion_lof (K := K) V s i x
  simp only [← Submodule.map_comp, hc]
  apply le_antisymm
  · exact iSup_le (fun i => le_iSup (fun i => (P i).map (DirectSum.lof K I V i)) i.val)
  · refine iSup_le fun i => ?_
    by_cases hi : i ∈ s
    · exact le_iSup (fun j : s => (P j.val).map (DirectSum.lof K I V j.val)) ⟨i,hi⟩
    · letI := hs i hi
      have hp : P i = ⊥ := Submodule.eq_bot_of_subsingleton
      simp [hp]

theorem equiv_subspace (hs : ∀ i, i ∉ s → Subsingleton (V i))
    (P : ∀ i, Submodule K (V i)) :
    (directSumSubspace (fun i : s => P i.val)).map (equiv (K := K) V s hs).toLinearMap =
      directSumSubspace P :=
  inclusion_subspace V s hs P

end CodexAIGC.MixedHodge.DirectSumFiniteSupport
