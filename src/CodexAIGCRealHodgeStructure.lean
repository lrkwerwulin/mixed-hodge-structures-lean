import CodexAIGCRealHodgeDecomposition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.MonoidAlgebra.Defs

/-! Definition 2.1 on a genuine real vector space, allowing several weights.
Components, finiteness, Hodge symmetry, and the Hodge filtration are actual
subspaces and dimensions. Fixed-weight opposedness is derived. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

structure RealHodgeStructure (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] where
  component : ℤ × ℤ → Submodule ℂ (Carrier V)
  internal : DirectSum.IsInternal component
  conjugate : ∀ p q : ℤ, conjSubmodule (component (p,q))=component (q,p)

namespace RealHodgeStructure

theorem components_independent (H : RealHodgeStructure V) : iSupIndep H.component :=
  H.internal.submodule_iSupIndep

theorem finite_support (H : RealHodgeStructure V) :
    {i : ℤ × ℤ | H.component i≠⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep H.components_independent

def hodgeNumber (H : RealHodgeStructure V) (p q : ℤ) : ℕ := Module.finrank ℂ (H.component (p,q))

def conjugateComponentEquiv (H : RealHodgeStructure V) (p q : ℤ) :
    H.component (p,q) ≃ₛₗ[starRingEnd ℂ] H.component (q,p) where
  toFun x := ⟨conj x,by rw [← H.conjugate p q,mem_conjSubmodule]; simp [x.property]⟩
  invFun x := ⟨conj x,by rw [← H.conjugate q p,mem_conjSubmodule]; simp [x.property]⟩
  left_inv x := by apply Subtype.ext; exact conj_conj x.val
  right_inv x := by apply Subtype.ext; exact conj_conj x.val
  map_add' x y := by apply Subtype.ext; exact conj.map_add x.val y.val
  map_smul' z x := by apply Subtype.ext; exact conj.map_smulₛₗ z x.val

theorem hodgeNumber_symmetry (H : RealHodgeStructure V) (p q : ℤ) :
    H.hodgeNumber p q=H.hodgeNumber q p := by
  let e := H.conjugateComponentEquiv p q
  have hr := rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
    (by
      constructor
      · intro z w h
        simpa using congrArg (star : ℂ → ℂ) h
      · intro z
        exact ⟨star z,star_star z⟩) (fun z x => e.map_smulₛₗ z x)
  exact congrArg Cardinal.toNat hr

def hodgePolynomial (H : RealHodgeStructure V) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ i ∈ H.finite_support.toFinset,AddMonoidAlgebra.single i (H.hodgeNumber i.1 i.2 : ℤ)

def step (H : RealHodgeStructure V) (p : ℤ) : Submodule ℂ (Carrier V) :=
  ⨆ i : ℤ × ℤ,⨆ (_ : p ≤ i.1),H.component i

theorem component_le_step (H : RealHodgeStructure V) (i : ℤ × ℤ) {p : ℤ} (hp : p ≤ i.1) :
    H.component i ≤ H.step p := le_iSup_of_le i (le_iSup_of_le hp le_rfl)

def hodge (H : RealHodgeStructure V) : DecreasingFiltration ℂ (Carrier V) where
  step := H.step
  antitone := by
    intro p q hpq
    refine iSup_le fun i => iSup_le fun hqi => ?_
    exact H.component_le_step i (hpq.trans hqi)
  bounded := by
    obtain ⟨a,ha⟩ := (H.finite_support.image Prod.fst).bddBelow
    obtain ⟨b,hb⟩ := (H.finite_support.image Prod.fst).bddAbove
    refine ⟨a,b+1,?_,?_⟩
    · apply top_unique
      rw [← H.internal.submodule_iSup_eq_top]
      refine iSup_le fun i => ?_
      by_cases hi : H.component i=⊥
      · rw [hi]; exact bot_le
      · exact H.component_le_step i (ha ⟨i,hi,rfl⟩)
    · refine le_antisymm (iSup_le fun i => iSup_le fun hi => ?_) bot_le
      have hz : H.component i=⊥ := by
        by_contra hn
        have h := hb ⟨i,hn,rfl⟩
        omega
      rw [hz]

def IsWeight (H : RealHodgeStructure V) (k : ℤ) : Prop :=
  ∀ i : ℤ × ℤ,i.1+i.2≠k → H.component i=⊥

/-- A structure concentrated in one weight has the genuine fixed-weight
decomposition; no new splitting is supplied as an assumption. -/
def weightDecomposition (H : RealHodgeStructure V) (k : ℤ) (hk : H.IsWeight k) :
    RealHodgeDecomposition V k where
  component p := H.component (p,k-p)
  internal := by
    apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    constructor
    · exact H.components_independent.comp (f := fun p : ℤ => (p,k-p)) (by
        intro p q h
        exact congrArg Prod.fst h)
    · apply top_unique
      rw [← H.internal.submodule_iSup_eq_top]
      refine iSup_le fun i => ?_
      by_cases hi : i.1+i.2=k
      · have he : i=(i.1,k-i.1) := by ext <;> omega
        rw [he]
        exact le_iSup (fun p : ℤ => H.component (p,k-p)) i.1
      · rw [hk i hi]
        exact bot_le
  conjugate := by
    intro p
    rw [H.conjugate p (k-p),show k-(k-p)=p by omega]

def toPure (H : RealHodgeStructure V) (k : ℤ) (hk : H.IsWeight k) : RealPureHodgeStructure V k :=
  (H.weightDecomposition k hk).toPure

def ofPure {k : ℤ} (H : RealPureHodgeStructure V k) : RealHodgeStructure V where
  component i := H.component i.1 i.2
  internal := by
    apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    constructor
    · apply iSupIndep_ne_bot.mp
      let f : {i : ℤ × ℤ // H.component i.1 i.2≠⊥} → ℤ := fun i => i.val.1
      have hinj : Function.Injective f := by
        intro i j h
        have hi : i.val.1+i.val.2=k := by
          by_contra hn
          exact i.property (H.component_off_weight _ _ hn)
        have hj : j.val.1+j.val.2=k := by
          by_contra hn
          exact j.property (H.component_off_weight _ _ hn)
        apply Subtype.ext
        apply Prod.ext
        · exact h
        · change i.val.1=j.val.1 at h
          omega
      have hind := H.components_independent.comp hinj
      convert hind using 1
      funext i
      have hi : i.val.1+i.val.2=k := by
        by_contra hn
        exact i.property (H.component_off_weight _ _ hn)
      have hq : i.val.2=k-i.val.1 := by omega
      simp only [Function.comp_apply,f,hq]
    · apply top_unique
      rw [← H.iSup_components_eq_top]
      refine iSup_le fun p => ?_
      exact le_iSup (fun i : ℤ × ℤ => H.component i.1 i.2) (p,k-p)
  conjugate := H.conj_component

theorem ofPure_isWeight {k : ℤ} (H : RealPureHodgeStructure V k) : (ofPure H).IsWeight k :=
  fun i hi => H.component_off_weight i.1 i.2 hi

theorem ofPure_hodge_step {k : ℤ} (H : RealPureHodgeStructure V k) (p : ℤ) :
    (ofPure H).hodge.step p=H.hodge.step p := by
  change (⨆ i : ℤ × ℤ,⨆ (_ : p ≤ i.1),H.component i.1 i.2)=H.hodge.step p
  rw [H.step_eq_iSup_components]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases hw : i.1+i.2=k
    · have hq : i.2=k-i.1 := by omega
      rw [hq]
      exact le_iSup (fun r : {r : ℤ // p ≤ r} => H.component r (k-r)) ⟨i.1,hi⟩
    · rw [H.component_off_weight _ _ hw]
      exact bot_le
  · refine iSup_le fun r => ?_
    exact le_iSup_of_le (r.val,k-r.val) (le_iSup_of_le r.property le_rfl)

end RealHodgeStructure

structure RealHodgeMorphism (H : RealHodgeStructure V) (G : RealHodgeStructure U) where
  linear : V →ₗ[ℝ] U
  preserves : ∀ i : ℤ × ℤ,(H.component i).map (linear.baseChange ℂ) ≤ G.component i

namespace RealHodgeMorphism
variable {H : RealHodgeStructure V} {G : RealHodgeStructure U}

def id (H : RealHodgeStructure V) : RealHodgeMorphism H H where
  linear := LinearMap.id
  preserves := by intro i; simp

def comp {T : Type*} [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    {J : RealHodgeStructure T} (g : RealHodgeMorphism G J) (f : RealHodgeMorphism H G) :
    RealHodgeMorphism H J where
  linear := g.linear.comp f.linear
  preserves := by
    intro i
    rw [LinearMap.baseChange_comp,Submodule.map_comp]
    exact (Submodule.map_mono (f.preserves i)).trans (g.preserves i)

theorem preserves_hodge (f : RealHodgeMorphism H G) :
    H.hodge.Preserves G.hodge (f.linear.baseChange ℂ) := by
  intro p
  change (H.step p).map (f.linear.baseChange ℂ) ≤ G.step p
  rw [RealHodgeStructure.step,Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rw [Submodule.map_iSup]
  exact iSup_le fun hi => (f.preserves i).trans (G.component_le_step i hi)

end RealHodgeMorphism
end CodexAIGC.MixedHodge
