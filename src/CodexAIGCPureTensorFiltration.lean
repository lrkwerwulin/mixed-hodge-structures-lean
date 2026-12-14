import CodexAIGCPureDual

noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open Complexification
section TensorSubspaces
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

theorem tensorSubspace_mono {P P' : Submodule K M} {Q Q' : Submodule K N}
    (hP : P ≤ P') (hQ : Q ≤ Q') : tensorSubspace P Q ≤ tensorSubspace P' Q' :=
  TensorProduct.range_mapIncl_mono hP hQ

theorem tensorSubspace_iSup_left {ι : Sort*} (P : ι → Submodule K M) (Q : Submodule K N) :
    tensorSubspace (⨆ i,P i) Q = ⨆ i,tensorSubspace (P i) Q := by
  unfold tensorSubspace
  simp only [TensorProduct.range_mapIncl,Submodule.map₂_iSup_left]

theorem tensorSubspace_iSup_right {ι : Sort*} (P : Submodule K M) (Q : ι → Submodule K N) :
    tensorSubspace P (⨆ i,Q i) = ⨆ i,tensorSubspace P (Q i) := by
  unfold tensorSubspace
  simp only [TensorProduct.range_mapIncl,Submodule.map₂_iSup_right]
end TensorSubspaces

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
namespace PureHodgeStructure
variable {k l : ℤ}

private theorem tensor_components_le_step (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (a b : ℤ) :
    (tensorSubspace (H.component a (k-a)) (G.component b (l-b))).map
      tensorComplexificationEquiv.symm.toLinearMap ≤ (H.tensor G).hodge.step (a+b) := by
  have hc : (tensorSubspace (H.component a (k-a)) (G.component b (l-b))).map
      tensorComplexificationEquiv.symm.toLinearMap ≤ (H.tensor G).component (a+b) (k+l-(a+b)) := by
    rw [tensor_component]
    exact le_iSup_of_le (a,b) (le_iSup_of_le rfl le_rfl)
  exact hc.trans ((H.tensor G).component_le_step (a+b) (k+l-(a+b)))

/-- The actual tensor Hodge filtration is the convolution of the two actual filtrations. -/
theorem tensor_hodge_step (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) (p : ℤ) :
    (H.tensor G).hodge.step p = ⨆ a : ℤ,
      (tensorSubspace (H.hodge.step a) (G.hodge.step (p-a))).map
        tensorComplexificationEquiv.symm.toLinearMap := by
  apply le_antisymm
  · rw [(H.tensor G).step_eq_iSup_components p]
    refine iSup_le fun r => ?_
    rw [tensor_component]
    refine iSup_le fun i => iSup_le fun hi => ?_
    have hG : G.component i.2 (l-i.2) ≤ G.hodge.step (p-i.1) :=
      (G.component_le_step i.2 (l-i.2)).trans (G.hodge.antitone (by have := r.property; omega))
    refine (Submodule.map_mono (tensorSubspace_mono (H.component_le_step i.1 (k-i.1)) hG)).trans ?_
    exact le_iSup (fun a : ℤ => (tensorSubspace (H.hodge.step a) (G.hodge.step (p-a))).map
      tensorComplexificationEquiv.symm.toLinearMap) i.1
  · refine iSup_le fun a => ?_
    rw [H.step_eq_iSup_components a,G.step_eq_iSup_components (p-a),tensorSubspace_iSup_left]
    simp only [tensorSubspace_iSup_right,Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun j => ?_
    exact (H.tensor_components_le_step G i.val j.val).trans
      ((H.tensor G).hodge.antitone (by have := i.property; have := j.property; omega))

end PureHodgeStructure
/-- The canonical complexification of the actual rational Hom space is an equivalence. -/
def homComplexificationEquiv : Carrier (V →ₗ[ℚ] U) ≃ₗ[ℂ] Carrier V →ₗ[ℂ] Carrier U :=
  ((TensorProduct.isBaseChange ℚ V ℂ).linearMapLeftRight
    (TensorProduct.isBaseChange ℚ U ℂ)).equiv

omit [FiniteDimensional ℚ U] in
@[simp] theorem homComplexificationEquiv_tmul_apply (z w : ℂ) (f : V →ₗ[ℚ] U) (v : V) :
    homComplexificationEquiv (z ⊗ₜ[ℚ] f) (w ⊗ₜ[ℚ] v) = (z*w) ⊗ₜ[ℚ] f v := by
  rw [show w ⊗ₜ[ℚ] v = w • (1 ⊗ₜ[ℚ] v) by rw [TensorProduct.smul_tmul']; simp]
  simp only [homComplexificationEquiv,IsBaseChange.equiv_tmul,LinearMap.smul_apply,map_smul]
  have h := IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange ℚ V ℂ)
    (TensorProduct.mk ℚ ℂ U 1) f v
  change IsBaseChange.linearMapLeftRightHom (TensorProduct.isBaseChange ℚ V ℂ)
    (TensorProduct.mk ℚ ℂ U 1) f (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] f v at h
  rw [h]
  simp [TensorProduct.smul_tmul',smul_eq_mul,mul_comm]

omit [FiniteDimensional ℚ U] in
theorem homComplexificationEquiv_apply (a : Carrier (V →ₗ[ℚ] U)) :
    homComplexificationEquiv a = homComplexification a := by
  apply LinearMap.ext
  intro x
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul',smul_eq_mul]
    | add x y hx hy => simp only [map_add,hx,hy]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

omit [FiniteDimensional ℚ U] in
theorem homComplexification_injective : Function.Injective (homComplexification (V := V) (U := U)) := by
  intro a b hab
  apply homComplexificationEquiv.injective
  simpa only [homComplexificationEquiv_apply] using hab

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
/-- Evaluation respects the genuine rational conjugations on all three spaces. -/
theorem homComplexification_conjugation (a : Carrier (V →ₗ[ℚ] U)) (x : Carrier V) :
    homComplexification (conj a) (conj x) = conj (homComplexification a x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [TensorProduct.smul_tmul',smul_eq_mul,star_mul,mul_comm]
    | add x y hx hy => simp only [map_add,hx,hy]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]

namespace PureHodgeStructure
variable {k l : ℤ}

/-- Evaluating homogeneous Hom and primal vectors adds their Hodge bidegrees. -/
theorem hom_component_evaluation (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (r s : ℤ) {a : Carrier (V →ₗ[ℚ] U)} {x : Carrier V}
    (ha : a ∈ (H.hom G).component r (l-k-r)) (hx : x ∈ H.component s (k-s)) :
    homComplexification a x ∈ G.component (r+s) (l-(r+s)) := by
  rw [G.component_on_weight (r+s) (l-(r+s)) (by omega)]
  constructor
  · exact H.hom_hodge_evaluation G r s
      ((H.hom G).component_le_step r (l-k-r) ha) (H.component_le_step s (k-s) hx)
  · apply (mem_conjSubmodule (G.hodge.step (l-(r+s))) (homComplexification a x)).mpr
    rw [← homComplexification_conjugation]
    have ha' : conj a ∈ (H.hom G).component (l-k-r) r := by
      rw [← (H.hom G).conj_component r (l-k-r),mem_conjSubmodule]
      simpa using ha
    have hx' : conj x ∈ H.component (k-s) s := by
      rw [← H.conj_component s (k-s),mem_conjSubmodule]
      simpa using hx
    have h := H.hom_hodge_evaluation G (l-k-r) (k-s)
      ((H.hom G).component_le_step (l-k-r) r ha') (H.component_le_step (k-s) s hx')
    convert h using 1; congr 1; omega

private theorem lower_components_isCompl (H : PureHodgeStructure V k) (p : ℤ) :
    IsCompl (H.hodge.step p) (⨆ t : ℤ,⨆ (_ : t<p),H.component t (k-t)) := by
  let D := HodgeDecomposition.ofPure H
  have h := D.opposed p
  change IsCompl (D.step p) (conjSubmodule (D.step (k-p+1))) at h
  rw [D.conjugate_step] at h
  have hs : D.step p = H.hodge.step p := by
    rw [H.step_eq_iSup_components p]
    simp only [D,HodgeDecomposition.step,HodgeDecomposition.ofPure,iSup_subtype]
  rwa [hs] at h

/-- Exact characterization of the Hom Hodge filtration by the shift it induces on every source step. -/
theorem hom_hodge_step_iff (H : PureHodgeStructure V k) (G : PureHodgeStructure U l)
    (r : ℤ) (a : Carrier (V →ₗ[ℚ] U)) :
    a ∈ (H.hom G).hodge.step r ↔ ∀ s : ℤ, ∀ x ∈ H.hodge.step s,
      homComplexification a x ∈ G.hodge.step (s+r) := by
  constructor
  · intro ha s x hx
    simpa only [add_comm r s] using H.hom_hodge_evaluation G r s ha hx
  · intro hshift
    let A := H.hom G
    let L := ⨆ t : ℤ, ⨆ (_ : t<r), A.component t (l-k-t)
    have hcompl := A.lower_components_isCompl r
    have haTop : a ∈ A.hodge.step r ⊔ L := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨b,hb,c,hc,hbc⟩ := Submodule.mem_sup.mp haTop
    have hcEq : c=a-b := eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hbc)
    have hcShift : ∀ s : ℤ, ∀ x ∈ H.hodge.step s,
        homComplexification c x ∈ G.hodge.step (s+r) := by
      intro s x hx
      rw [hcEq,map_sub,LinearMap.sub_apply]
      exact Submodule.sub_mem _ (hshift s x hx)
        (by simpa only [add_comm r s] using H.hom_hodge_evaluation G r s hb hx)
    have hzero : ∀ s : ℤ, ∀ x ∈ H.component s (k-s), homComplexification c x=0 := by
      intro s x hx
      let T := ⨆ t : ℤ,⨆ (_ : t<s+r),G.component t (l-t)
      have hmap : L.map ((LinearMap.applyₗ x).comp homComplexification) ≤ T := by
        simp only [L,Submodule.map_iSup]
        refine iSup_le fun t => iSup_le fun ht => ?_
        rintro y ⟨z,hz,rfl⟩
        have hh := H.hom_component_evaluation G t s hz hx
        have hinc : G.component (t+s) (l-(t+s)) ≤ T :=
          le_iSup_of_le (t+s) (le_iSup_of_le (by omega) le_rfl)
        exact hinc hh
      have hT : homComplexification c x ∈ T := hmap ⟨c,hc,rfl⟩
      have hF : homComplexification c x ∈ G.hodge.step (s+r) :=
        hcShift s x (H.component_le_step s (k-s) hx)
      exact Submodule.disjoint_def.mp (G.lower_components_isCompl (s+r)).disjoint _ hF hT
    have hker : (⊤ : Submodule ℂ (Carrier V)) ≤ LinearMap.ker (homComplexification c) := by
      rw [← H.iSup_components_eq_top]
      exact iSup_le fun s => fun x hx => hzero s x hx
    have hcMap : homComplexification c=0 := by
      apply LinearMap.ext
      intro x
      exact hker (by trivial)
    have hc0 : c=0 := homComplexification_injective (by simpa using hcMap)
    have haEq : a=b := by rw [hc0,add_zero] at hbc; exact hbc.symm
    rw [haEq]
    exact hb

/-- The subspace of actual rational-complexified Hom vectors inducing a fixed Hodge shift. -/
def homShiftSubmodule (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) (r : ℤ) :
    Submodule ℂ (Carrier (V →ₗ[ℚ] U)) where
  carrier := {a | ∀ s : ℤ, ∀ x ∈ H.hodge.step s, homComplexification a x ∈ G.hodge.step (s+r)}
  zero_mem' := by intro s x hx; simp
  add_mem' := by
    intro a b ha hb s x hx
    simpa only [map_add,LinearMap.add_apply] using Submodule.add_mem _ (ha s x hx) (hb s x hx)
  smul_mem' := by
    intro z a ha s x hx
    simpa only [map_smul,LinearMap.smul_apply] using Submodule.smul_mem _ z (ha s x hx)

/-- Equality of the Hom Hodge step with the actual space of all maps inducing that Hodge shift. -/
theorem hom_hodge_step (H : PureHodgeStructure V k) (G : PureHodgeStructure U l) (r : ℤ) :
    (H.hom G).hodge.step r = H.homShiftSubmodule G r := by
  ext a
  exact H.hom_hodge_step_iff G r a

end PureHodgeStructure
end CodexAIGC.MixedHodge








