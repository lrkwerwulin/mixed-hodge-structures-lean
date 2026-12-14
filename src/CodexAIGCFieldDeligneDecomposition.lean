import CodexAIGCFieldDeligneProjection

/-! The actual Deligne decomposition, derived by splitting successive weight quotients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
open scoped DirectSum
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace FieldMixedHodgeStructure

/-- Reindex the proved component projection without changing the actual graded carrier. -/
def deligneProjectionEquivOfWeight (H : FieldMixedHodgeStructure K V) (p q n : ℤ)
    (hn : p + q = n) : H.deligneComponent p q ≃ₗ[ℂ] (H.gradedPure n).component p q := by
  subst n
  exact H.deligneProjectionEquiv p q

@[simp] theorem deligneProjectionEquivOfWeight_coe (H : FieldMixedHodgeStructure K V)
    (p q n : ℤ) (hn : p + q = n) (x : H.deligneComponent p q) :
    (H.deligneProjectionEquivOfWeight p q n hn x : FieldComplexification.Carrier (K:=K) (H.weight.Graded n)) =
      H.weightProjection n ⟨x, by simpa only [← hn] using H.deligneComponent_le_weight p q x.property⟩ := by
  subst n
  rfl

/-- The complex subspace consisting of the Deligne components of one weight. -/
def deligneWeightLayer (H : FieldMixedHodgeStructure K V) (n : ℤ) : Submodule ℂ (FieldComplexification.Carrier (K:=K) V) :=
  ⨆ p : ℤ, H.deligneComponent p (n - p)

/-- Its abstract direct sum is canonically the actual pure graded space. -/
def deligneLayerGradedEquiv (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    (⨁ p : ℤ, H.deligneComponent p (n - p)) ≃ₗ[ℂ] FieldComplexification.Carrier (K:=K) (H.weight.Graded n) :=
  (DirectSum.congrLinearEquiv (fun p => H.deligneProjectionEquivOfWeight p (n - p) n (by omega))).trans
    (H.gradedPure n).decompositionEquiv

/-- Inclusion of the abstract component sum into the actual ambient weight subspace. -/
def deligneLayerInclusion (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    (⨁ p : ℤ, H.deligneComponent p (n - p)) →ₗ[ℂ] H.weight.fieldComplexify.step n :=
  DirectSum.toModule ℂ ℤ _ (fun p => Submodule.inclusion (by
    have h := H.deligneComponent_le_weight p (n - p)
    simpa only [show p + (n - p) = n by omega] using h))

/-- The actual quotient projection of the sum is the proved graded decomposition equivalence. -/
theorem deligneLayer_projection (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    (H.weightProjection n).comp (H.deligneLayerInclusion n) =
      (H.deligneLayerGradedEquiv n).toLinearMap := by
  ext p x
  simp only [LinearMap.comp_apply, deligneLayerInclusion, DirectSum.toModule_lof,
    deligneLayerGradedEquiv, LinearEquiv.coe_trans,
    DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof,
    LinearEquiv.coe_coe]
  change _ = (H.gradedPure n).decompositionEquiv (DirectSum.of _ p _)
  rw [FieldPureHodgeStructure.decompositionEquiv_of]
  exact (H.deligneProjectionEquivOfWeight_coe p (n - p) n (by omega) x).symm

/-- The weight-restricted inclusion is injective because its graded projection is an equivalence. -/
theorem deligneLayerInclusion_injective (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    Function.Injective (H.deligneLayerInclusion n) := by
  intro x y hxy
  apply (H.deligneLayerGradedEquiv n).injective
  have h := congrArg (H.weightProjection n) hxy
  simpa only [← LinearMap.comp_apply, H.deligneLayer_projection n, LinearEquiv.coe_coe] using h

/-- The ambient inclusion is exactly the canonical direct-sum summation map. -/
theorem deligneLayer_ambientInclusion (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    (H.weight.fieldComplexify.step n).subtype.comp (H.deligneLayerInclusion n) =
      DirectSum.coeLinearMap (fun p : ℤ => H.deligneComponent p (n - p)) := by
  ext p x
  rfl

/-- Components at a fixed weight are independent. -/
theorem deligne_weight_components_independent (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    iSupIndep (fun p : ℤ => H.deligneComponent p (n - p)) := by
  apply iSupIndep_of_dfinsupp_lsum_injective
  change Function.Injective (DirectSum.coeLinearMap (fun p : ℤ => H.deligneComponent p (n - p)))
  rw [← H.deligneLayer_ambientInclusion n]
  exact (H.weight.fieldComplexify.step n).injective_subtype.comp (H.deligneLayerInclusion_injective n)

/-- The new weight layer has no vector in the preceding weight step. -/
theorem deligneWeightLayer_disjoint_predecessor (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    Disjoint (H.deligneWeightLayer n) (H.weight.fieldComplexify.step (n - 1)) := by
  rw [Submodule.disjoint_def]
  intro x hx hxW
  change x ∈ ⨆ p : ℤ, H.deligneComponent p (n - p) at hx
  rw [← DirectSum.range_coeLinearMap] at hx
  obtain ⟨s, rfl⟩ := hx
  have hzero : H.weightProjection n (H.deligneLayerInclusion n s) = 0 :=
    (H.weightProjection_eq_zero n _).mpr (by
      simpa only [← H.deligneLayer_ambientInclusion n, LinearMap.comp_apply, Submodule.coe_subtype] using hxW)
  have hezero : H.deligneLayerGradedEquiv n s = 0 := by
    simpa only [← LinearMap.comp_apply, H.deligneLayer_projection n, LinearEquiv.coe_coe] using hzero
  have hs : s = 0 := (H.deligneLayerGradedEquiv n).map_eq_zero_iff.mp hezero
  simp [hs]

/-- Every actual weight step is the sum of its predecessor and its canonical Deligne layer. -/
theorem weight_step_split_deligne (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    H.weight.fieldComplexify.step n = H.weight.fieldComplexify.step (n - 1) ⊔ H.deligneWeightLayer n := by
  apply le_antisymm
  · intro x hx
    let xW : H.weight.fieldComplexify.step n := ⟨x, hx⟩
    let s := (H.deligneLayerGradedEquiv n).symm (H.weightProjection n xW)
    let yW := H.deligneLayerInclusion n s
    have hyproj : H.weightProjection n yW = H.weightProjection n xW := by
      change ((H.weightProjection n).comp (H.deligneLayerInclusion n)) s = _
      rw [H.deligneLayer_projection n]
      exact (H.deligneLayerGradedEquiv n).apply_symm_apply _
    have hd : x - (yW : FieldComplexification.Carrier (K:=K) V) ∈ H.weight.fieldComplexify.step (n - 1) := by
      apply (H.weightProjection_eq_zero n (xW - yW)).mp
      rw [map_sub, hyproj, sub_self]
    refine Submodule.mem_sup.mpr ⟨x - (yW : FieldComplexification.Carrier (K:=K) V), hd, yW, ?_, sub_add_cancel _ _⟩
    change (H.weight.fieldComplexify.step n).subtype (H.deligneLayerInclusion n s) ∈ _
    rw [← LinearMap.comp_apply, H.deligneLayer_ambientInclusion n]
    change DirectSum.coeLinearMap _ s ∈ ⨆ p : ℤ, H.deligneComponent p (n - p)
    rw [← DirectSum.range_coeLinearMap]
    exact ⟨s, rfl⟩
  · apply sup_le
    · exact H.weight.fieldComplexify.predecessor_le n
    · apply iSup_le
      intro p
      have h := H.deligneComponent_le_weight p (n - p)
      simpa only [show p + (n - p) = n by omega] using h

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge



namespace CodexAIGC.MixedHodge
open FieldComplexification
open scoped DirectSum
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace FieldMixedHodgeStructure

/-- Successive layers are independent: a highest-weight summand cannot cancel lower weights. -/
theorem deligneWeightLayers_independent (H : FieldMixedHodgeStructure K V) :
    iSupIndep H.deligneWeightLayer := by
  classical
  rw [iSupIndep_iff_supIndep]
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact Finset.supIndep_empty _
  | insert n s hlt ih =>
    apply ih.insert
    apply (H.deligneWeightLayer_disjoint_predecessor n).mono_right
    apply Finset.sup_le
    intro m hm
    apply iSup_le
    intro p
    have h := H.deligneComponent_le_weight p (m - p)
    have heq : p + (m - p) = m := by omega
    rw [heq] at h
    exact h.trans (H.weight.fieldComplexify.monotone (by have := hlt m hm; omega))

/-- Independence inside each weight and independence between weights imply independence of all bidegrees. -/
theorem deligneComponents_independent (H : FieldMixedHodgeStructure K V) :
    iSupIndep (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2) := by
  classical
  have hnp : iSupIndep (fun i : ℤ × ℤ => H.deligneComponent i.2 (i.1 - i.2)) := by
    rw [iSupIndep_iff_supIndep]
    intro s
    let a := s.image Prod.fst
    let b := s.image Prod.snd
    have hout : a.SupIndep (fun n => b.sup (fun p => H.deligneComponent p (n - p))) := by
      apply (H.deligneWeightLayers_independent.supIndep' a).mono
      intro n hn
      apply Finset.sup_le
      intro p hp
      exact le_iSup (fun p : ℤ => H.deligneComponent p (n - p)) p
    have hprod : (a.product b).SupIndep (fun i : ℤ × ℤ => H.deligneComponent i.2 (i.1 - i.2)) :=
      by
        change (a ×ˢ b).SupIndep (fun i : ℤ × ℤ => H.deligneComponent i.2 (i.1 - i.2))
        rw [Finset.product_eq_biUnion]
        apply Finset.SupIndep.biUnion
        · simpa only [Finset.sup_image, Function.comp_def] using hout
        · intro n hn
          exact ((H.deligne_weight_components_independent n).supIndep' b).image
    apply hprod.subset
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hinj : Function.Injective (fun i : ℤ × ℤ => (i.1 + i.2, i.1)) := by
    intro i j hij
    have hf := congrArg Prod.fst hij
    have hs := congrArg Prod.snd hij
    apply Prod.ext
    · exact hs
    · dsimp at hf hs
      omega
  convert hnp.comp hinj using 1
  funext i
  dsimp
  congr 1
  omega

/-- Bounded weight induction expresses every weight vector in the eligible Deligne components. -/
theorem deligne_weight_eq_iSup (H : FieldMixedHodgeStructure K V) (n : ℤ) :
    H.weight.fieldComplexify.step n =
      ⨆ i : {i : ℤ × ℤ // i.1 + i.2 ≤ n}, H.deligneComponent i.val.1 i.val.2 := by
  apply le_antisymm
  · obtain ⟨a, b, ha, hb⟩ := H.weight.fieldComplexify.bounded
    have hlow : ∀ m : ℤ, m ≤ a → H.weight.fieldComplexify.step m ≤
        ⨆ i : {i : ℤ × ℤ // i.1 + i.2 ≤ m}, H.deligneComponent i.val.1 i.val.2 := by
      intro m hm
      have h := H.weight.fieldComplexify.monotone hm
      rw [ha] at h
      exact h.trans bot_le
    by_cases hn : n ≤ a
    · exact hlow n hn
    · have hup : ∀ m : ℤ, a ≤ m → H.weight.fieldComplexify.step m ≤
          ⨆ i : {i : ℤ × ℤ // i.1 + i.2 ≤ m}, H.deligneComponent i.val.1 i.val.2 := by
        apply Int.leInduction
        · exact hlow a le_rfl
        · intro m hm ih
          rw [H.weight_step_split_deligne (m + 1)]
          apply sup_le
          · have hi : m + 1 - 1 = m := by omega
            rw [hi]
            apply ih.trans
            apply iSup_le
            intro i
            exact le_iSup (fun j : {i : ℤ × ℤ // i.1 + i.2 ≤ m + 1} =>
              H.deligneComponent j.val.1 j.val.2) ⟨i.val, by have := i.property; omega⟩
          · apply iSup_le
            intro p
            exact le_iSup (fun j : {i : ℤ × ℤ // i.1 + i.2 ≤ m + 1} =>
              H.deligneComponent j.val.1 j.val.2) ⟨(p, m + 1 - p), by dsimp; omega⟩
      exact hup n (by omega)
  · apply iSup_le
    intro i
    exact (H.deligneComponent_le_weight i.val.1 i.val.2).trans
      (H.weight.fieldComplexify.monotone i.property)

/-- The actual Deligne components span the full complexification. -/
theorem deligneComponents_iSup_eq_top (H : FieldMixedHodgeStructure K V) :
    (⨆ i : ℤ × ℤ, H.deligneComponent i.1 i.2) = ⊤ := by
  obtain ⟨a, b, ha, hb⟩ := H.weight.fieldComplexify.bounded
  apply top_unique
  rw [← hb, H.deligne_weight_eq_iSup b]
  apply iSup_le
  intro i
  exact le_iSup (fun j : ℤ × ℤ => H.deligneComponent j.1 j.2) i.val

/-- Deligne's explicitly defined bidegree subspaces form an actual internal direct sum. -/
theorem deligneComponents_isInternal (H : FieldMixedHodgeStructure K V) :
    DirectSum.IsInternal (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨H.deligneComponents_independent, H.deligneComponents_iSup_eq_top⟩

/-- The canonical Deligne decomposition equivalence, proved from the actual formula. -/
def deligneDecompositionEquiv (H : FieldMixedHodgeStructure K V) :
    (⨁ i : ℤ × ℤ, H.deligneComponent i.1 i.2) ≃ₗ[ℂ] FieldComplexification.Carrier (K:=K) V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) H.deligneComponents_isInternal

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge



namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace FieldMixedHodgeStructure

/-- A Deligne component considered inside its own ambient weight numerator. -/
def deligneWeightSubcomponent (H : FieldMixedHodgeStructure K V) (n r : ℤ) :
    Submodule ℂ (H.weight.fieldComplexify.step n) :=
  (H.deligneComponent r (n - r)).comap (H.weight.fieldComplexify.step n).subtype

/-- Its projection is exactly the corresponding pure graded component. -/
theorem deligneWeightSubcomponent_image (H : FieldMixedHodgeStructure K V) (n r : ℤ) :
    (H.deligneWeightSubcomponent n r).map (H.weightProjection n) =
      (H.gradedPure n).component r (n - r) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let xI : H.deligneComponent r (n - r) := ⟨x, hx⟩
    have h := (H.deligneProjectionEquivOfWeight r (n - r) n (by omega) xI).property
    rw [H.deligneProjectionEquivOfWeight_coe] at h
    exact h
  · intro hz
    let e := H.deligneProjectionEquivOfWeight r (n - r) n (by omega)
    let xI := e.symm ⟨z, hz⟩
    have hxW : (xI : FieldComplexification.Carrier (K:=K) V) ∈ H.weight.fieldComplexify.step n := by
      have h := H.deligneComponent_le_weight r (n - r) xI.property
      simpa only [show r + (n - r) = n by omega] using h
    refine ⟨⟨xI, hxW⟩, xI.property, ?_⟩
    have he := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    rw [H.deligneProjectionEquivOfWeight_coe] at he
    exact he

/-- Mapping this restricted component back to the ambient space recovers its genuine subspace. -/
theorem deligneWeightSubcomponent_ambient_image (H : FieldMixedHodgeStructure K V) (n r : ℤ) :
    (H.deligneWeightSubcomponent n r).map (H.weight.fieldComplexify.step n).subtype =
      H.deligneComponent r (n - r) := by
  rw [deligneWeightSubcomponent, Submodule.map_comap_subtype]
  apply inf_eq_right.mpr
  have h := H.deligneComponent_le_weight r (n - r)
  simpa only [show r + (n - r) = n by omega] using h

/-- The eligible components project onto the entire induced graded Hodge step. -/
theorem deligneHighWeightSubcomponents_image (H : FieldMixedHodgeStructure K V) (n p : ℤ) :
    (⨆ r : {r : ℤ // p ≤ r}, H.deligneWeightSubcomponent n r).map (H.weightProjection n) =
      (H.gradedPure n).hodge.step p := by
  rw [Submodule.map_iSup, (H.gradedPure n).step_eq_iSup_components p]
  congr 1
  funext r
  exact H.deligneWeightSubcomponent_image n r

/-- At each weight, an ambient Hodge vector lifts from eligible Deligne components modulo lower weight. -/
theorem hodge_weight_step_split_deligne (H : FieldMixedHodgeStructure K V) (n p : ℤ) :
    H.hodge.step p ⊓ H.weight.fieldComplexify.step n ≤
      (H.hodge.step p ⊓ H.weight.fieldComplexify.step (n - 1)) ⊔
        ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, H.deligneComponent i.val.1 i.val.2 := by
  intro x hx
  let xW : H.weight.fieldComplexify.step n := ⟨x, hx.2⟩
  have hproj := H.weightProjection_mem_hodge n p xW hx.1
  rw [← H.deligneHighWeightSubcomponents_image n p] at hproj
  obtain ⟨yW, hy, hyproj⟩ := hproj
  have hfy : (yW : FieldComplexification.Carrier (K:=K) V) ∈ H.hodge.step p := by
    have hle : (⨆ r : {r : ℤ // p ≤ r}, H.deligneWeightSubcomponent n r) ≤
        (H.hodge.step p).comap (H.weight.fieldComplexify.step n).subtype := by
      apply iSup_le
      intro r z hz
      exact H.hodge.antitone r.property (H.deligneComponent_le_hodge r (n - r) hz)
    exact hle hy
  have hysum : (yW : FieldComplexification.Carrier (K:=K) V) ∈
      ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, H.deligneComponent i.val.1 i.val.2 := by
    have himage : (yW : FieldComplexification.Carrier (K:=K) V) ∈
        (⨆ r : {r : ℤ // p ≤ r}, H.deligneWeightSubcomponent n r).map
          (H.weight.fieldComplexify.step n).subtype := ⟨yW, hy, rfl⟩
    rw [Submodule.map_iSup] at himage
    have hle : (⨆ r : {r : ℤ // p ≤ r},
        (H.deligneWeightSubcomponent n r).map (H.weight.fieldComplexify.step n).subtype) ≤
        ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, H.deligneComponent i.val.1 i.val.2 := by
      apply iSup_le
      intro r
      rw [H.deligneWeightSubcomponent_ambient_image n r]
      exact le_iSup (fun i : {i : ℤ × ℤ // p ≤ i.1} => H.deligneComponent i.val.1 i.val.2)
        ⟨(r, n - r), r.property⟩
    exact hle himage
  have hdW : x - (yW : FieldComplexification.Carrier (K:=K) V) ∈ H.weight.fieldComplexify.step (n - 1) := by
    apply (H.weightProjection_eq_zero n (xW - yW)).mp
    rw [map_sub, hyproj, sub_self]
  exact Submodule.mem_sup.mpr
    ⟨x - (yW : FieldComplexification.Carrier (K:=K) V), ⟨Submodule.sub_mem _ hx.1 hfy, hdW⟩,
      yW, hysum, sub_add_cancel _ _⟩

/-- Deligne's actual decomposition recovers the original Hodge filtration. -/
theorem deligne_hodge_eq_iSup (H : FieldMixedHodgeStructure K V) (p : ℤ) :
    H.hodge.step p =
      ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, H.deligneComponent i.val.1 i.val.2 := by
  apply le_antisymm
  · obtain ⟨a, b, ha, hb⟩ := H.weight.fieldComplexify.bounded
    have hbase : H.hodge.step p ⊓ H.weight.fieldComplexify.step a ≤
        ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, H.deligneComponent i.val.1 i.val.2 := by
      rw [ha, inf_bot_eq]
      exact bot_le
    have hup : ∀ n : ℤ, a ≤ n → H.hodge.step p ⊓ H.weight.fieldComplexify.step n ≤
        ⨆ i : {i : ℤ × ℤ // p ≤ i.1}, H.deligneComponent i.val.1 i.val.2 := by
      apply Int.leInduction
      · exact hbase
      · intro n hn ih
        apply (H.hodge_weight_step_split_deligne (n + 1) p).trans
        have hi : n + 1 - 1 = n := by omega
        rw [hi]
        exact sup_le ih le_rfl
    by_cases hab : a ≤ b
    · simpa only [hb, inf_top_eq] using hup b hab
    · have htopbot : (⊤ : Submodule ℂ (FieldComplexification.Carrier (K:=K) V)) ≤ ⊥ := by
        have h := H.weight.fieldComplexify.monotone (show b ≤ a by omega)
        simpa only [hb, ha] using h
      exact (le_top.trans htopbot).trans bot_le
  · apply iSup_le
    intro i
    exact (H.deligneComponent_le_hodge i.val.1 i.val.2).trans (H.hodge.antitone i.property)

end FieldMixedHodgeStructure
end CodexAIGC.MixedHodge


