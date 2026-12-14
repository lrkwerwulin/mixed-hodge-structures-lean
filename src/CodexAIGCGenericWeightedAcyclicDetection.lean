import CodexAIGCGenericSpectralConvergence

/-! Prepared, unverified bounded-weight acyclicity detection. Vanishing of
actual graded cohomology is a generic lemma premise, not an added MHC field.
Terms need not be finite-dimensional. The proof lowers an actual cycle's
weight using a genuine boundary lift in GrW. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory CategoryTheory.Limits
variable {K : Type*} [Field K] (C : WeightedCochainComplex K)

theorem cycles_are_boundaries_of_graded_cohomology_zero (n : ℤ)
    (hzero : ∀ a : ℤ, IsZero ((C.weightGraded a).homology n))
    (x : C.cochainCycles n) :
    ∃ y : C.complex.X (n-1), (C.complex.d (n-1) n).hom y=x.val := by
  obtain ⟨L,U,hL,hU⟩ := (C.weight n).bounded
  have hstep : ∀ a : ℤ, L ≤ a → ∀ t : C.cochainCycles n,
      t.val ∈ (C.weight n).step a →
      ∃ y : C.complex.X (n-1), (C.complex.d (n-1) n).hom y=t.val := by
    intro a ha
    induction a,ha using Int.leInduction with
    | base =>
      intro t ht
      rw [hL] at ht
      exact ⟨0,by simpa only [map_zero] using ht.symm⟩
    | succ a ha ih =>
      intro t ht
      let z : C.spectralCycles 1 (a+1) n := ⟨t.val,⟨ht,by
        change (C.complex.d n (n+1)).hom t.val ∈ (C.weight (n+1)).step (a+1-1)
        rw [t.property]
        exact Submodule.zero_mem _⟩⟩
      let g := C.cyclesOneToGradedCycles (a+1) n z
      let e : ModuleCat.of K (C.GradedCohomology (a+1) n) ≅
          (C.weightGraded (a+1)).homology n :=
        (C.eOneEquiv (a+1) n).symm.toModuleIso ≪≫ C.eOneComplexHomologyIso (a+1) n
      have hq : (LinearMap.range (C.gradedIncoming (a+1) n)).mkQ g=0 := by
        apply e.toLinearEquiv.injective
        letI : Subsingleton ((C.weightGraded (a+1)).homology n) :=
          ModuleCat.subsingleton_of_isZero (hzero (a+1))
        exact Subsingleton.elim _ _
      obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
      obtain ⟨w,rfl⟩ := ((C.weight (n-1)).gradedDenominator (a+1)).mkQ_surjective v
      have heq : gradedClass ((C.weight n).step (a+1)) ((C.weight n).step a)
          ⟨(C.complex.d (n-1) n).hom w.val,
            C.weight_preserves (n-1) n (a+1) ⟨w.val,w.property,rfl⟩⟩ =
        gradedClass ((C.weight n).step (a+1)) ((C.weight n).step a) ⟨t.val,ht⟩ := by
        have hvval := congrArg Subtype.val hv
        change gradedClass ((C.weight n).step (a+1)) ((C.weight n).step (a+1-1)) _ =
          gradedClass ((C.weight n).step (a+1)) ((C.weight n).step (a+1-1)) _ at hvval
        have haeq : a+1-1=a := by omega
        rw [haeq] at hvval
        exact hvval
      have hrem : t.val-(C.complex.d (n-1) n).hom w.val ∈ (C.weight n).step a := by
        change (⟨t.val-(C.complex.d (n-1) n).hom w.val,
          ((C.weight n).step (a+1)).sub_mem ht
            (C.weight_preserves (n-1) n (a+1) ⟨w.val,w.property,rfl⟩)⟩ : (C.weight n).step (a+1)) ∈
          relativeSubspace ((C.weight n).step (a+1)) ((C.weight n).step a)
        apply (Submodule.Quotient.mk_eq_zero (relativeSubspace ((C.weight n).step (a+1)) ((C.weight n).step a))).mp
        change gradedClass ((C.weight n).step (a+1)) ((C.weight n).step a)
          (⟨t.val,ht⟩-⟨(C.complex.d (n-1) n).hom w.val,
            C.weight_preserves (n-1) n (a+1) ⟨w.val,w.property,rfl⟩⟩)=0
        rw [map_sub,heq,sub_self]
      let rem : C.cochainCycles n := ⟨t.val-(C.complex.d (n-1) n).hom w.val,by
        change (C.complex.d n (n+1)).hom (t.val-(C.complex.d (n-1) n).hom w.val)=0
        have hd0 : (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom w.val)=0 :=
          congrArg (fun f : C.complex.X (n-1) ⟶ C.complex.X (n+1) => f.hom w.val)
            (C.complex.d_comp_d (n-1) n (n+1))
        rw [map_sub,t.property,hd0,sub_self]⟩
      obtain ⟨u,hu⟩ := ih rem hrem
      refine ⟨u+w.val,?_⟩
      rw [map_add,hu]
      exact sub_add_cancel _ _
  exact hstep (max L U) (le_max_left L U) x
    ((C.weight n).monotone (le_max_right L U) (by rw [hU]; trivial))
end CodexAIGC.MixedHodge.WeightedCochainComplex
