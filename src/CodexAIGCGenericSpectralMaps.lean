import CodexAIGCGenericSpectralSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex.Map
open CategoryTheory
variable {K : Type v} [Field K] {C D E : WeightedCochainComplex.{u} K}

 theorem comm_value (f : Map C D) (i j : ℤ) (x : C.complex.X i) :
    (D.complex.d i j).hom ((f.chainMap.f i).hom x)=
      (f.chainMap.f j).hom ((C.complex.d i j).hom x) :=
  congrArg (fun m => m.hom x) (f.chainMap.comm i j)

 theorem preserves_cycles (f : Map C D) (r : ℕ) (a n : ℤ)
    (x : C.complex.X n) (hx : x ∈ C.spectralCycles r a n) :
    (f.chainMap.f n).hom x ∈ D.spectralCycles r a n := by
  refine ⟨f.weight_preserves n a ⟨x,hx.1,rfl⟩,?_⟩
  change (D.complex.d n (n+1)).hom ((f.chainMap.f n).hom x) ∈
    (D.weight (n+1)).step (a-(r:ℤ))
  rw [f.comm_value]
  exact f.weight_preserves (n+1) (a-(r:ℤ)) ⟨_,hx.2,rfl⟩

 theorem preserves_boundaries (f : Map C D) (r : ℕ) (a n : ℤ)
    (x : C.complex.X n) (hx : x ∈ C.spectralBoundaries r a n) :
    (f.chainMap.f n).hom x ∈ D.spectralBoundaries r a n := by
  obtain ⟨z,hz,b,⟨v,hv,rfl⟩,h⟩ := Submodule.mem_sup.mp hx
  rw [← h,map_add]
  apply Submodule.add_mem
  · exact Submodule.mem_sup_left (f.weight_preserves n (a-1) ⟨z,hz,rfl⟩)
  · rw [← f.comm_value]
    exact Submodule.mem_sup_right ⟨(f.chainMap.f (n-1)).hom v,
      f.weight_preserves (n-1) (a+(r:ℤ)-1) ⟨v,hv,rfl⟩,rfl⟩

 def spectralMap (f : Map C D) (r : ℕ) (a n : ℤ) :
    C.SpectralPage r a n →ₗ[K] D.SpectralPage r a n :=
  gradedMap _ _ _ _ (f.chainMap.f n).hom
    (f.preserves_cycles r a n) (f.preserves_boundaries r a n)

@[simp] theorem spectralMap_class (f : Map C D) (r : ℕ) (a n : ℤ)
    (x : C.spectralCycles r a n) :
    f.spectralMap r a n (gradedClass _ _ x)=
      gradedClass (D.spectralCycles r a n) (D.spectralBoundaries r a n)
        ⟨(f.chainMap.f n).hom x.val,f.preserves_cycles r a n x.val x.property⟩ := rfl

 theorem spectralMap_id (r : ℕ) (a n : ℤ) :
    (Map.id C).spectralMap r a n=LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x
  rfl

 theorem spectralMap_comp (f : Map C D) (g : Map D E) (r : ℕ) (a n : ℤ) :
    (Map.comp g f).spectralMap r a n=
      (g.spectralMap r a n).comp (f.spectralMap r a n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x
  rfl

 theorem spectralMap_differential (f : Map C D) (r : ℕ) (a n : ℤ) :
    (D.spectralDifferential r a n).comp (f.spectralMap r a n)=
      (f.spectralMap r (a-(r:ℤ)) (n+1)).comp (C.spectralDifferential r a n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x
  change gradedClass _ _ ⟨_,_⟩=gradedClass _ _ ⟨_,_⟩
  apply congrArg (gradedClass _ _)
  apply Subtype.ext
  exact f.comm_value n (n+1) v.val

 theorem spectralMap_incoming (f : Map C D) (r : ℕ) (a n : ℤ) :
    (D.spectralIncoming r a n).comp (f.spectralMap r (a+(r:ℤ)) (n-1))=
      (f.spectralMap r a n).comp (C.spectralIncoming r a n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r (a+(r:ℤ)) (n-1))
    (C.spectralBoundaries r (a+(r:ℤ)) (n-1))).mkQ_surjective x
  change gradedClass _ _ ⟨_,_⟩=gradedClass _ _ ⟨_,_⟩
  apply congrArg (gradedClass _ _)
  apply Subtype.ext
  exact f.comm_value (n-1) n v.val

 def pageCyclesMap (f : Map C D) (r : ℕ) (a n : ℤ) :
    C.pageCycles r a n →ₗ[K] D.pageCycles r a n :=
  numeratorMap _ _ (f.spectralMap r a n) (fun x hx => by
    change D.spectralDifferential r a n (f.spectralMap r a n x)=0
    have h := congrArg (fun t => t x) (f.spectralMap_differential r a n)
    change D.spectralDifferential r a n (f.spectralMap r a n x)=
      f.spectralMap r (a-(r:ℤ)) (n+1) (C.spectralDifferential r a n x) at h
    rw [h,hx,map_zero])

 theorem pageCyclesMap_incoming (f : Map C D) (r : ℕ) (a n : ℤ) (x) :
    f.pageCyclesMap r a n (C.pageIncomingToCycles r a n x)=
      D.pageIncomingToCycles r a n (f.spectralMap r (a+(r:ℤ)) (n-1) x) := by
  apply Subtype.ext
  exact (congrArg (fun t => t x) (f.spectralMap_incoming r a n)).symm

 def pageCohomologyMap (f : Map C D) (r : ℕ) (a n : ℤ) :
    C.PageCohomology r a n →ₗ[K] D.PageCohomology r a n :=
  (LinearMap.range (C.pageIncomingToCycles r a n)).mapQ
    (LinearMap.range (D.pageIncomingToCycles r a n)) (f.pageCyclesMap r a n)
    (by rintro x ⟨y,rfl⟩; exact ⟨_,(f.pageCyclesMap_incoming r a n y).symm⟩)

 theorem nextPageEquiv_natural (f : Map C D) (r : ℕ) (a n : ℤ) :
    (D.nextPageEquiv r a n).toLinearMap.comp (f.spectralMap (r+1) a n)=
      (f.pageCohomologyMap r a n).comp (C.nextPageEquiv r a n).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles (r+1) a n)
    (C.spectralBoundaries (r+1) a n)).mkQ_surjective x
  rfl

/-- Strictness of the incoming differential gives injectivity after actual homology. -/
 theorem pageCohomologyMap_injective_of_strict (f : Map C D) (r : ℕ) (a n : ℤ)
    (hinj : Function.Injective (f.spectralMap r a n))
    (hstrict : (LinearMap.range (f.spectralMap r (a+(r:ℤ)) (n-1))).map
        (D.spectralIncoming r a n)=
      LinearMap.range (D.spectralIncoming r a n) ⊓ LinearMap.range (f.spectralMap r a n)) :
    Function.Injective (f.pageCohomologyMap r a n) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨v,rfl⟩ := (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ_surjective x
  change (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ
    (f.pageCyclesMap r a n v)=0 at hx
  obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  have hmem : f.spectralMap r a n v.val ∈
      (LinearMap.range (f.spectralMap r (a+(r:ℤ)) (n-1))).map (D.spectralIncoming r a n) := by
    rw [hstrict]
    exact ⟨⟨y,congrArg Subtype.val hy⟩,⟨v.val,rfl⟩⟩
  obtain ⟨y,⟨z,rfl⟩,hz⟩ := hmem
  have he : C.spectralIncoming r a n z=v.val := by
    apply hinj
    rw [← hz]
    exact (congrArg (fun t => t z) (f.spectralMap_incoming r a n)).symm
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨z,Subtype.ext he⟩

 theorem range_pageCohomologyMap (f : Map C D) (r : ℕ) (a n : ℤ)
    (hinj : Function.Injective (f.spectralMap r (a-(r:ℤ)) (n+1))) :
    LinearMap.range (f.pageCohomologyMap r a n)=
      ((LinearMap.range (f.spectralMap r a n)).comap (D.pageCycles r a n).subtype).map
        (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ_surjective x
    exact ⟨f.pageCyclesMap r a n v,⟨v.val,rfl⟩,rfl⟩
  · rintro y ⟨x,⟨z,hz⟩,rfl⟩
    have hcycle : z ∈ C.pageCycles r a n := by
      apply hinj
      rw [map_zero]
      have h := congrArg (fun t => t z) (f.spectralMap_differential r a n)
      change D.spectralDifferential r a n (f.spectralMap r a n z)=
        f.spectralMap r (a-(r:ℤ)) (n+1) (C.spectralDifferential r a n z) at h
      change f.spectralMap r a n z=x.val at hz
      rw [hz,x.property] at h
      exact h.symm
    refine ⟨(LinearMap.range (C.pageIncomingToCycles r a n)).mkQ ⟨z,hcycle⟩,?_⟩
    change (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ
      (f.pageCyclesMap r a n ⟨z,hcycle⟩)=
        (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ x
    apply congrArg _
    exact Subtype.ext hz

 theorem spectralMap_succ_injective (f : Map C D) (r : ℕ) (a n : ℤ)
    (h : Function.Injective (f.pageCohomologyMap r a n)) :
    Function.Injective (f.spectralMap (r+1) a n) := by
  intro x y hxy
  apply (C.nextPageEquiv r a n).injective
  apply h
  have hn := f.nextPageEquiv_natural r a n
  have hx := congrArg (fun t => t x) hn
  have hy := congrArg (fun t => t y) hn
  change D.nextPageEquiv r a n (f.spectralMap (r+1) a n x)=
    f.pageCohomologyMap r a n (C.nextPageEquiv r a n x) at hx
  change D.nextPageEquiv r a n (f.spectralMap (r+1) a n y)=
    f.pageCohomologyMap r a n (C.nextPageEquiv r a n y) at hy
  rw [← hx,← hy,hxy]

 theorem range_spectralMap_succ (f : Map C D) (r : ℕ) (a n : ℤ) :
    LinearMap.range (f.spectralMap (r+1) a n)=
      (LinearMap.range (f.pageCohomologyMap r a n)).comap
        (D.nextPageEquiv r a n).toLinearMap := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    exact ⟨C.nextPageEquiv r a n x,
      (congrArg (fun t => t x) (f.nextPageEquiv_natural r a n)).symm⟩
  · rintro y ⟨x,hx⟩
    refine ⟨(C.nextPageEquiv r a n).symm x,?_⟩
    apply (D.nextPageEquiv r a n).injective
    have h := congrArg (fun t => t ((C.nextPageEquiv r a n).symm x))
      (f.nextPageEquiv_natural r a n)
    change D.nextPageEquiv r a n (f.spectralMap (r+1) a n ((C.nextPageEquiv r a n).symm x))=
      f.pageCohomologyMap r a n (C.nextPageEquiv r a n ((C.nextPageEquiv r a n).symm x)) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.trans hx

 theorem pageCohomologyMap_surjective_of_strict (f : Map C D) (r : ℕ) (a n : ℤ)
    (hsurj : Function.Surjective (f.spectralMap r a n))
    (hstrict : (LinearMap.ker (f.spectralMap r a n)).map (C.spectralDifferential r a n)=
      LinearMap.range (C.spectralDifferential r a n) ⊓
        LinearMap.ker (f.spectralMap r (a-(r:ℤ)) (n+1))) :
    Function.Surjective (f.pageCohomologyMap r a n) := by
  intro x
  obtain ⟨v,rfl⟩ := (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ_surjective x
  obtain ⟨z,hz⟩ := hsurj v.val
  have hd : C.spectralDifferential r a n z ∈
      (LinearMap.ker (f.spectralMap r a n)).map (C.spectralDifferential r a n) := by
    rw [hstrict]
    refine ⟨⟨z,rfl⟩,?_⟩
    have h := congrArg (fun t => t z) (f.spectralMap_differential r a n)
    change D.spectralDifferential r a n (f.spectralMap r a n z)=
      f.spectralMap r (a-(r:ℤ)) (n+1) (C.spectralDifferential r a n z) at h
    rw [hz,v.property] at h
    exact h.symm
  obtain ⟨w,hw,hwz⟩ := hd
  have hc : z-w ∈ C.pageCycles r a n := by
    change C.spectralDifferential r a n (z-w)=0
    rw [map_sub,hwz,sub_self]
  refine ⟨(LinearMap.range (C.pageIncomingToCycles r a n)).mkQ ⟨z-w,hc⟩,?_⟩
  change (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ
    (f.pageCyclesMap r a n ⟨z-w,hc⟩)=
      (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ v
  apply congrArg _
  apply Subtype.ext
  change f.spectralMap r a n (z-w)=v.val
  rw [map_sub,hw,hz,sub_zero]

 theorem spectralMap_succ_surjective (f : Map C D) (r : ℕ) (a n : ℤ)
    (h : Function.Surjective (f.pageCohomologyMap r a n)) :
    Function.Surjective (f.spectralMap (r+1) a n) := by
  intro y
  obtain ⟨x,hx⟩ := h (D.nextPageEquiv r a n y)
  refine ⟨(C.nextPageEquiv r a n).symm x,?_⟩
  apply (D.nextPageEquiv r a n).injective
  have he := congrArg (fun t => t ((C.nextPageEquiv r a n).symm x))
    (f.nextPageEquiv_natural r a n)
  change D.nextPageEquiv r a n (f.spectralMap (r+1) a n ((C.nextPageEquiv r a n).symm x))=
    f.pageCohomologyMap r a n (C.nextPageEquiv r a n ((C.nextPageEquiv r a n).symm x)) at he
  rw [LinearEquiv.apply_symm_apply] at he
  exact he.trans hx

 theorem pageCohomology_range_eq_kernel (f : Map C D) (g : Map D E)
    (r : ℕ) (a n : ℤ)
    (heq : ∀ b m, LinearMap.range (f.spectralMap r b m)=LinearMap.ker (g.spectralMap r b m))
    (hinj : Function.Injective (f.spectralMap r (a-(r:ℤ)) (n+1)))
    (hsurj : Function.Surjective (g.spectralMap r (a+(r:ℤ)) (n-1))) :
    LinearMap.range (f.pageCohomologyMap r a n)=LinearMap.ker (g.pageCohomologyMap r a n) := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ_surjective x
    have hz : g.spectralMap r a n (f.spectralMap r a n v.val)=0 := by
      change f.spectralMap r a n v.val ∈ LinearMap.ker (g.spectralMap r a n)
      rw [← heq a n]
      exact ⟨_,rfl⟩
    change (LinearMap.range (E.pageIncomingToCycles r a n)).mkQ
      (g.pageCyclesMap r a n (f.pageCyclesMap r a n v))=0
    have hzero : g.pageCyclesMap r a n (f.pageCyclesMap r a n v)=0 := Subtype.ext hz
    rw [hzero,map_zero]
  · intro x hx
    obtain ⟨v,rfl⟩ := (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ_surjective x
    change (LinearMap.range (E.pageIncomingToCycles r a n)).mkQ (g.pageCyclesMap r a n v)=0 at hx
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨z,hz⟩ := hsurj y
    let w : D.pageCycles r a n := v-D.pageIncomingToCycles r a n z
    have hw : w.val ∈ LinearMap.ker (g.spectralMap r a n) := by
      change g.spectralMap r a n (v.val-D.spectralIncoming r a n z)=0
      rw [map_sub]
      have hcomm := congrArg (fun t => t z) (g.spectralMap_incoming r a n)
      change E.spectralIncoming r a n (g.spectralMap r (a+(r:ℤ)) (n-1) z)=
        g.spectralMap r a n (D.spectralIncoming r a n z) at hcomm
      rw [← hcomm,hz]
      have hh := congrArg Subtype.val hy
      change E.spectralIncoming r a n y=g.spectralMap r a n v.val at hh
      rw [hh,sub_self]
    rw [← heq a n] at hw
    obtain ⟨t,ht⟩ := hw
    have htcycle : t ∈ C.pageCycles r a n := by
      apply hinj
      rw [map_zero]
      have hh := congrArg (fun l => l t) (f.spectralMap_differential r a n)
      change D.spectralDifferential r a n (f.spectralMap r a n t)=
        f.spectralMap r (a-(r:ℤ)) (n+1) (C.spectralDifferential r a n t) at hh
      change f.spectralMap r a n t=w.val at ht
      rw [ht,w.property] at hh
      exact hh.symm
    refine ⟨(LinearMap.range (C.pageIncomingToCycles r a n)).mkQ ⟨t,htcycle⟩,?_⟩
    have he : f.pageCyclesMap r a n ⟨t,htcycle⟩=w := Subtype.ext ht
    change (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ
      (f.pageCyclesMap r a n ⟨t,htcycle⟩)=
        (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ v
    rw [he]
    change (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ
      (v-D.pageIncomingToCycles r a n z)=_
    rw [map_sub]
    have hz0 : (LinearMap.range (D.pageIncomingToCycles r a n)).mkQ
        (D.pageIncomingToCycles r a n z)=0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,rfl⟩
    rw [hz0,sub_zero]

 theorem spectralMap_succ_range_eq_kernel (f : Map C D) (g : Map D E)
    (r : ℕ) (a n : ℤ)
    (h : LinearMap.range (f.pageCohomologyMap r a n)=LinearMap.ker (g.pageCohomologyMap r a n)) :
    LinearMap.range (f.spectralMap (r+1) a n)=LinearMap.ker (g.spectralMap (r+1) a n) := by
  rw [f.range_spectralMap_succ,h]
  ext x
  change g.pageCohomologyMap r a n (D.nextPageEquiv r a n x)=0 ↔
    g.spectralMap (r+1) a n x=0
  have hn := congrArg (fun t => t x) (g.nextPageEquiv_natural r a n)
  change E.nextPageEquiv r a n (g.spectralMap (r+1) a n x)=
    g.pageCohomologyMap r a n (D.nextPageEquiv r a n x) at hn
  rw [← hn]
  exact (E.nextPageEquiv r a n).map_eq_zero_iff

end CodexAIGC.MixedHodge.WeightedCochainComplex.Map
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
variable {K : Type v} [Field K] (C : WeightedCochainComplex.{u} K)

 theorem spectralDifferentialTo_eq_gradedMap (r : ℕ) (a n b m : ℤ)
    (hab : a-(r:ℤ)=b) (hnm : n+1=m)
    (hP : ∀ x, x ∈ C.spectralCycles r a n → (C.complex.d n m).hom x ∈ C.spectralCycles r b m)
    (hQ : ∀ x, x ∈ C.spectralBoundaries r a n → (C.complex.d n m).hom x ∈ C.spectralBoundaries r b m) :
    C.spectralDifferentialTo r a n b m hab hnm=
      gradedMap _ _ _ _ (C.complex.d n m).hom hP hQ := by
  subst b
  subst m
  rfl

 theorem spectralIncoming_eq_differentialTo (r : ℕ) (a n : ℤ) :
    C.spectralIncoming r a n=C.spectralDifferentialTo r (a+(r:ℤ)) (n-1) a n
      (by omega) (by omega) := by
  exact (C.spectralDifferentialTo_eq_gradedMap r _ _ _ _ (by omega) (by omega)
    (C.incoming_preserves_cycles r a n) (C.incoming_preserves_boundaries r a n)).symm

end CodexAIGC.MixedHodge.WeightedCochainComplex
