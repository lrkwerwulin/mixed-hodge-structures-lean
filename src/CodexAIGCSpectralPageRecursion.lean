import CodexAIGCFilteredSpectralSequence

/-! Page recursion derived from actual representatives, without a recursion axiom. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory
variable (C : FilteredRationalCochainComplex.{u})

theorem incoming_preserves_cycles (r : ℕ) (a n : ℤ)
    (x : C.complex.X (n-1)) (hx : x ∈ C.spectralCycles r (a+(r:ℤ)) (n-1)) :
    (C.complex.d (n-1) n).hom x ∈ C.spectralCycles r a n := by
  have hdx : (C.complex.d (n-1) n).hom x ∈ (C.weight n).step a := by
    have h := hx.2
    change (C.complex.d (n-1) (n-1+1)).hom x ∈ (C.weight (n-1+1)).step (a+(r:ℤ)-(r:ℤ)) at h
    rw [show n-1+1=n by omega,show a+(r:ℤ)-(r:ℤ)=a by omega] at h
    exact h
  refine ⟨hdx,?_⟩
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom x) ∈ (C.weight (n+1)).step (a-(r:ℤ))
  have hz := congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom x)
    (C.complex.d_comp_d (n-1) n (n+1))
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom x) = 0 at hz
  rw [hz]
  exact Submodule.zero_mem _

theorem incoming_preserves_boundaries (r : ℕ) (a n : ℤ)
    (x : C.complex.X (n-1)) (hx : x ∈ C.spectralBoundaries r (a+(r:ℤ)) (n-1)) :
    (C.complex.d (n-1) n).hom x ∈ C.spectralBoundaries r a n := by
  obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,hv,rfl⟩ := hb
  rw [← hzb,map_add]
  have hzz := congrArg (fun t : C.complex.X (n-1-1) ⟶ C.complex.X n => t.hom v)
    (C.complex.d_comp_d (n-1-1) (n-1) n)
  change (C.complex.d (n-1) n).hom ((C.complex.d (n-1-1) (n-1)).hom v) = 0 at hzz
  rw [hzz,add_zero]
  exact Submodule.mem_sup_right ⟨z,hz,rfl⟩

/-- The preceding page differential, written without a total-degree arithmetic cast. -/
def spectralIncoming (r : ℕ) (a n : ℤ) :
    C.SpectralPage r (a+(r:ℤ)) (n-1) →ₗ[ℚ] C.SpectralPage r a n :=
  gradedMap (C.spectralCycles r (a+(r:ℤ)) (n-1))
    (C.spectralBoundaries r (a+(r:ℤ)) (n-1))
    (C.spectralCycles r a n) (C.spectralBoundaries r a n) (C.complex.d (n-1) n).hom
    (C.incoming_preserves_cycles r a n) (C.incoming_preserves_boundaries r a n)

theorem spectralDifferential_comp_incoming (r : ℕ) (a n : ℤ) :
    (C.spectralDifferential r a n).comp (C.spectralIncoming r a n) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r (a+(r:ℤ)) (n-1))
    (C.spectralBoundaries r (a+(r:ℤ)) (n-1))).mkQ_surjective x
  change gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
    (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
    ⟨(C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v.val),_⟩ = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hz := congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom v.val)
    (C.complex.d_comp_d (n-1) n (n+1))
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v.val) = 0 at hz
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v.val) ∈
    C.spectralBoundaries r (a-(r:ℤ)) (n+1)
  rw [hz]
  exact Submodule.zero_mem _

abbrev pageCycles (r : ℕ) (a n : ℤ) := LinearMap.ker (C.spectralDifferential r a n)

def pageIncomingToCycles (r : ℕ) (a n : ℤ) :
    C.SpectralPage r (a+(r:ℤ)) (n-1) →ₗ[ℚ] C.pageCycles r a n :=
  (C.spectralIncoming r a n).codRestrict _ (fun x => by
    change (C.spectralDifferential r a n) (C.spectralIncoming r a n x) = 0
    exact congrArg (fun l => l x) (C.spectralDifferential_comp_incoming r a n))

abbrev PageCohomology (r : ℕ) (a n : ℤ) :=
  C.pageCycles r a n ⧸ LinearMap.range (C.pageIncomingToCycles r a n)

theorem spectralCycles_succ_le (r : ℕ) (a n : ℤ) :
    C.spectralCycles (r+1) a n ≤ C.spectralCycles r a n := by
  intro x hx
  refine ⟨hx.1,?_⟩
  exact (C.weight (n+1)).monotone (by omega) hx.2

def nextCyclesToPageCycles (r : ℕ) (a n : ℤ) :
    C.spectralCycles (r+1) a n →ₗ[ℚ] C.pageCycles r a n :=
  ((gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)).comp
    (numeratorMap (C.spectralCycles (r+1) a n) (C.spectralCycles r a n) LinearMap.id
      (fun _ hx => C.spectralCycles_succ_le r a n hx))).codRestrict _ (fun x => by
        change gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
          (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
          ⟨(C.complex.d n (n+1)).hom x.val,_⟩ = 0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        apply Submodule.mem_sup_left
        change (C.complex.d n (n+1)).hom x.val ∈ (C.weight (n+1)).step (a-(r:ℤ)-1)
        have hx := x.property.2
        change (C.complex.d n (n+1)).hom x.val ∈ (C.weight (n+1)).step (a-((r+1:ℕ):ℤ)) at hx
        simpa only [Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub] using hx)

def nextCyclesCohomologyClass (r : ℕ) (a n : ℤ) :
    C.spectralCycles (r+1) a n →ₗ[ℚ] C.PageCohomology r a n :=
  (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ.comp (C.nextCyclesToPageCycles r a n)


theorem nextCyclesToPageCycles_surjective (r : ℕ) (a n : ℤ) :
    Function.Surjective (C.nextCyclesToPageCycles r a n) := by
  intro x
  obtain ⟨v,hv⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x.val
  have hd := x.property
  change C.spectralDifferential r a n x.val = 0 at hd
  rw [← hv] at hd
  change gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
    (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
    ⟨(C.complex.d n (n+1)).hom v.val,_⟩ = 0 at hd
  have hdb := (Submodule.Quotient.mk_eq_zero
    (relativeSubspace (C.spectralCycles r (a-(r:ℤ)) (n+1))
      (C.spectralBoundaries r (a-(r:ℤ)) (n+1)))).mp hd
  change (C.complex.d n (n+1)).hom v.val ∈ C.spectralBoundaries r (a-(r:ℤ)) (n+1) at hdb
  unfold spectralBoundaries at hdb
  rw [show n+1-1=n by omega,show a-(r:ℤ)+(r:ℤ)-1=a-1 by omega] at hdb
  obtain ⟨u,hu,b,hb,hub⟩ := Submodule.mem_sup.mp hdb
  obtain ⟨z,hz,rfl⟩ := hb
  have hzW : z ∈ (C.weight n).step a := (C.weight n).monotone (by omega) hz
  have hy : v.val-z ∈ C.spectralCycles (r+1) a n := by
    refine ⟨Submodule.sub_mem _ v.property.1 hzW,?_⟩
    change (C.complex.d n (n+1)).hom (v.val-z) ∈ (C.weight (n+1)).step (a-((r+1:ℕ):ℤ))
    rw [map_sub,← hub]
    have he : u+(C.complex.d n (n+1)).hom z-(C.complex.d n (n+1)).hom z=u := by abel
    rw [he]
    have hi : a-((r+1:ℕ):ℤ)=a-(r:ℤ)-1 := by omega
    rw [hi]
    exact hu
  refine ⟨⟨v.val-z,hy⟩,?_⟩
  apply Subtype.ext
  change gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
    ⟨v.val-z,_⟩ = x.val
  rw [← hv]
  apply (Submodule.Quotient.eq _).mpr
  change v.val-z-v.val ∈ C.spectralBoundaries r a n
  have he : v.val-z-v.val=-z := by abel
  rw [he]
  exact Submodule.mem_sup_left (Submodule.neg_mem _ hz)


theorem nextCyclesCohomologyClass_eq_zero_iff (r : ℕ) (a n : ℤ)
    (x : C.spectralCycles (r+1) a n) :
    C.nextCyclesCohomologyClass r a n x = 0 ↔
      x.val ∈ C.spectralBoundaries (r+1) a n := by
  constructor
  · intro hx
    have hk : C.nextCyclesToPageCycles r a n x ∈ LinearMap.range (C.pageIncomingToCycles r a n) :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨w,hw⟩ := hk
    obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r (a+(r:ℤ)) (n-1))
      (C.spectralBoundaries r (a+(r:ℤ)) (n-1))).mkQ_surjective w
    have he := (congrArg Subtype.val hw).symm
    change gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
      ⟨x.val,_⟩ = gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
        ⟨(C.complex.d (n-1) n).hom v.val,_⟩ at he
    have hd := (Submodule.Quotient.eq (relativeSubspace (C.spectralCycles r a n)
      (C.spectralBoundaries r a n))).mp he
    change x.val-(C.complex.d (n-1) n).hom v.val ∈ C.spectralBoundaries r a n at hd
    obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hd
    obtain ⟨u,hu,rfl⟩ := hb
    have huW : u ∈ (C.weight (n-1)).step (a+(r:ℤ)) :=
      (C.weight (n-1)).monotone (by omega) hu
    have hvu := Submodule.add_mem ((C.weight (n-1)).step (a+(r:ℤ))) v.property.1 huW
    apply Submodule.mem_sup.mpr
    refine ⟨z,hz,(C.complex.d (n-1) n).hom (v.val+u),?_,?_⟩
    · refine ⟨v.val+u,?_,rfl⟩
      change v.val+u ∈ (C.weight (n-1)).step (a+((r+1:ℕ):ℤ)-1)
      rw [show a+((r+1:ℕ):ℤ)-1=a+(r:ℤ) by omega]
      exact hvu
    · rw [map_add]
      have h := hzb
      change z+(C.complex.d (n-1) n).hom u=x.val-(C.complex.d (n-1) n).hom v.val at h
      calc
        z+((C.complex.d (n-1) n).hom v.val+(C.complex.d (n-1) n).hom u) =
            (z+(C.complex.d (n-1) n).hom u)+(C.complex.d (n-1) n).hom v.val := by abel
        _ = (x.val-(C.complex.d (n-1) n).hom v.val)+(C.complex.d (n-1) n).hom v.val := by rw [h]
        _ = x.val := sub_add_cancel _ _
  · intro hx
    obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v,hv,rfl⟩ := hb
    have hvW : v ∈ (C.weight (n-1)).step (a+(r:ℤ)) := by
      change v ∈ (C.weight (n-1)).step (a+((r+1:ℕ):ℤ)-1) at hv
      rw [show a+((r+1:ℕ):ℤ)-1=a+(r:ℤ) by omega] at hv
      exact hv
    have hzW : z ∈ (C.weight n).step a := (C.weight n).monotone (by omega) hz
    have hdv : (C.complex.d (n-1) n).hom v ∈ (C.weight n).step a := by
      have h := Submodule.sub_mem ((C.weight n).step a) x.property.1 hzW
      rw [← hzb] at h
      have he : z+(C.complex.d (n-1) n).hom v-z=(C.complex.d (n-1) n).hom v := by abel
      rwa [he] at h
    have hvc : v ∈ C.spectralCycles r (a+(r:ℤ)) (n-1) := by
      refine ⟨hvW,?_⟩
      change (C.complex.d (n-1) (n-1+1)).hom v ∈ (C.weight (n-1+1)).step (a+(r:ℤ)-(r:ℤ))
      rw [show n-1+1=n by omega,show a+(r:ℤ)-(r:ℤ)=a by omega]
      exact hdv
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨gradedClass (C.spectralCycles r (a+(r:ℤ)) (n-1))
      (C.spectralBoundaries r (a+(r:ℤ)) (n-1)) ⟨v,hvc⟩,?_⟩
    apply Subtype.ext
    change gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
      ⟨(C.complex.d (n-1) n).hom v,_⟩ =
      gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n) ⟨x.val,_⟩
    apply (Submodule.Quotient.eq _).mpr
    change (C.complex.d (n-1) n).hom v-x.val ∈ C.spectralBoundaries r a n
    rw [← hzb]
    have he : (C.complex.d (n-1) n).hom v-(z+(C.complex.d (n-1) n).hom v)=-z := by abel
    rw [he]
    exact Submodule.mem_sup_left (Submodule.neg_mem _ hz)

/-- The next-page map is induced by genuine cycles and annihilates precisely next boundaries. -/
def nextPageToCohomology (r : ℕ) (a n : ℤ) :
    C.SpectralPage (r+1) a n →ₗ[ℚ] C.PageCohomology r a n :=
  (relativeSubspace (C.spectralCycles (r+1) a n) (C.spectralBoundaries (r+1) a n)).liftQ
    (C.nextCyclesCohomologyClass r a n) (by
      intro x hx
      exact (C.nextCyclesCohomologyClass_eq_zero_iff r a n x).mpr hx)

/-- Full page recursion, proved by actual representative lifting and denominator comparison. -/
def nextPageEquiv (r : ℕ) (a n : ℤ) :
    C.SpectralPage (r+1) a n ≃ₗ[ℚ] C.PageCohomology r a n :=
  LinearEquiv.ofBijective (C.nextPageToCohomology r a n) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles (r+1) a n)
        (C.spectralBoundaries (r+1) a n)).mkQ_surjective x
      change C.nextCyclesCohomologyClass r a n v=0 at hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (C.nextCyclesCohomologyClass_eq_zero_iff r a n v).mp hx
    · intro x
      obtain ⟨v,rfl⟩ := (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ_surjective x
      obtain ⟨w,hw⟩ := C.nextCyclesToPageCycles_surjective r a n v
      refine ⟨gradedClass (C.spectralCycles (r+1) a n) (C.spectralBoundaries (r+1) a n) w,?_⟩
      change (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ (C.nextCyclesToPageCycles r a n w)=
        (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ v
      rw [hw])


/-- The actual adjacent page differentials as a mathlib short complex. -/
def pageShortComplex (r : ℕ) (a n : ℤ) : ShortComplex (ModuleCat.{u} ℚ) :=
  ShortComplex.mk (ModuleCat.ofHom (C.spectralIncoming r a n))
    (ModuleCat.ofHom (C.spectralDifferential r a n))
    (by apply ModuleCat.hom_ext; exact C.spectralDifferential_comp_incoming r a n)

/-- Full page recursion expressed using mathlib's genuine homology object. -/
def nextPageHomologyIso (r : ℕ) (a n : ℤ) :
    ModuleCat.of ℚ (C.SpectralPage (r+1) a n) ≅ (C.pageShortComplex r a n).homology :=
  (C.nextPageEquiv r a n).toModuleIso ≪≫ (C.pageShortComplex r a n).moduleCatHomologyIso.symm

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
