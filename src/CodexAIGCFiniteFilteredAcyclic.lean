import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.FiniteFilteredAcyclic
variable {R : Type} [CommRing R] {C : CochainComplex (ModuleCat.{0} R) ℤ}

theorem comm_apply {A B : CochainComplex (ModuleCat R) ℤ} (u : A ⟶ B)
    (i j : ℤ) (x : A.X i) :
    u.f j (A.d i j x) = B.d i j (u.f i x) :=
  (ConcreteCategory.congr_hom (u.comm i j) x).symm

theorem exactAt_iff_preimages (n : ℤ) : C.ExactAt n ↔
    ∀ z : C.X n, C.d n (n+1) z = 0 → ∃ b : C.X (n-1), C.d (n-1) n b = z := by
  rw [C.exactAt_iff' (n-1) n (n+1) (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
  rfl

theorem d_squared (n : ℤ) (b : C.X (n-1)) :
    C.d n (n+1) (C.d (n-1) n b) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d (n-1) n (n+1)) b

theorem lower_cycle_of_exact {A B G : CochainComplex (ModuleCat R) ℤ}
    (i : A ⟶ C) [Mono i] (j : B ⟶ A) (q : A ⟶ G) [Epi q]
    (hjq : j ≫ q = 0) (he : (ShortComplex.mk j q hjq).Exact)
    (n : ℤ) (hg : G.ExactAt n) (z : C.X n)
    (hz : z ∈ LinearMap.range (i.f n).hom) (hcycle : C.d n (n+1) z = 0) :
    ∃ b : C.X (n-1), z - C.d (n-1) n b ∈ LinearMap.range ((j ≫ i).f n).hom := by
  obtain ⟨x,hx⟩ := hz
  change i.f n x = z at hx
  have hcx : A.d n (n+1) x = 0 := by
    apply (ModuleCat.mono_iff_injective (i.f (n+1))).1 inferInstance
    rw [comm_apply,map_zero]
    exact hx ▸ hcycle
  have hcq : G.d n (n+1) (q.f n x) = 0 := by
    rw [← comm_apply,hcx,map_zero]
  obtain ⟨b,hb⟩ := (exactAt_iff_preimages n).1 hg (q.f n x) hcq
  obtain ⟨b0,hb0⟩ := (ModuleCat.epi_iff_surjective (q.f (n-1))).1 inferInstance b
  have hqr : q.f n (x - A.d (n-1) n b0) = 0 := by
    rw [map_sub,comm_apply,hb0,hb,sub_self]
  have hn := he.map (eval (ModuleCat R) (.up ℤ) n)
  obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hn
    (x - A.d (n-1) n b0) hqr
  change j.f n y = x - A.d (n-1) n b0 at hy
  refine ⟨i.f (n-1) b0,y,?_⟩
  change i.f n (j.f n y) = z - C.d (n-1) n (i.f (n-1) b0)
  rw [hy,map_sub,hx,comm_apply]

theorem exactAt_of_reduction (n : ℤ) (F : ℤ → Submodule R (C.X n))
    (hm : Monotone F) (hl : ∃ l : ℤ, F l = ⊥)
    (hu : ∀ z : C.X n, ∃ a : ℤ, z ∈ F a)
    (hr : ∀ (a : ℤ) (z : C.X n), z ∈ F a → C.d n (n+1) z = 0 →
      ∃ b : C.X (n-1), z - C.d (n-1) n b ∈ F (a-1)) : C.ExactAt n := by
  obtain ⟨l,hl⟩ := hl
  have hlz : ∀ z ∈ F l, z = 0 := by intro z hz; rw [hl] at hz; exact hz
  have hind (j : ℕ) : ∀ z ∈ F (l+j), C.d n (n+1) z = 0 →
      ∃ b : C.X (n-1), C.d (n-1) n b = z := by
    induction j with
    | zero =>
      intro z hz hc
      have he : l+((0:ℕ):ℤ) = l := by omega
      have hz0 := hlz z (he ▸ hz)
      exact ⟨0,(map_zero _).trans hz0.symm⟩
    | succ j ih =>
      intro z hz hc
      obtain ⟨b,hb⟩ := hr (l+((j:ℤ)+1)) z (by simpa using hz) hc
      have he : l+((j:ℤ)+1)-1 = l+j := by omega
      rw [he] at hb
      have hcr : C.d n (n+1) (z - C.d (n-1) n b) = 0 := by
        rw [map_sub,hc,d_squared,sub_self]
      obtain ⟨c,hc⟩ := ih _ hb hcr
      refine ⟨b+c,?_⟩
      rw [map_add,hc]
      abel
  apply (exactAt_iff_preimages n).2
  intro z hc
  obtain ⟨a,ha⟩ := hu z
  by_cases h : a ≤ l
  · have hz0 := hlz z (hm h ha)
    exact ⟨0,(map_zero _).trans hz0.symm⟩
  · let j := (a-l).toNat
    have he : l+(j:ℤ) = a := by dsimp [j]; omega
    exact hind j z (he.symm ▸ ha) hc

def layerMap (W : ℤ → Subobject C) (hm : Monotone W) (a : ℤ) :
    (W (a-1) : CochainComplex (ModuleCat R) ℤ) ⟶ (W a : CochainComplex (ModuleCat R) ℤ) :=
  Subobject.ofLE _ _ (hm (by omega))

theorem lower_cycle (W : ℤ → Subobject C) (hm : Monotone W)
    (a n : ℤ) (hg : (cokernel (layerMap W hm a)).ExactAt n)
    (z : C.X n) (hz : z ∈ LinearMap.range ((W a).arrow.f n).hom)
    (hcycle : C.d n (n+1) z = 0) :
    ∃ b : C.X (n-1), z - C.d (n-1) n b ∈
      LinearMap.range ((W (a-1)).arrow.f n).hom := by
  let A := (W a : CochainComplex (ModuleCat R) ℤ)
  let B := (W (a-1) : CochainComplex (ModuleCat R) ℤ)
  let i : A ⟶ C := (W a).arrow
  let j : B ⟶ A := layerMap W hm a
  let G := cokernel j
  let q : A ⟶ G := cokernel.π j
  obtain ⟨x,hx⟩ := hz
  change i.f n x = z at hx
  have hcx : A.d n (n+1) x = 0 := by
    apply (ModuleCat.mono_iff_injective (i.f (n+1))).1 inferInstance
    rw [comm_apply,map_zero]
    exact hx ▸ hcycle
  have hcq : G.d n (n+1) (q.f n x) = 0 := by
    rw [← comm_apply,hcx,map_zero]
  obtain ⟨b,hb⟩ := (exactAt_iff_preimages n).1 hg (q.f n x) hcq
  obtain ⟨b0,hb0⟩ := (ModuleCat.epi_iff_surjective (q.f (n-1))).1 inferInstance b
  have hqr : q.f n (x - A.d (n-1) n b0) = 0 := by
    rw [map_sub,comm_apply,hb0,hb,sub_self]
  let E := ShortComplex.mk j q (cokernel.condition j)
  have he : E.Exact := ShortComplex.exact_cokernel j
  have hn := he.map (eval (ModuleCat R) (.up ℤ) n)
  obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hn
    (x - A.d (n-1) n b0) hqr
  change j.f n y = x - A.d (n-1) n b0 at hy
  refine ⟨i.f (n-1) b0,y,?_⟩
  have hji : j ≫ i = (W (a-1)).arrow := Subobject.ofLE_arrow (hm (by omega))
  have hji' := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hji n) y
  change i.f n (j.f n y) = (W (a-1)).arrow.f n y at hji'
  rw [← hji',hy,map_sub,hx,comm_apply]

theorem range_mono (W : ℤ → Subobject C) (hm : Monotone W) {a b : ℤ} (h : a ≤ b) (n : ℤ) :
    LinearMap.range ((W a).arrow.f n).hom ≤ LinearMap.range ((W b).arrow.f n).hom := by
  rintro z ⟨x,rfl⟩
  let u := Subobject.ofLE (W a) (W b) (hm h)
  refine ⟨u.f n x,?_⟩
  have he : u ≫ (W b).arrow = (W a).arrow := Subobject.ofLE_arrow (hm h)
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he n) x

theorem exactAt_of_graded (W : ℤ → Subobject C) (hm : Monotone W) (n : ℤ)
    (hl : ∃ a : ℤ, IsZero ((W a : CochainComplex (ModuleCat R) ℤ).X n))
    (hu : ∃ a : ℤ, IsIso ((W a).arrow.f n))
    (hg : ∀ a : ℤ, (cokernel (layerMap W hm a)).ExactAt n) : C.ExactAt n := by
  obtain ⟨l,hl⟩ := hl
  have hlz : ∀ z ∈ LinearMap.range ((W l).arrow.f n).hom, z = 0 := by
    rintro z ⟨x,rfl⟩
    have hi : (W l).arrow.f n = 0 := hl.eq_of_src _ _
    rw [hi]
    rfl
  have hind (j : ℕ) : ∀ z ∈ LinearMap.range ((W (l+j)).arrow.f n).hom,
      C.d n (n+1) z = 0 → ∃ b : C.X (n-1), C.d (n-1) n b = z := by
    induction j with
    | zero =>
      intro z hz hc
      have he : l+((0:ℕ):ℤ) = l := by omega
      have hz' : z ∈ LinearMap.range ((W l).arrow.f n).hom := he ▸ hz
      have hz0 := hlz z hz'
      exact ⟨0,(map_zero _).trans hz0.symm⟩
    | succ j ih =>
      intro z hz hc
      obtain ⟨b,hb⟩ := lower_cycle W hm (l+(j+1)) n (hg _) z (by simpa using hz) hc
      have he : l+((j:ℤ)+1)-1 = l+j := by omega
      rw [he] at hb
      have hcr : C.d n (n+1) (z - C.d (n-1) n b) = 0 := by
        rw [map_sub,hc,d_squared,sub_self]
      obtain ⟨c,hc⟩ := ih _ hb hcr
      refine ⟨b+c,?_⟩
      rw [map_add,hc]
      abel
  apply (exactAt_iff_preimages n).2
  intro z hc
  obtain ⟨a,ha⟩ := hu
  letI := ha
  obtain ⟨x,hx⟩ := (asIso ((W a).arrow.f n)).toLinearEquiv.surjective z
  have hz : z ∈ LinearMap.range ((W a).arrow.f n).hom := ⟨x,hx⟩
  by_cases h : a ≤ l
  · have hz0 := hlz z (range_mono W hm h n hz)
    exact ⟨0,(map_zero _).trans hz0.symm⟩
  · let j := (a-l).toNat
    have he : l+(j:ℤ) = a := by dsimp [j]; omega
    apply hind j z
    · rw [he]
      exact hz
    · exact hc

end CodexAIGC.FiniteFilteredAcyclic
