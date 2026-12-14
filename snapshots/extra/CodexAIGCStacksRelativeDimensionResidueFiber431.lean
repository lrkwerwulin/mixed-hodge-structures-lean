import CodexAIGCStacksRelativeDimensionLocalization431
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
SPDX-License-Identifier: Apache-2.0

Unfrozen source-only draft of the actual residue-fiber descent in fixed-c496
Stacks 00QE.  A finite evaluation of the original kappa(p)-fiber induces a
finite fiber over the contraction of the same original prime to R[Fin n].
All scalar structures and tensor cancellation maps are constructed explicitly.
Finiteness or quasi-finiteness of the target fiber is not a premise.

The core descent needs neither finite type nor a localization of S.  Finite
 type is used only for the later native Zariski-main-theorem consequences.
This does not yet combine the successive localizations into the final 00QE
map, and does not prove 0520 or 057K/057L. Native checks remain pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct

namespace CodexAIGC.Stacks.RelativeDimensionResidueFiber431

private theorem algebraTensorAlgEquiv_monomial_tmul
    (R κ : Type*) (n : ℕ) [CommRing R] [CommRing κ] [Algebra R κ]
    (d : Fin n →₀ ℕ) (r : R) (a : κ) :
    (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R κ)
      (a ⊗ₜ[R] (MvPolynomial.monomial d r))
      = MvPolynomial.monomial d ((Algebra.TensorProduct.lid R κ) (r ⊗ₜ[R] a)) := by
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.map_monomial,
    MvPolynomial.smul_monomial, Algebra.TensorProduct.lid_tmul]
  congr 1
  rw [smul_eq_mul, Algebra.smul_def, mul_comm]


/-- Base-change the original normalization through the actual residue fields.
The only finiteness premise concerns evaluation on kappa(p) tensor_R S. -/
theorem module_finite_residueField_fiber_of_finite_aeval
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : q.under R = p) (n : ℕ) (y : Fin n → S)
    (hyfin : (MvPolynomial.aeval
      (fun i => RelativeDimensionLocalization431.fiberMap R S p (y i)) :
        MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber S).Finite)
    (instB : Algebra (MvPolynomial (Fin n) R) S)
    (hinstB : algebraMap (MvPolynomial (Fin n) R) S = (MvPolynomial.aeval y).toRingHom) :
    Module.Finite (q.under (MvPolynomial (Fin n) R)).ResidueField
      ((q.under (MvPolynomial (Fin n) R)).Fiber S) := by
  classical
  have towerRBS : IsScalarTower R (MvPolynomial (Fin n) R) S := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    rw [hinstB]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_C]
  have hp1R : Ideal.comap (algebraMap R (MvPolynomial (Fin n) R))
      (q.under (MvPolynomial (Fin n) R)) = p := by
    rw [Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hqp
  set B := MvPolynomial (Fin n) R with hB
  set κ := p.ResidueField with hκ
  set p₁ := q.under B with hp₁
  set κ₁ := p₁.ResidueField with hκ₁
  set F := p.Fiber S with hF
  -- (2) κ = p.ResidueField → κ₁ algebra structure (from lying over)
  let algκκ₁ : Algebra κ κ₁ :=
    (Ideal.ResidueField.map p p₁ (algebraMap R B) hp1R.symm).toAlgebra
  -- scalar tower R → κ → κ₁
  have towerRκκ₁ : IsScalarTower R κ κ₁ := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    change algebraMap R κ₁ r = (Ideal.ResidueField.map p p₁ (algebraMap R B) hp1R.symm)
      (algebraMap R κ r)
    rw [Ideal.ResidueField.map_algebraMap p p₁ (algebraMap R B) hp1R.symm r,
      ← IsScalarTower.algebraMap_apply R B κ₁]
  -- The polynomial ring over κ.
  set κt := MvPolynomial (Fin n) κ with hκt
  -- (3) algebra structures for the base-change chain.
  let instBκt : Algebra B κt := MvPolynomial.algebraMvPolynomial
  have hBκt : (algebraMap B κt) = MvPolynomial.map (algebraMap R κ) := rfl
  have towerRBκt : IsScalarTower R B κt := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    rw [hBκt]
    change MvPolynomial.C (algebraMap R κ r) = MvPolynomial.map (algebraMap R κ) (algebraMap R B r)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  -- φ : κt → κ₁ as a κ-algebra map sending tᵢ ↦ (image of tᵢ in κ₁).
  let instκtκ₁ : Algebra κt κ₁ :=
    (MvPolynomial.aeval (R := κ) (fun i => algebraMap B κ₁ (MvPolynomial.X i))).toRingHom.toAlgebra
  have hκtκ₁map : (algebraMap κt κ₁)
      = (MvPolynomial.aeval (R := κ) (fun i => algebraMap B κ₁ (MvPolynomial.X i))).toRingHom := rfl
  -- scalar tower B → κt → κ₁
  have towerBκtκ₁ : IsScalarTower B κt κ₁ := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [hκtκ₁map, hBκt]
    apply MvPolynomial.ringHom_ext
    · intro r
      change (algebraMap B κ₁) (MvPolynomial.C r)
        = (MvPolynomial.aeval fun i => (algebraMap B κ₁) (MvPolynomial.X i))
          ((MvPolynomial.map (algebraMap R κ)) (MvPolynomial.C r))
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C,
        show (MvPolynomial.C r : B) = algebraMap R B r from rfl,
        ← IsScalarTower.algebraMap_apply R B κ₁ r, IsScalarTower.algebraMap_apply R κ κ₁ r]
    · intro i
      change (algebraMap B κ₁) (MvPolynomial.X i)
        = (MvPolynomial.aeval fun i => (algebraMap B κ₁) (MvPolynomial.X i))
          ((MvPolynomial.map (algebraMap R κ)) (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
  -- (4) κt acts on F = p.Fiber S via the normalization aeval; hyfin is
  -- finiteness over κt.
  let instκtF : Algebra κt F :=
    (MvPolynomial.aeval (fun i => RelativeDimensionLocalization431.fiberMap R S p (y i)) :
      κt →ₐ[κ] F).toRingHom.toAlgebra
  have hκtFmap : (algebraMap κt F)
      = (MvPolynomial.aeval (fun i => RelativeDimensionLocalization431.fiberMap R S p (y i)) :
        κt →ₐ[κ] F).toRingHom := rfl
  have hFin_κt : Module.Finite κt F := hyfin
  -- B-algebra equiv κt ≃ₐ[B] (κ ⊗_R B): upgrade algebraTensorAlgEquiv to B-linearity.
  let e0B : TensorProduct R B κ ≃ₐ[B] κt :=
    { ((Algebra.TensorProduct.comm R B κ).toRingEquiv.trans
        (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R κ).toRingEquiv) with
      commutes' := fun b => by
        change (((Algebra.TensorProduct.comm R B κ).toRingEquiv.trans
            (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R κ).toRingEquiv)).toRingHom.comp
            (algebraMap B (TensorProduct R B κ)) b = algebraMap B κt b
        revert b
        rw [← RingHom.ext_iff]
        apply MvPolynomial.ringHom_ext
        · intro r
          change (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R κ)
              ((Algebra.TensorProduct.comm R B κ)
                (algebraMap B (TensorProduct R B κ) (MvPolynomial.C r)))
            = algebraMap B κt (MvPolynomial.C r)
          rw [show algebraMap B (TensorProduct R B κ) (MvPolynomial.C r)
              = (MvPolynomial.C r) ⊗ₜ[R] (1:κ) from rfl,
            Algebra.TensorProduct.comm_tmul,
            show (MvPolynomial.C r : B) = MvPolynomial.monomial 0 r from rfl,
            algebraTensorAlgEquiv_monomial_tmul R κ n 0 r 1,
            hBκt, MvPolynomial.map_monomial]
          simp [Algebra.TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one]
        · intro i
          change (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R κ)
              ((Algebra.TensorProduct.comm R B κ)
                (algebraMap B (TensorProduct R B κ) (MvPolynomial.X i)))
            = algebraMap B κt (MvPolynomial.X i)
          rw [show algebraMap B (TensorProduct R B κ) (MvPolynomial.X i)
              = (MvPolynomial.X i) ⊗ₜ[R] (1:κ) from rfl,
            Algebra.TensorProduct.comm_tmul,
            show (MvPolynomial.X i : B) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
            algebraTensorAlgEquiv_monomial_tmul R κ n (Finsupp.single i 1) 1 1,
            hBκt, MvPolynomial.map_monomial, map_one,
            show MvPolynomial.monomial (Finsupp.single i 1) (1:κ) = MvPolynomial.X i from rfl]
          rw [Algebra.TensorProduct.lid_tmul, one_smul]
          rfl }
  -- the inner ring equiv TensorProduct B κt S ≃+* F.
  let e_inner : TensorProduct B κt S ≃+* F :=
    ((Algebra.TensorProduct.comm B κt S).toRingEquiv.trans
      ((Algebra.TensorProduct.congr
            (AlgEquiv.refl (R := B) (A₁ := S)) e0B.symm).toRingEquiv.trans
        ((Algebra.TensorProduct.cancelBaseChange R B B S κ).toRingEquiv.trans
          (Algebra.TensorProduct.comm R S κ).toRingEquiv)))
  -- inner coherence: e_inner intertwines the κt-algebra structure maps.
  have he0Bsymm_X : ∀ i : Fin n, e0B.symm (MvPolynomial.X i)
      = (MvPolynomial.X i : B) ⊗ₜ[R] (1:κ) := by
    intro i
    rw [AlgEquiv.symm_apply_eq]
    change MvPolynomial.X i
      = (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R κ)
          ((Algebra.TensorProduct.comm R B κ) ((MvPolynomial.X i : B) ⊗ₜ[R] (1:κ)))
    rw [Algebra.TensorProduct.comm_tmul,
      show ((MvPolynomial.X i : B)) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      algebraTensorAlgEquiv_monomial_tmul R κ n (Finsupp.single i 1) 1 1]
    rw [Algebra.TensorProduct.lid_tmul, one_smul]
    rfl
  have he0Bsymm_C : ∀ a : κ, e0B.symm (MvPolynomial.C a)
      = (1 : B) ⊗ₜ[R] a := by
    intro a
    rw [AlgEquiv.symm_apply_eq]
    change MvPolynomial.C a
      = (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R κ)
          ((Algebra.TensorProduct.comm R B κ) ((1 : B) ⊗ₜ[R] a))
    rw [Algebra.TensorProduct.comm_tmul,
      show ((1 : B)) = MvPolynomial.monomial (0 : Fin n →₀ ℕ) 1 from rfl,
      algebraTensorAlgEquiv_monomial_tmul R κ n (0 : Fin n →₀ ℕ) 1 a]
    rw [MvPolynomial.monomial_zero']
    congr 1
    rw [Algebra.TensorProduct.lid_tmul, one_smul]
  have key : ∀ c : κt, e_inner (algebraMap κt (TensorProduct B κt S) c)
      = algebraMap κt F c := by
    have hringhom : (e_inner.toRingHom.comp
        (algebraMap κt (TensorProduct B κt S))) = algebraMap κt F := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change e_inner
            (algebraMap κt (TensorProduct B κt S) (MvPolynomial.C a))
          = algebraMap κt F (MvPolynomial.C a)
        rw [show algebraMap κt (TensorProduct B κt S) (MvPolynomial.C a)
            = (MvPolynomial.C a) ⊗ₜ[B] (1 : S) from rfl]
        change (Algebra.TensorProduct.comm R S κ)
            ((Algebra.TensorProduct.cancelBaseChange R B B S κ)
              ((Algebra.TensorProduct.congr
                  (AlgEquiv.refl (R := B) (A₁ := S)) e0B.symm)
                ((Algebra.TensorProduct.comm B κt S)
                  ((MvPolynomial.C a) ⊗ₜ[B] (1 : S)))))
          = algebraMap κt F (MvPolynomial.C a)
        rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul]
        erw [he0Bsymm_C,
          Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul]
        rw [hκtFmap]
        change a ⊗ₜ[R] ((1:B) • (1:S))
          = (MvPolynomial.aeval fun i => RelativeDimensionLocalization431.fiberMap R S p (y i))
              (MvPolynomial.C a)
        rw [one_smul, MvPolynomial.aeval_C]
        change a ⊗ₜ[R] (1:S) = algebraMap κ F a
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      · intro i
        change e_inner
            (algebraMap κt (TensorProduct B κt S) (MvPolynomial.X i))
          = algebraMap κt F (MvPolynomial.X i)
        rw [show algebraMap κt (TensorProduct B κt S) (MvPolynomial.X i)
            = (MvPolynomial.X i) ⊗ₜ[B] (1 : S) from rfl]
        change (Algebra.TensorProduct.comm R S κ)
            ((Algebra.TensorProduct.cancelBaseChange R B B S κ)
              ((Algebra.TensorProduct.congr
                  (AlgEquiv.refl (R := B) (A₁ := S)) e0B.symm)
                ((Algebra.TensorProduct.comm B κt S)
                  ((MvPolynomial.X i) ⊗ₜ[B] (1 : S)))))
          = algebraMap κt F (MvPolynomial.X i)
        rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul]
        erw [he0Bsymm_X,
          Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul]
        rw [hκtFmap]
        change (1:κ) ⊗ₜ[R] ((MvPolynomial.X i : B) • (1:S))
          = (MvPolynomial.aeval fun i => RelativeDimensionLocalization431.fiberMap R S p (y i))
              (MvPolynomial.X i)
        rw [MvPolynomial.aeval_X]
        have hsmul : (MvPolynomial.X i : B) • (1:S) = y i := by
          rw [Algebra.smul_def, mul_one, hinstB]
          change (MvPolynomial.aeval y).toRingHom (MvPolynomial.X i) = y i
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        rw [hsmul]
        change (1:κ) ⊗ₜ[R] (y i) = RelativeDimensionLocalization431.fiberMap R S p (y i)
        rfl
    intro c
    exact congrFun (congrArg (fun f : κt →+* F => (f : κt → F)) hringhom) c
  have hcompat :
      (algebraMap κt (TensorProduct B κt S)).comp
        (RingEquiv.refl κt).toRingHom
      = e_inner.symm.toRingHom.comp (algebraMap κt F) := by
    apply RingHom.ext
    intro c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_refl,
      RingHom.id_apply]
    rw [← key c]
    exact (RingEquiv.symm_apply_apply e_inner _).symm
  -- assemble.
  have hfin1 : Module.Finite κt (TensorProduct B κt S) :=
    Module.Finite.of_equiv_equiv (RingEquiv.refl κt) e_inner.symm hcompat
  have := Module.Finite.base_change κt κ₁ (TensorProduct B κt S)
  refine Module.Finite.of_equiv_equiv (RingEquiv.refl κ₁)
    (Algebra.TensorProduct.cancelBaseChange B κt κ₁ κ₁ S).toRingEquiv ?_
  apply RingHom.ext
  intro x
  change (algebraMap κ₁ (TensorProduct B κ₁ S)) x
    = (Algebra.TensorProduct.cancelBaseChange B κt κ₁ κ₁ S)
      ((algebraMap κ₁ (TensorProduct κt κ₁ (TensorProduct B κt S))) x)
  change x ⊗ₜ[B] (1:S)
    = (Algebra.TensorProduct.cancelBaseChange B κt κ₁ κ₁ S)
      (x ⊗ₜ[κt] ((1:κt) ⊗ₜ[B] (1:S)))
  rw [Algebra.TensorProduct.cancelBaseChange_tmul]
  simp

/-- Finite actual residue fiber gives weak quasi-finiteness at the original q.
The fiber point is constructed from native preimageHomeomorphFiber. -/
theorem weaklyQuasiFiniteAt_of_finite_fiber
    (B S : Type*) [CommRing B] [CommRing S] [Algebra B S]
    (q : Ideal S) [q.IsPrime]
    (hfin : Module.Finite (q.under B).ResidueField ((q.under B).Fiber S)) :
    Algebra.WeaklyQuasiFiniteAt B q := by
  let p := q.under B
  let Q : PrimeSpectrum (p.Fiber S) :=
    (PrimeSpectrum.preimageHomeomorphFiber B S
      (PrimeSpectrum.comap (algebraMap B S) ⟨q, ‹_›⟩)) ⟨⟨q, ‹_›⟩, rfl⟩
  have hQ : Q.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom = q := by
    exact congrArg PrimeSpectrum.asIdeal (congrArg Subtype.val
      ((PrimeSpectrum.preimageHomeomorphFiber B S
        (PrimeSpectrum.comap (algebraMap B S) ⟨q, ‹_›⟩)).symm_apply_apply
          ⟨⟨q, ‹_›⟩, rfl⟩))
  letI : Module.Finite p.ResidueField (p.Fiber S) := hfin
  letI : Algebra.QuasiFiniteAt p.ResidueField Q.asIdeal :=
    Algebra.QuasiFinite.of_isLocalization Q.asIdeal.primeCompl
  exact Algebra.WeaklyQuasiFiniteAt.of_quasiFiniteAt_residueField p q Q.asIdeal hQ

/-- For a finite-type algebra, the same computed fiber also gives the native
QuasiFiniteAt property at the original prime; no such property is assumed. -/
theorem quasiFiniteAt_of_finite_fiber
    (B S : Type*) [CommRing B] [CommRing S] [Algebra B S] [Algebra.FiniteType B S]
    (q : Ideal S) [q.IsPrime]
    (hfin : Module.Finite (q.under B).ResidueField ((q.under B).Fiber S)) :
    Algebra.QuasiFiniteAt B q := by
  letI := weaklyQuasiFiniteAt_of_finite_fiber B S q hfin
  exact Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt q

/-- Actual native Zariski-main-theorem shrinking, after the computed finite
fiber. This is a localization of the same S outside the same original q. -/
theorem exists_quasiFinite_localization_of_finite_fiber
    (B S : Type*) [CommRing B] [CommRing S] [Algebra B S] [Algebra.FiniteType B S]
    (q : Ideal S) [q.IsPrime]
    (hfin : Module.Finite (q.under B).ResidueField ((q.under B).Fiber S)) :
    ∃ r : S, r ∉ q ∧ Algebra.QuasiFinite B (Localization.Away r) := by
  letI := weaklyQuasiFiniteAt_of_finite_fiber B S q hfin
  obtain ⟨S', hfg, r, hr, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := B) q
  refine ⟨(r : S), hr, ?_⟩
  letI : Module.Finite B S' := Module.Finite.iff_fg.mpr hfg
  letI : Algebra.QuasiFinite B S' := inferInstance
  letI : Algebra.QuasiFinite B (Localization.Away r) :=
    Algebra.QuasiFinite.of_isLocalization (Submonoid.powers r)
  let e := AlgEquiv.ofBijective (Localization.awayMapₐ S'.val r) hbij
  exact (Algebra.QuasiFinite.iff_of_algEquiv e).mp ‹_›

end CodexAIGC.Stacks.RelativeDimensionResidueFiber431

#print axioms CodexAIGC.Stacks.RelativeDimensionResidueFiber431.module_finite_residueField_fiber_of_finite_aeval
#print axioms CodexAIGC.Stacks.RelativeDimensionResidueFiber431.weaklyQuasiFiniteAt_of_finite_fiber
#print axioms CodexAIGC.Stacks.RelativeDimensionResidueFiber431.quasiFiniteAt_of_finite_fiber
#print axioms CodexAIGC.Stacks.RelativeDimensionResidueFiber431.exists_quasiFinite_localization_of_finite_fiber
