import CodexAIGCPureTensorPowerFiltration
import CodexAIGCPureSubquotients
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Actual rational symmetric and exterior powers, starting with their quotient presentations. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open Complexification
namespace RationalSymmetricPower
variable {V N : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]

/-- Actual descent of a permutation-invariant linear map through mathlib's symmetric quotient. -/
def lift (n : ℕ) (f : TensorPower ℚ n V →ₗ[ℚ] N)
    (hf : ∀ (e : Equiv.Perm (Fin n)) (v : Fin n → V),
      f (PiTensorProduct.tprod ℚ v) = f (PiTensorProduct.tprod ℚ (fun i => v (e i)))) :
    SymmetricPower ℚ (Fin n) V →ₗ[ℚ] N := by
  let F : SymmetricPower ℚ (Fin n) V →+ N := AddCon.lift
    (addConGen (SymmetricPower.Rel ℚ (Fin n) V)) f.toAddMonoidHom (by
      intro x y h
      induction h with
      | of x y h =>
        cases h with
        | perm e v => exact hf e v
      | refl => rfl
      | symm h ih => exact ih.symm
      | trans hxy hyz ihxy ihyz => exact ihxy.trans ihyz
      | add hxy hzw ihxy ihzw =>
        apply (AddCon.ker_rel _).2
        simpa only [map_add] using congrArg₂ (·+·) ihxy ihzw)
  exact {
    toFun := F
    map_add' := F.map_add
    map_smul' := by
      intro r x
      refine AddCon.induction_on x ?_
      intro v
      change f (r • v) = r • f v
      exact f.map_smul r v }

@[simp] theorem lift_mk (n : ℕ) (f : TensorPower ℚ n V →ₗ[ℚ] N) (hf) (v : TensorPower ℚ n V) :
    lift n f hf (SymmetricPower.mk ℚ (Fin n) V v) = f v := rfl

/-- Actual rational permutation relation space. -/
def relations (n : ℕ) : Submodule ℚ (TensorPower ℚ n V) :=
  ⨆ e : Equiv.Perm (Fin n), LinearMap.range
    ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap - LinearMap.id)

@[simp] theorem mk_comp_reindex (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (SymmetricPower.mk ℚ (Fin n) V).comp
      (PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap =
      SymmetricPower.mk ℚ (Fin n) V := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,PiTensorProduct.reindex_tprod]
  change SymmetricPower.tprod ℚ (fun i => v (e.symm i)) = SymmetricPower.tprod ℚ v
  exact SymmetricPower.tprod_equiv e.symm v

theorem relations_le_kernel (n : ℕ) :
    relations (V := V) n ≤ LinearMap.ker (SymmetricPower.mk ℚ (Fin n) V) := by
  refine iSup_le fun e => ?_
  rintro y ⟨x,rfl⟩
  change SymmetricPower.mk ℚ (Fin n) V
    ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e) x - x)=0
  rw [map_sub]
  have h := LinearMap.congr_fun (mk_comp_reindex (V := V) n e) x
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,sub_eq_zero] using h

private theorem quotient_permutation_invariant (n : ℕ) :
    ∀ (e : Equiv.Perm (Fin n)) (v : Fin n → V),
      (relations (V := V) n).mkQ (PiTensorProduct.tprod ℚ v) =
        (relations (V := V) n).mkQ (PiTensorProduct.tprod ℚ (fun i => v (e i))) := by
  intro e v
  have hmem : (PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e.symm)
      (PiTensorProduct.tprod ℚ v) - PiTensorProduct.tprod ℚ v ∈ relations (V := V) n :=
    (le_iSup (fun e : Equiv.Perm (Fin n) => LinearMap.range
      ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap - LinearMap.id)) e.symm)
      ⟨PiTensorProduct.tprod ℚ v,rfl⟩
  have hzero := (Submodule.Quotient.mk_eq_zero (p := relations (V := V) n)).mpr hmem
  change (relations (V := V) n).mkQ
    ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e.symm)
      (PiTensorProduct.tprod ℚ v) - PiTensorProduct.tprod ℚ v)=0 at hzero
  rw [map_sub,PiTensorProduct.reindex_tprod] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- The actual mathlib symmetric quotient kills exactly the span of permutation differences. -/
theorem kernel_mk (n : ℕ) :
    LinearMap.ker (SymmetricPower.mk ℚ (Fin n) V) = relations (V := V) n := by
  apply le_antisymm
  · intro x hx
    let q := (relations (V := V) n).mkQ
    let g := lift n q (quotient_permutation_invariant (V := V) n)
    have he : g (SymmetricPower.mk ℚ (Fin n) V x)=q x := lift_mk n q _ x
    have hx0 : SymmetricPower.mk ℚ (Fin n) V x=0 := hx
    have hqx : q x=0 := by rw [← he,hx0,map_zero]
    exact (Submodule.Quotient.mk_eq_zero (p := relations (V := V) n)).mp hqx
  · exact relations_le_kernel n

end RationalSymmetricPower
section ScalarExtensionSup
variable {M ι : Type*} [AddCommGroup M] [Module ℚ M]

/-- Extension of scalars preserves arbitrary sums of genuine rational subspaces. -/
theorem rationalSubmodule_baseChange_iSup (P : ι → Submodule ℚ M) :
    (⨆ i,P i).baseChange ℂ = ⨆ i,(P i).baseChange ℂ := by
  let S : Submodule ℂ (Carrier M) := ⨆ i,(P i).baseChange ℂ
  apply le_antisymm
  · rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro x ⟨y,hy,rfl⟩
    have hinc : (⨆ i,P i) ≤ (S.restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ M 1) := by
      refine iSup_le fun i => ?_
      intro z hz
      exact (le_iSup (fun i => (P i).baseChange ℂ) i)
        (Submodule.tmul_mem_baseChange_of_mem (p := P i) (A := ℂ) 1 hz)
    exact hinc hy
  · refine iSup_le fun i => ?_
    exact Submodule.baseChange_mono ℂ (le_iSup P i)

end ScalarExtensionSup

namespace PureHodgeMorphism
variable {A B : Type*} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
  [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B] {k : ℤ}
  {H : PureHodgeStructure A k} {G : PureHodgeStructure B k}

/-- The genuine image of a pure morphism splits across every opposed pair. -/
theorem range_split_opposed (f : PureHodgeMorphism H G) (p : ℤ) :
    LinearMap.range (f.linear.baseChange ℂ) =
      (LinearMap.range (f.linear.baseChange ℂ) ⊓ G.hodge.step p) ⊔
      (LinearMap.range (f.linear.baseChange ℂ) ⊓ conjSubmodule (G.hodge.step (k-p+1))) := by
  have h := f.image.opposed p
  change IsCompl ((G.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ))
    (conjSubmodule ((G.hodge.step (k-p+1)).comap
      ((LinearMap.range f.linear).subtype.baseChange ℂ))) at h
  rw [conjSubmodule_comap_baseChange] at h
  have hs := congrArg (fun P => P.map ((LinearMap.range f.linear).subtype.baseChange ℂ)) h.sup_eq_top
  rw [Submodule.map_sup,Submodule.map_comap_eq,Submodule.map_comap_eq,
    Submodule.map_top,rational_range_embedding_range] at hs
  exact hs.symm

end PureHodgeMorphism

namespace PureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {k : ℤ}

def tensorPowerPermutationDifference (H : PureHodgeStructure V k) (n : ℕ)
    (e : Equiv.Perm (Fin n)) : PureHodgeMorphism (H.tensorPower n) (H.tensorPower n) where
  linear := (PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap - LinearMap.id
  preserves := by
    intro p
    rintro y ⟨x,hx,rfl⟩
    rw [LinearMap.baseChange_sub,LinearMap.sub_apply,LinearMap.baseChange_id,LinearMap.id_apply]
    exact Submodule.sub_mem _ ((H.tensorPowerPermutation n e).preserves_step p hx) hx

end PureHodgeStructure
section SplitSup
variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Sums of subspaces split by a fixed complementary pair are split by that pair. -/
theorem iSup_split_of_each (A : ι → Submodule K M) (P Q : Submodule K M)
    (h : ∀ i,A i=(A i⊓P)⊔(A i⊓Q)) :
    (⨆ i,A i)=((⨆ i,A i)⊓P)⊔((⨆ i,A i)⊓Q) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [h i]
    exact sup_le (inf_le_inf (le_iSup A i) le_rfl |>.trans le_sup_left)
      (inf_le_inf (le_iSup A i) le_rfl |>.trans le_sup_right)
  · exact sup_le inf_le_left inf_le_left

end SplitSup

namespace RationalSymmetricPower
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

instance finiteDimensional (n : ℕ) : FiniteDimensional ℚ (SymmetricPower ℚ (Fin n) V) :=
  FiniteDimensional.of_surjective (SymmetricPower.mk ℚ (Fin n) V)
    (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℚ (Fin n) V))

omit [FiniteDimensional ℚ V] in
/-- Exact scalar extension identifies the actual complex symmetric quotient kernel. -/
theorem complex_kernel_mk (n : ℕ) :
    LinearMap.ker ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ) =
      ⨆ e : Equiv.Perm (Fin n),LinearMap.range
        (((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) e).toLinearMap-LinearMap.id).baseChange ℂ) := by
  rw [← rational_kernel_embedding_range]
  change (LinearMap.ker (SymmetricPower.mk ℚ (Fin n) V)).baseChange ℂ = _
  rw [kernel_mk,relations,rationalSubmodule_baseChange_iSup]
  apply iSup_congr
  intro e
  exact rational_range_embedding_range _

end RationalSymmetricPower

namespace PureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {k : ℤ}

private theorem symmetric_kernel_split (H : PureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    LinearMap.ker ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ) =
      (LinearMap.ker ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ)⊓(H.tensorPower n).hodge.step p)⊔
      (LinearMap.ker ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ)⊓
        conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1))) := by
  rw [RationalSymmetricPower.complex_kernel_mk]
  apply iSup_split_of_each
  intro e
  exact (H.tensorPowerPermutationDifference n e).range_split_opposed p

/-- The actual rational symmetric power, with quotient-image filtration and derived opposedness. -/
def symmetricPower (H : PureHodgeStructure V k) (n : ℕ) :
    PureHodgeStructure (SymmetricPower ℚ (Fin n) V) ((n:ℤ)*k) where
  hodge := (H.tensorPower n).hodge.map ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ)
    (LinearMap.lTensor_surjective ℂ (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℚ (Fin n) V)))
  opposed := by
    intro p
    change IsCompl (((H.tensorPower n).hodge.step p).map _)
      (conjSubmodule (((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)).map _))
    rw [conjSubmodule_map]
    have hq : Function.Surjective ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ) := by
      simpa only [LinearMap.baseChange_eq_ltensor] using
        (LinearMap.lTensor_surjective ℂ (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℚ (Fin n) V)))
    exact quotient_map_isCompl ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ) hq
      ((H.tensorPower n).hodge.step p)
      (conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)))
      ((H.tensorPower n).opposed p) (H.symmetric_kernel_split n p)

@[simp] theorem symmetricPower_hodge_step (H : PureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    (H.symmetricPower n).hodge.step p = ((H.tensorPower n).hodge.step p).map
      ((SymmetricPower.mk ℚ (Fin n) V).baseChange ℂ) := rfl

/-- The genuine quotient projection to the symmetric power is a pure Hodge morphism. -/
def symmetricPowerProjection (H : PureHodgeStructure V k) (n : ℕ) :
    PureHodgeMorphism (H.tensorPower n) (H.symmetricPower n) where
  linear := SymmetricPower.mk ℚ (Fin n) V
  preserves := by intro p;exact le_rfl

end PureHodgeStructure
namespace RationalExteriorPower
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The genuine tensor-to-exterior-power quotient projection. -/
def mk (n : ℕ) : TensorPower ℚ n V →ₗ[ℚ] (⋀[ℚ]^n V) :=
  PiTensorProduct.lift (exteriorPower.ιMulti ℚ n).toMultilinearMap

@[simp] theorem mk_tprod (n : ℕ) (v : Fin n → V) :
    mk n (PiTensorProduct.tprod ℚ v) = exteriorPower.ιMulti ℚ n v :=
  PiTensorProduct.lift.tprod _

theorem mk_surjective (n : ℕ) : Function.Surjective (mk (V := V) n) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← exteriorPower.ιMulti_span ℚ n V]
  apply Submodule.span_le.mpr
  rintro y ⟨v,rfl⟩
  exact ⟨PiTensorProduct.tprod ℚ v,mk_tprod n v⟩

abbrev SwapIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1≠ij.2}

/-- Genuine rational antisymmetry relation space. -/
def relations (n : ℕ) : Submodule ℚ (TensorPower ℚ n V) :=
  ⨆ ij : SwapIndex n,LinearMap.range
    ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
      LinearMap.id)

theorem mk_comp_swap_add (n : ℕ) (ij : SwapIndex n) :
    (mk (V := V) n).comp
      ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
        LinearMap.id) = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,LinearMap.add_apply,
    LinearMap.id_apply,map_add,LinearMap.zero_apply,LinearEquiv.coe_coe,PiTensorProduct.reindex_tprod,
    Equiv.symm_swap,mk_tprod]
  exact (exteriorPower.ιMulti ℚ n).map_swap_add v ij.property

theorem relations_le_kernel (n : ℕ) :
    relations (V := V) n ≤ LinearMap.ker (mk n) := by
  refine iSup_le fun ij => ?_
  rintro y ⟨x,rfl⟩
  exact LinearMap.congr_fun (mk_comp_swap_add (V := V) n ij) x

/-- The quotient by swap relations is genuinely alternating over the rational field. -/
def quotientAlternating (n : ℕ) : V [⋀^Fin n]→ₗ[ℚ] (TensorPower ℚ n V ⧸ relations (V := V) n) where
  toMultilinearMap := (relations (V := V) n).mkQ.compMultilinearMap (PiTensorProduct.tprod ℚ)
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    let ij : SwapIndex n := ⟨(i,j),hij⟩
    have hmem : (PiTensorProduct.reindex ℚ (fun _ : Fin n => V) (Equiv.swap i j))
        (PiTensorProduct.tprod ℚ v)+PiTensorProduct.tprod ℚ v ∈ relations n :=
      (le_iSup (fun ij : SwapIndex n => LinearMap.range
        ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
          LinearMap.id)) ij) ⟨PiTensorProduct.tprod ℚ v,rfl⟩
    have he : (fun a => v (Equiv.swap i j a))=v := by
      funext a
      by_cases hai : a=i
      · subst a
        simp [hv]
      · by_cases haj : a=j
        · subst a
          simp [hv]
        · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
    have hz := (Submodule.Quotient.mk_eq_zero (p := relations (V := V) n)).mpr hmem
    change (relations (V := V) n).mkQ
      ((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) (Equiv.swap i j))
        (PiTensorProduct.tprod ℚ v)+PiTensorProduct.tprod ℚ v)=0 at hz
    rw [map_add,PiTensorProduct.reindex_tprod,Equiv.symm_swap,he] at hz
    have hs : (2 : ℚ) • (relations (V := V) n).mkQ (PiTensorProduct.tprod ℚ v)=0 := by
      simpa only [two_smul] using hz
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

/-- The actual exterior quotient has precisely the rational antisymmetry relations as kernel. -/
theorem kernel_mk (n : ℕ) : LinearMap.ker (mk (V := V) n)=relations (V := V) n := by
  apply le_antisymm
  · intro x hx
    let g := exteriorPower.alternatingMapLinearEquiv (quotientAlternating (V := V) n)
    have hc : g.comp (mk n)=(relations (V := V) n).mkQ := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro v
      simp [g,quotientAlternating]
    have he := LinearMap.congr_fun hc x
    have hx0 : mk n x=0 := hx
    have hqx : (relations (V := V) n).mkQ x=0 := by
      rw [← he]
      simp [hx0]
    exact (Submodule.Quotient.mk_eq_zero (p := relations (V := V) n)).mp hqx
  · exact relations_le_kernel n

end RationalExteriorPower
namespace RationalExteriorPower
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

instance finiteDimensional (n : ℕ) : FiniteDimensional ℚ (⋀[ℚ]^n V) :=
  FiniteDimensional.of_surjective (mk n) (mk_surjective n)

omit [FiniteDimensional ℚ V] in
theorem complex_kernel_mk (n : ℕ) :
    LinearMap.ker ((mk (V := V) n).baseChange ℂ) =
      ⨆ ij : SwapIndex n,LinearMap.range
        (((PiTensorProduct.reindex ℚ (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
          LinearMap.id).baseChange ℂ) := by
  rw [← rational_kernel_embedding_range]
  change (LinearMap.ker (mk (V := V) n)).baseChange ℂ = _
  rw [kernel_mk,relations,rationalSubmodule_baseChange_iSup]
  apply iSup_congr
  intro ij
  exact rational_range_embedding_range _

end RationalExteriorPower

namespace PureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {k : ℤ}

/-- The genuine swap antisymmetry relation operator preserves the tensor-power pure structure. -/
def tensorPowerSwapRelation (H : PureHodgeStructure V k) (n : ℕ)
    (ij : RationalExteriorPower.SwapIndex n) : PureHodgeMorphism (H.tensorPower n) (H.tensorPower n) where
  linear := (PiTensorProduct.reindex ℚ (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
    LinearMap.id
  preserves := by
    intro p
    rintro y ⟨x,hx,rfl⟩
    rw [LinearMap.baseChange_add,LinearMap.add_apply,LinearMap.baseChange_id,LinearMap.id_apply]
    exact Submodule.add_mem _
      ((H.tensorPowerPermutation n (Equiv.swap ij.val.1 ij.val.2)).preserves_step p hx) hx

private theorem exterior_kernel_split (H : PureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    LinearMap.ker ((RationalExteriorPower.mk (V := V) n).baseChange ℂ) =
      (LinearMap.ker ((RationalExteriorPower.mk (V := V) n).baseChange ℂ)⊓(H.tensorPower n).hodge.step p)⊔
      (LinearMap.ker ((RationalExteriorPower.mk (V := V) n).baseChange ℂ)⊓
        conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1))) := by
  rw [RationalExteriorPower.complex_kernel_mk]
  apply iSup_split_of_each
  intro ij
  exact (H.tensorPowerSwapRelation n ij).range_split_opposed p

/-- The actual rational exterior power, with quotient-image Hodge filtration and derived opposedness. -/
def exteriorPower (H : PureHodgeStructure V k) (n : ℕ) :
    PureHodgeStructure (⋀[ℚ]^n V) ((n:ℤ)*k) where
  hodge := (H.tensorPower n).hodge.map ((RationalExteriorPower.mk (V := V) n).baseChange ℂ)
    (LinearMap.lTensor_surjective ℂ (RationalExteriorPower.mk_surjective n))
  opposed := by
    intro p
    change IsCompl (((H.tensorPower n).hodge.step p).map _)
      (conjSubmodule (((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)).map _))
    rw [conjSubmodule_map]
    have hq : Function.Surjective ((RationalExteriorPower.mk (V := V) n).baseChange ℂ) := by
      simpa only [LinearMap.baseChange_eq_ltensor] using
        (LinearMap.lTensor_surjective ℂ (RationalExteriorPower.mk_surjective (V := V) n))
    exact quotient_map_isCompl ((RationalExteriorPower.mk (V := V) n).baseChange ℂ) hq
      ((H.tensorPower n).hodge.step p)
      (conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)))
      ((H.tensorPower n).opposed p) (H.exterior_kernel_split n p)

@[simp] theorem exteriorPower_hodge_step (H : PureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    (H.exteriorPower n).hodge.step p = ((H.tensorPower n).hodge.step p).map
      ((RationalExteriorPower.mk (V := V) n).baseChange ℂ) := rfl

/-- The genuine tensor-to-exterior quotient projection is a pure Hodge morphism. -/
def exteriorPowerProjection (H : PureHodgeStructure V k) (n : ℕ) :
    PureHodgeMorphism (H.tensorPower n) (H.exteriorPower n) where
  linear := RationalExteriorPower.mk n
  preserves := by intro p;exact le_rfl

end PureHodgeStructure
end CodexAIGC.MixedHodge