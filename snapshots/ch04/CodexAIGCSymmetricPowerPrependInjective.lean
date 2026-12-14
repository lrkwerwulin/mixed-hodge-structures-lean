import CodexAIGCStacksSymmetricPowerFree
import CodexAIGCSymmetricPowerPrepend
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.SymmetricPowerPrependInjective
open StacksSymmetricPowerFree
open scoped TensorProduct

theorem content_cons {κ : Type*} {n : ℕ} (i : κ) (w : Fin n → κ) :
    contentOf (Fin.cons i w : Fin (n+1) → κ) = Sym.cons i (contentOf w) := by
  apply Sym.coe_injective
  rw [coe_contentOf,Sym.coe_cons,coe_contentOf,Fin.univ_val_map,Fin.univ_val_map,
    List.ofFn_cons]
  rfl

theorem map_monomial {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {κ : Type*} [LinearOrder κ] (b : Module.Basis κ R M) (n : ℕ) (i : κ) (s : Sym κ n) :
    SymmetricPowerPrepend.map n (b i) (symMonomial R b n s) =
      symMonomial R b (n+1) (Sym.cons i s) := by
  rw [symMonomial,SymmetricPowerPrepend.map_tprod]
  have h : (Fin.cons (b i) (fun j => b (Sym.sortedFn s j)) : Fin (n+1) → M) =
      fun j => b ((Fin.cons i (Sym.sortedFn s) : Fin (n+1) → κ) j) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [h,tprod_eq_symMonomial,content_cons,Sym.ofFn_sortedFn]

theorem of_basis {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {κ : Type*} [LinearOrder κ] (b : Module.Basis κ R M) (n : ℕ) (i : κ) :
    Function.Injective (SymmetricPowerPrepend.map (R := R) n (b i)) := by
  let B : Module.Basis (Sym κ n) R (SymmetricPower R (Fin n) M) :=
    .mk (symMonomial_linearIndependent R b n) (symMonomial_span_eq_top R b n)
  have he : SymmetricPowerPrepend.map n (b i) =
      B.constr R (fun s => symMonomial R b (n+1) (Sym.cons i s)) := by
    apply B.ext
    intro s
    rw [Module.Basis.constr_basis]
    rw [show B s = symMonomial R b n s from Module.Basis.mk_apply _ _ s]
    exact map_monomial b n i s
  rw [he]
  exact B.injective_constr_of_linearIndependent
    ((symMonomial_linearIndependent R b (n+1)).comp (Sym.cons i)
      (fun _ _ h => (Sym.cons_inj_right i _ _).mp h))

theorem of_ne_zero {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (n : ℕ) (x : M) (hx : x ≠ 0) :
    Function.Injective (SymmetricPowerPrepend.map (R := K) n x) := by
  have h : LinearIndepOn K id {x} := (linearIndepOn_singleton_iff K).mpr hx
  let κ := h.extend (Set.subset_univ {x})
  letI : LinearOrder κ := (exists_wellFoundedLT κ).choose
  let b : Module.Basis κ K M := Module.Basis.extend h
  let i : κ := ⟨x,Module.Basis.subset_extend h (Set.mem_singleton x)⟩
  have hi : b i = x := Module.Basis.extend_apply_self h i
  rw [← hi]
  exact of_basis b n i

theorem tensor_of_ne_zero {K : Type} [Field K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (n : ℕ) (x : M) (hx : x ≠ 0) :
    Function.Injective (TensorProduct.map (SymmetricPowerPrepend.map (R := K) n x)
      (LinearMap.id : N →ₗ[K] N)) := by
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (of_ne_zero n x hx)

end CodexAIGC.SymmetricPowerPrependInjective
