import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.CoordinateBlockSplit
abbrev E (n : ℕ) := Fin n → ℂ
variable (k m : ℕ)

def first : E (k+m) →L[ℂ] E k :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (Fin.castAdd m j))

def last : E (k+m) →L[ℂ] E m :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (Fin.natAdd k j))

def join : E k × E m →L[ℂ] E (k+m) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun j : Fin k => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (E k) (E m)))
    (fun j : Fin m => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ (E k) (E m))))

theorem first_apply (z : E (k+m)) (j : Fin k) : first k m z j = z (Fin.castAdd m j) := rfl

theorem last_apply (z : E (k+m)) (j : Fin m) : last k m z j = z (Fin.natAdd k j) := rfl

theorem join_left (u : E k × E m) (j : Fin k) : join k m u (Fin.castAdd m j) = u.1 j := by
  simp only [join,ContinuousLinearMap.pi_apply,Fin.addCases_left,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rfl

theorem join_right (u : E k × E m) (j : Fin m) : join k m u (Fin.natAdd k j) = u.2 j := by
  simp only [join,ContinuousLinearMap.pi_apply,Fin.addCases_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rfl

theorem join_split (z : E (k+m)) : join k m (first k m z,last k m z) = z := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [join_left]
    rfl
  · intro i
    rw [join_right]
    rfl

theorem split_join (u : E k × E m) : (first k m (join k m u),last k m (join k m u)) = u := by
  apply Prod.ext
  · funext j
    change first k m (join k m u) j = u.1 j
    rw [first_apply,join_left]
  · funext j
    change last k m (join k m u) j = u.2 j
    rw [last_apply,join_right]

def equiv : E (k+m) ≃L[ℂ] E k × E m where
  toFun z := (first k m z,last k m z)
  invFun := join k m
  left_inv := join_split k m
  right_inv := split_join k m
  map_add' u v := by simp only [map_add,Prod.mk_add_mk]
  map_smul' r u := by simp only [map_smul,Prod.smul_mk,RingHom.id_apply]
  continuous_toFun := (first k m).continuous.prodMk (last k m).continuous
  continuous_invFun := (join k m).continuous

theorem equiv_apply (z : E (k+m)) : equiv k m z = (first k m z,last k m z) := rfl

theorem equiv_symm_apply (u : E k × E m) : (equiv k m).symm u = join k m u := rfl

end CodexAIGC.CoordinateBlockSplit
