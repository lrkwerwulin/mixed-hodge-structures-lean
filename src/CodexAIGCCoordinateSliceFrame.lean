import CodexAIGCCoordinateBlockSplit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.CoordinateSliceFrame
open CoordinateBlockSplit

def castCoordinates {a b : ℕ} (h : a = b) : E a ≃L[ℂ] E b := by
  subst b
  exact ContinuousLinearEquiv.refl ℂ (E a)

theorem cast_apply {a b : ℕ} (h : a = b) (z : E a) (j : Fin b) :
    castCoordinates h z j = z (Fin.cast h.symm j) := by
  subst b
  rfl

theorem cast_symm_apply {a b : ℕ} (h : a = b) (z : E b) (j : Fin a) :
    (castCoordinates h).symm z j = z (Fin.cast h j) := by
  subst b
  rfl

def split {k n : ℕ} (h : k ≤ n) : E n ≃L[ℂ] E k × E (n-k) :=
  (castCoordinates (Nat.add_sub_of_le h)).symm.trans (CoordinateBlockSplit.equiv k (n-k))

theorem first_apply {k n : ℕ} (h : k ≤ n) (z : E n) (j : Fin k) :
    (split h z).1 j = z (Fin.castLE h j) := by
  change CoordinateBlockSplit.first k (n-k) ((castCoordinates (Nat.add_sub_of_le h)).symm z) j = _
  rw [CoordinateBlockSplit.first_apply,cast_symm_apply]
  rfl

def embed {k n : ℕ} (h : k ≤ n) : E (n-k) →L[ℂ] E n :=
  (split h).symm.toContinuousLinearMap.comp
    ((0 : E (n-k) →L[ℂ] E k).prod (ContinuousLinearMap.id ℂ (E (n-k))))

def project {k n : ℕ} (h : k ≤ n) : E n →L[ℂ] E (n-k) :=
  (ContinuousLinearMap.snd ℂ (E k) (E (n-k))).comp (split h).toContinuousLinearMap

theorem embed_apply {k n : ℕ} (h : k ≤ n) (z : E (n-k)) :
    embed h z = (split h).symm (0,z) := rfl

theorem project_apply {k n : ℕ} (h : k ≤ n) (z : E n) : project h z = (split h z).2 := rfl

theorem split_embed {k n : ℕ} (h : k ≤ n) (z : E (n-k)) : split h (embed h z) = (0,z) := by
  rw [embed_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem project_embed {k n : ℕ} (h : k ≤ n) (z : E (n-k)) : project h (embed h z) = z := by
  rw [project_apply,split_embed]

theorem embed_injective {k n : ℕ} (h : k ≤ n) : Function.Injective (embed h) :=
  (show Function.LeftInverse (project h) (embed h) from project_embed h).injective

theorem embed_project {k n : ℕ} (h : k ≤ n) (z : E n) (hz : (split h z).1 = 0) :
    embed h (project h z) = z := by
  rw [embed_apply,project_apply]
  have he : ((0 : E k),(split h z).2) = split h z := Prod.ext hz.symm rfl
  rw [he,ContinuousLinearEquiv.symm_apply_apply]

theorem first_zero_iff {k n : ℕ} (h : k ≤ n) (z : E n) :
    (split h z).1 = 0 ↔ ∀ j : Fin k, z (Fin.castLE h j) = 0 := by
  constructor
  · intro hz j
    have he := congrFun hz j
    simpa only [first_apply,Pi.zero_apply] using he
  · intro hz
    funext j
    rw [first_apply]
    exact hz j

end CodexAIGC.CoordinateSliceFrame
