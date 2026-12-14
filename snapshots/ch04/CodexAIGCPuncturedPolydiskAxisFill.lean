import CodexAIGCCoordinateSplitDomain

noncomputable section
set_option autoImplicit false

open Metric Set

namespace CodexAIGC.PuncturedPolydiskAxisFill

open CoordinateDivisionCoefficients (E)
open PuncturedDiscDescent RegularEulerPrimitive

variable {d : ℕ} (A : Fin (d+1) → Set ℂ) (r : ℝ)

private def axes (S : Finset (Fin (d+1))) (j : Fin (d+1)) : Set ℂ :=
  if j ∈ S then puncturedDisc r else A j

/-- The actual coordinate product, with punctures in the listed factors. -/
def domain (S : Finset (Fin (d+1))) : Set (E (d+1)) :=
  univ.pi (axes A r S)

def parameters (i : Fin (d+1)) (S : Finset (Fin (d+1))) : Set (E d) :=
  univ.pi (axes A r S ∘ i.succAbove)

private theorem axes_open (hA : ∀ j, IsOpen (A j)) (S : Finset (Fin (d+1))) (j : Fin (d+1)) :
    IsOpen (axes A r S j) := by
  by_cases hj : j ∈ S
  · rw [axes, if_pos hj]
    change IsOpen ({0}ᶜ ∩ {z : ℂ | ‖z‖ < r})
    exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)
  · rw [axes, if_neg hj]
    exact hA j

theorem isOpen_domain (hA : ∀ j, IsOpen (A j)) (S : Finset (Fin (d+1))) :
    IsOpen (domain A r S) :=
  isOpen_set_pi finite_univ (fun j _ => axes_open A r hA S j)

theorem isOpen_parameters (hA : ∀ j, IsOpen (A j)) (i : Fin (d+1)) (S : Finset (Fin (d+1))) :
    IsOpen (parameters A r i S) :=
  isOpen_set_pi finite_univ (fun j _ => axes_open A r hA S (i.succAbove j))

private theorem axes_inclusion {S T : Finset (Fin (d+1))} (hST : T ⊆ S)
    (hA : ∀ j ∈ S, A j = ball (0 : ℂ) r) (j : Fin (d+1)) :
    axes A r S j ⊆ axes A r T j := by
  by_cases hT : j ∈ T
  · simp only [axes,if_pos hT,if_pos (hST hT),Subset.rfl]
  · by_cases hS : j ∈ S
    · rw [axes,if_pos hS,axes,if_neg hT,hA j hS]
      exact fun _ hz => by simpa only [mem_ball, dist_zero_right] using hz.2
    · simp only [axes,if_neg hT,if_neg hS,Subset.rfl]

theorem domain_subset {S T : Finset (Fin (d+1))} (hST : T ⊆ S)
    (hA : ∀ j ∈ S, A j = ball (0 : ℂ) r) :
    domain A r S ⊆ domain A r T :=
  fun _ hz j hj => axes_inclusion A r hST hA j (hz j hj)

theorem parameters_subset (i : Fin (d+1)) {S T : Finset (Fin (d+1))} (hST : T ⊆ S)
    (hA : ∀ j ∈ S, A j = ball (0 : ℂ) r) :
    parameters A r i S ⊆ parameters A r i T :=
  fun _ hz j hj => axes_inclusion A r hST hA (i.succAbove j) (hz j hj)

theorem nonzero (S : Finset (Fin (d+1))) {z : E (d+1)} (hz : z ∈ domain A r S)
    {i : Fin (d+1)} (hi : i ∈ S) : z i ≠ 0 := by
  have h : z i ∈ axes A r S i := hz i (mem_univ i)
  rw [axes, if_pos hi] at h
  exact h.1

private theorem mem_image (i : Fin (d+1)) (W : Set (E (d+1))) (z : E (d+1)) :
    z ∈ W ↔ split i z ∈ split i '' W := by
  constructor
  · exact fun hz => mem_image_of_mem _ hz
  · rintro ⟨w,hw,he⟩
    rwa [← (split i).injective he]

theorem mem_split_punctured (i : Fin (d+1)) (S : Finset (Fin (d+1))) (hi : i ∈ S)
    (z : E (d+1)) :
    z ∈ domain A r S ↔ split i z ∈ parameters A r i S ×ˢ puncturedDisc r := by
  rw [mem_image i (domain A r S) z]
  change split i z ∈ split i '' univ.pi (axes A r S) ↔ _
  have hAt : axes A r S i = puncturedDisc r := if_pos hi
  rw [CoordinateSplitDomain.image_pi, hAt] <;> rfl

theorem mem_split_filled (i : Fin (d+1)) (S : Finset (Fin (d+1)))
    (hAi : A i = ball (0 : ℂ) r) (z : E (d+1)) :
    z ∈ domain A r (S.erase i) ↔ split i z ∈ parameters A r i S ×ˢ ball (0 : ℂ) r := by
  have he : axes A r (S.erase i) ∘ i.succAbove = axes A r S ∘ i.succAbove := by
    funext j
    let k := i.succAbove j
    have hn : k ≠ i := Fin.succAbove_ne i j
    have he : k ∈ S.erase i ↔ k ∈ S := by
      rw [Finset.mem_erase]
      exact ⟨And.right,fun h => ⟨hn,h⟩⟩
    change axes A r (S.erase i) k = axes A r S k
    by_cases hk : k ∈ S
    · simp only [axes,if_pos hk,if_pos (he.2 hk)]
    · simp only [axes,if_neg hk,if_neg (fun h => hk (he.1 h))]
  have hAt : axes A r (S.erase i) i = ball (0 : ℂ) r := by
    rw [axes,if_neg (Finset.notMem_erase _ _),hAi]
  rw [mem_image i (domain A r (S.erase i)) z]
  change split i z ∈ split i '' univ.pi (axes A r (S.erase i)) ↔ _
  rw [CoordinateSplitDomain.image_pi, he, hAt] <;> rfl

theorem domain_empty : domain A r ∅ = univ.pi A := by
  have h : axes A r (∅ : Finset (Fin (d+1))) = A :=
    funext (fun j => if_neg (Finset.notMem_empty j))
  unfold domain
  rw [h]

#print axioms mem_split_punctured
#print axioms mem_split_filled
#print axioms parameters_subset

end CodexAIGC.PuncturedPolydiskAxisFill
