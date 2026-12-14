import CodexAIGCHolomorphicOpenImmersionSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Topology

namespace CodexAIGC.HolomorphicOpenImmersionPullback
open MixedHodge.PetersSteenbrink.Ch04 HolomorphicOpenImmersionCoordinates

variable {A B : AnalyticManifold} (f : A.space ⟶ B.space)
  (ho : IsOpenEmbedding f.hom) (hf : IsHolomorphicImmersion A B f)
  (hd : A.dimension = B.dimension)

private theorem empty_sections {X : AnalyticManifold} {W : Opens X.space} (p : ℕ)
    (hW : ∀ x : X.space, x ∉ W) : Subsingleton (HolomorphicForm X W p) := by
  constructor
  intro a b
  apply Subtype.ext
  funext e z
  have hz : z ∉ chartDomain X W e := fun hz => hW _ (interior_subset hz.2)
  rw [a.property.1.1 e z hz, b.property.1.1 e z hz]

include ho hf hd in
theorem bijective (W : Opens B.space) (hW : (W : Set B.space) ⊆ Set.range f.hom) (p : ℕ) :
    Function.Bijective (HolomorphicPullbackForms.linear f hf.1 W p) := by
  classical
  by_cases hA : Nonempty A.space
  · letI : Nonempty A.space := hA
    constructor
    · intro a b hab
      apply Subtype.ext
      funext g z
      by_cases hz : z ∈ chartDomain B W g
      · let y := g.val.symm z
        let x := inverse f ho y
        let e := selectedAtlasChart A x
        have hy : y ∈ W := interior_subset hz.2
        have hx : f x = y := IsOpenEmbedding.toOpenPartialHomeomorph_right_inv f.hom ho (hW hy)
        have he : x ∈ e.val.source := HolomorphicPullbackForms.selected_source _
        have hg : f x ∈ g.val.source := by rw [hx]; exact g.val.map_target hz.1
        have hfg : g.val (f x) = z := by rw [hx]; exact g.val.right_inv hz.1
        have hfx : f x ∈ W := by rwa [hx]
        let F := fderiv ℂ (forwardCoordinate f e g) (e.val x)
        let G := fderiv ℂ (inverseCoordinate f ho e g) (g.val (f x))
        have hD (w : Coordinates B) : F (G w) = w :=
          congrArg (fun L : Coordinates B →L[ℂ] Coordinates B => L w)
            (derivative_right_inverse f ho hf hd e g x he hg)
        ext v
        let u := fun j => G (v j)
        have h1 := HolomorphicPullbackForms.linear_law f hf.1 W p a e g x hfx he hg u
        have h2 := HolomorphicPullbackForms.linear_law f hf.1 W p b e g x hfx he hg u
        have h := h1.symm.trans ((congrArg (fun c : HolomorphicForm A (Opens.comap f.hom W) p =>
          c.val e (e.val x) u) hab).trans h2)
        change a.val g (g.val (f x)) (fun j => F (G (v j))) =
          b.val g (g.val (f x)) (fun j => F (G (v j))) at h
        simpa only [hfg, hD] using h
      · rw [a.property.1.1 g z hz, b.property.1.1 g z hz]
    · intro a
      refine ⟨HolomorphicOpenImmersionSections.form f ho hf hd hW a, ?_⟩
      apply Subtype.ext
      funext e z
      by_cases hz : z ∈ chartDomain A (Opens.comap f.hom W) e
      · let x := e.val.symm z
        let g := selectedAtlasChart B (f x)
        have he : x ∈ e.val.source := e.val.map_target hz.1
        have hg : f x ∈ g.val.source := HolomorphicPullbackForms.selected_source _
        have hx : f x ∈ W := by
          have h : x ∈ (Opens.comap f.hom W : Set A.space) := interior_subset hz.2
          exact h
        have hx' : inverse f ho (f x) = x := IsOpenEmbedding.toOpenPartialHomeomorph_left_inv f.hom ho
        have hev : inverse f ho (f x) ∈ e.val.source := by rwa [hx']
        have hval := HolomorphicOpenImmersionSections.form_value f ho hf hd hW a g e (f x) hx hg hev
        ext v
        have h := HolomorphicPullbackForms.linear_law f hf.1 W p
          (HolomorphicOpenImmersionSections.form f ho hf hd hW a) e g x hx he hg v
        rw [hval] at h
        rw [← e.val.right_inv hz.1]
        rw [h]
        let F := fderiv ℂ (forwardCoordinate f e g) (e.val x)
        let G := fderiv ℂ (inverseCoordinate f ho e g) (g.val (f x))
        have hD (w : Coordinates A) : G (F w) = w :=
          congrArg (fun L : Coordinates A →L[ℂ] Coordinates A => L w)
            (derivative_left_inverse f ho hf hd e g x he hg)
        change a.val e (e.val (inverse f ho (g.val.symm (g.val (f x)))))
          (fun j => G (F (v j))) = a.val e (e.val x) v
        rw [g.val.left_inv hg, hx']
        simp only [hD]
      · exact ((HolomorphicPullbackForms.linear f hf.1 W p
          (HolomorphicOpenImmersionSections.form f ho hf hd hW a)).property.1.1 e z hz).trans
          (a.property.1.1 e z hz).symm
  · letI : Subsingleton (HolomorphicForm A (Opens.comap f.hom W) p) :=
      empty_sections p fun x _ => hA ⟨x⟩
    letI : Subsingleton (HolomorphicForm B W p) := empty_sections p
      (fun y hy => hA ⟨(hW hy).choose⟩)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0, Subsingleton.elim _ a⟩⟩

end CodexAIGC.HolomorphicOpenImmersionPullback
