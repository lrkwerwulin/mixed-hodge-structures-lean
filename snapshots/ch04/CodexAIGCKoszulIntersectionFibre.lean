import CodexAIGCKoszulIntersectionPresheaf
import CodexAIGCKoszulIntersectionClosed

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulIntersectionPresheaf

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold}

abbrev Fibre (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :=
  {I : IntersectionIndex D q // x ∈ intersectionSet D I.val}

def fibrePoint (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) (I : Fibre D q x) :
    multipleIntersectionSpace D q :=
  ⟨I.val, ⟨x, I.property⟩⟩

private def evalSection (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space)
    (U : Opens X.space) (hx : x ∈ U) :
    LocallyConstant (preimage D q U) ℚ →ₗ[ℚ] (Fibre D q x → ℚ) :=
  LinearMap.pi fun I => LocallyConstant.evalₗ ℚ (⟨fibrePoint D q x I, hx⟩ : preimage D q U)

private def evalCocone (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    Cocone ((OpenNhds.inclusion x).op ⋙ sections D q) where
  pt := ModuleCat.of ℚ (Fibre D q x → ℚ)
  ι :=
    { app := fun U => ModuleCat.ofHom (evalSection D q x U.unop.val U.unop.property)
      naturality := by
        intro U V j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        funext I
        rfl }

/-- Evaluate a stalk of the pushed-forward constant sheaf on every branch
of the actual finite fibre. -/
def evalStalk (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    (sections D q).stalk x ⟶ ModuleCat.of ℚ (Fibre D q x → ℚ) :=
  colimit.desc _ (evalCocone D q x)

theorem evalStalk_germ (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space)
    (U : Opens X.space) (hx : x ∈ U) (s : LocallyConstant (preimage D q U) ℚ)
    (I : Fibre D q x) :
    evalStalk D q x ((sections D q).germ U x hx s) I = s ⟨fibrePoint D q x I, hx⟩ := by
  exact congrFun (ConcreteCategory.congr_hom (colimit.ι_desc (evalCocone D q x) (op ⟨U,hx⟩)) s) I

private def extendFibre (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space)
    (c : Fibre D q x → ℚ) : LocallyConstant (multipleIntersectionSpace D q) ℚ := by
  classical
  let f : multipleIntersectionSpace D q → ℚ :=
    fun y => if h : x ∈ intersectionSet D y.1.val then c ⟨y.1, h⟩ else 0
  letI : TopologicalSpace ℚ := ⊥
  letI : DiscreteTopology ℚ := ⟨rfl⟩
  refine ⟨f, (IsLocallyConstant.iff_continuous f).mpr ?_⟩
  apply continuous_sigma
  intro I
  change Continuous (fun _ : intersectionSpace D I.val =>
    if h : x ∈ intersectionSet D I.val then c ⟨I, h⟩ else 0)
  exact continuous_const

private theorem extendFibre_value (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space)
    (c : Fibre D q x → ℚ) (I : Fibre D q x) :
    extendFibre D q x c (fibrePoint D q x I) = c I := by
  classical
  simp [extendFibre, fibrePoint, I.property]

set_option maxHeartbeats 850000 in
theorem evalStalk_bijective (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    Function.Bijective (evalStalk D q x) := by
  let F := sections D q
  let e := evalStalk D q x
  constructor
  · have hzero (z : F.stalk x) (hz : e z = 0) : z = 0 := by
      obtain ⟨U, hx, a, rfl⟩ := F.exists_germ_eq z
      let s : LocallyConstant (preimage D q U) ℚ := a
      have hs (z : multipleIntersectionSpace D q) (h : multipleIntersectionMap D q z = x) :
          s ⟨z, by change multipleIntersectionMap D q z ∈ U; rw [h]; exact hx⟩ = 0 := by
        obtain ⟨I, y, hy⟩ := z
        change y = x at h
        subst y
        have h₀ := congrFun hz (⟨I, hy⟩ : Fibre D q x)
        rw [evalStalk_germ D q x U hx s] at h₀
        exact h₀
      obtain ⟨V, hVU, hxV, hV⟩ := KoszulIntersectionClosed.shrink
        (multipleIntersectionMap D q) (KoszulIntersectionClosed.closedMap D q) U x hx s hs
      have hzV : F.map (homOfLE hVU).op a = 0 := by
        change LocallyConstant.comapₗ ℚ
          (⟨fun z : preimage D q V => ⟨z.val, hVU z.property⟩,
            Continuous.subtype_mk continuous_subtype_val _⟩ : C(preimage D q V, preimage D q U)) s = 0
        exact LocallyConstant.ext hV
      rw [← F.germ_res_apply (homOfLE hVU) x hxV a, hzV, map_zero]
    intro z w hzw
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hzw, sub_self]
  · intro c
    let U : Opens X.space := ⊤
    have hx : x ∈ U := by simp [U]
    let s : LocallyConstant (preimage D q U) ℚ :=
      (extendFibre D q x c).comap ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨F.germ U x hx s, ?_⟩
    funext I
    exact (evalStalk_germ D q x U hx s I).trans (extendFibre_value D q x c I)

def stalkIso (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    (sections D q).stalk x ≅ ModuleCat.of ℚ (Fibre D q x → ℚ) := by
  haveI : IsIso (evalStalk D q x) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (evalStalk_bijective D q x)
  exact asIso (evalStalk D q x)

#print axioms evalStalk_germ
#print axioms stalkIso

end CodexAIGC.KoszulIntersectionPresheaf

