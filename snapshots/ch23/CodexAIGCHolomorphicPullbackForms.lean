import CodexAIGCHolomorphicPullbackCoordinates
import CodexAIGCAnalyticRealAtlasCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.HolomorphicPullbackForms
open MixedHodge.PetersSteenbrink.Ch04 HolomorphicPullbackCoordinates
open AnalyticRealAtlas (selectedAtlasChart)
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
  {V : Opens Y.space} {p : ℕ}

theorem selected_source (y : Y.space) : y ∈ (selectedAtlasChart Y y).val.source :=
  (Classical.choose_spec (Y.covers y)).2

def raw (a : HolomorphicForm Y V p) (e : Chart X) (z : Coordinates X) : Alt X p :=
  if z ∈ chartDomain X (Opens.comap f.hom V) e then
    value f a e (selectedAtlasChart Y (f (e.val.symm z))) z else 0

include hf

theorem raw_eq (a : HolomorphicForm Y V p) (e : Chart X) (g : Chart Y) (z : Coordinates X)
    (hz : z ∈ chartDomain X (Opens.comap f.hom V) e)
    (hg : f (e.val.symm z) ∈ g.val.source) : raw f a e z = value f a e g z := by
  rw [raw,if_pos hz]
  have hxV : e.val.symm z ∈ (Opens.comap f.hom V : Set X.space) := interior_subset hz.2
  have hV : f (e.val.symm z) ∈ V := hxV
  exact target_change f hf a e _ g z hz.1 hV (selected_source _) hg

theorem compatible (a : HolomorphicForm Y V p) :
    FormCompatible X (Opens.comap f.hom V) p (raw f a) := by
  constructor
  · intro e z hz
    exact if_neg hz
  · intro e k x hx he hk v
    let g := selectedAtlasChart Y (f x)
    have hg : f x ∈ g.val.source := selected_source _
    have heV : e.val x ∈ chartDomain X (Opens.comap f.hom V) e := by
      refine ⟨e.val.map_source he,?_⟩
      change e.val.symm (e.val x) ∈ interior (Opens.comap f.hom V : Set X.space)
      rw [e.val.left_inv he]
      exact hx
    have hkV : k.val x ∈ chartDomain X (Opens.comap f.hom V) k := by
      refine ⟨k.val.map_source hk,?_⟩
      change k.val.symm (k.val x) ∈ interior (Opens.comap f.hom V : Set X.space)
      rw [k.val.left_inv hk]
      exact hx
    have hge : f (e.val.symm (e.val x)) ∈ g.val.source := by rw [e.val.left_inv he]; exact hg
    have hgk : f (k.val.symm (k.val x)) ∈ g.val.source := by rw [k.val.left_inv hk]; exact hg
    rw [raw_eq f hf a e g (e.val x) heV hge,raw_eq f hf a k g (k.val x) hkV hgk]
    change a.val g (g.val (f (e.val.symm (e.val x))))
      (fun i => fderiv ℂ (fun w => g.val (f (e.val.symm w))) (e.val x) (v i)) =
      a.val g (g.val (f (k.val.symm (k.val x))))
        (fun i => fderiv ℂ (fun w => g.val (f (k.val.symm w))) (k.val x)
          (fderiv ℂ (fun w => k.val (e.val.symm w)) (e.val x) (v i)))
    rw [e.val.left_inv he,k.val.left_inv hk]
    congr 1
    funext i
    exact congrArg (fun L : Coordinates X →L[ℂ] Coordinates Y => L (v i))
      (source_derivative f hf e k g x he hk hg)

theorem analytic (a : HolomorphicForm Y V p) (e : Chart X) (z : Coordinates X)
    (hz : z ∈ chartDomain X (Opens.comap f.hom V) e) : AnalyticAt ℂ (raw f a e) z := by
  let g := selectedAtlasChart Y (f (e.val.symm z))
  have hg : f (e.val.symm z) ∈ g.val.source := selected_source _
  have hxV : e.val.symm z ∈ (Opens.comap f.hom V : Set X.space) := interior_subset hz.2
  have hV : f (e.val.symm z) ∈ V := hxV
  let φ := fun w => g.val (f (e.val.symm w))
  have hφ : AnalyticAt ℂ φ z := hf e g z ⟨hz.1,hg⟩
  have hA : AnalyticAt ℂ (a.val g) (φ z) := by
    apply a.property.2
    refine ⟨g.val.map_source hg,?_⟩
    change g.val.symm (g.val (f (e.val.symm z))) ∈ interior (V : Set Y.space)
    rw [g.val.left_inv hg,V.isOpen.interior_eq]
    exact hV
  have hAφ : AnalyticAt ℂ (fun w => a.val g (φ w)) z :=
    AnalyticAt.comp (f := φ) (g := a.val g) hA hφ
  have hval : AnalyticAt ℂ (fun w => value f a e g w) z :=
    AnalyticAlternatingPullback.analyticAt p hAφ hφ.fderiv
  have heq : raw f a e =ᶠ[nhds z] (fun w => value f a e g w) := by
    have hdom : IsOpen (chartDomain X (Opens.comap f.hom V) e) :=
      e.val.isOpen_inter_preimage_symm isOpen_interior
    have hchart := e.val.isOpen_inter_preimage_symm (g.val.open_source.preimage f.hom.continuous)
    filter_upwards [hdom.mem_nhds hz,hchart.mem_nhds ⟨hz.1,hg⟩] with w hw hwg
    exact raw_eq f hf a e g w hw hwg.2
  exact hval.congr heq.symm

def form (a : HolomorphicForm Y V p) : HolomorphicForm X (Opens.comap f.hom V) p :=
  ⟨raw f a,compatible f hf a,fun e z hz => analytic f hf a e z hz⟩

def linear (V : Opens Y.space) (p : ℕ) :
    HolomorphicForm Y V p →ₗ[ℂ] HolomorphicForm X (Opens.comap f.hom V) p where
  toFun := form f hf
  map_add' a b := by
    apply Subtype.ext
    funext e z
    change raw f (a+b) e z = raw f a e z + raw f b e z
    by_cases hz : z ∈ chartDomain X (Opens.comap f.hom V) e
    · simp only [raw,if_pos hz]
      ext v
      rfl
    · simp only [raw,if_neg hz,add_zero]
  map_smul' r a := by
    apply Subtype.ext
    funext e z
    change raw f (r • a) e z = r • raw f a e z
    by_cases hz : z ∈ chartDomain X (Opens.comap f.hom V) e
    · simp only [raw,if_pos hz]
      ext v
      rfl
    · simp only [raw,if_neg hz]
      ext v
      exact (smul_zero r : r • (0 : ℂ) = 0).symm

omit hf in
def law (V : Opens Y.space) (p : ℕ)
    (L : HolomorphicForm Y V p →ₗ[ℂ] HolomorphicForm X (Opens.comap f.hom V) p) : Prop :=
  ∀ a (e : Chart X) (g : Chart Y) (x : X.space),
    f x ∈ V → x ∈ e.val.source → f x ∈ g.val.source →
    ∀ v : Fin p → Coordinates X,
      (L a).val e (e.val x) v = a.val g (g.val (f x))
        (fun j => fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val x) (v j))

theorem linear_law (V : Opens Y.space) (p : ℕ) : law f V p (linear f hf V p) := by
  intro a e g x hV he hg v
  have hx : x ∈ interior (Opens.comap f.hom V : Set X.space) := by
    rw [(Opens.comap f.hom V).isOpen.interior_eq]
    exact hV
  have hz : e.val x ∈ chartDomain X (Opens.comap f.hom V) e := by
    refine ⟨e.val.map_source he,?_⟩
    change e.val.symm (e.val x) ∈ interior (Opens.comap f.hom V : Set X.space)
    rw [e.val.left_inv he]
    exact hx
  have hge : f (e.val.symm (e.val x)) ∈ g.val.source := by rw [e.val.left_inv he]; exact hg
  change raw f a e (e.val x) v = _
  rw [raw_eq f hf a e g (e.val x) hz hge]
  change a.val g (g.val (f (e.val.symm (e.val x))))
    (fun j => fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val x) (v j)) = _
  rw [e.val.left_inv he]

theorem exists_map (V : Opens Y.space) (p : ℕ) :
    ∃! L : HolomorphicForm Y V p →ₗ[ℂ] HolomorphicForm X (Opens.comap f.hom V) p,
      law f V p L := by
  refine ⟨linear f hf V p,linear_law f hf V p,?_⟩
  intro L hL
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (Opens.comap f.hom V) e
  · let x := e.val.symm z
    let g := selectedAtlasChart Y (f x)
    have he : x ∈ e.val.source := e.val.map_target hz.1
    have hxV : x ∈ (Opens.comap f.hom V : Set X.space) := interior_subset hz.2
    have hV : f x ∈ V := hxV
    have hg : f x ∈ g.val.source := selected_source _
    ext v
    have h₀ := hL a e g x hV he hg v
    have h₁ := linear_law f hf V p a e g x hV he hg v
    simpa only [x,e.val.right_inv hz.1] using h₀.trans h₁.symm
  · exact ((L a).property.1.1 e z hz).trans ((linear f hf V p a).property.1.1 e z hz).symm

end CodexAIGC.HolomorphicPullbackForms
