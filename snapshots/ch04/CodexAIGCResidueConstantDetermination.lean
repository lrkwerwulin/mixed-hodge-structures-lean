import CodexAIGCResidueCleanLocus
import CodexAIGCHolomorphicFormGluing
import CodexAIGCNativeSheafCoefficientFunctors
import Mathlib.CategoryTheory.Sites.LocallyBijective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.ResidueConstantDetermination
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients

variable {X Y : AnalyticManifold} {R : Type} [CommRing R]
variable (i : Y.space ⟶ X.space) (M : ModuleCat R) (r : R →+* ℂ)

abbrev constant := (CategoryTheory.constantSheaf (Opens.grothendieckTopology Y.space)
  (ModuleCat R)).obj M

abbrev unit := CategoryTheory.toSheafify (Opens.grothendieckTopology Y.space)
  ((Functor.const (Opens Y.space)ᵒᵖ).obj M)

abbrev src := (TopCat.Sheaf.pushforward (ModuleCat R) i).obj (constant (Y := Y) M)

abbrev forms (Y : AnalyticManifold) : ModuleSheaf ℂ Y.space :=
  ⟨holomorphicFormPresheaf Y 0, HolomorphicFormGluing.isSheaf Y 0⟩

def formIso (Y : AnalyticManifold) : holomorphicFormSheaf Y 0 ≅ forms Y :=
  asIso ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
    (ModuleCat ℂ)).counit.app (forms Y))

private def eval {Y : AnalyticManifold} {V : Opens Y.space}
    (a : HolomorphicForm Y V 0) (x : V) : ℂ :=
  zeroFormValue a (selectedAtlasChart Y x.val) ((selectedAtlasChart Y x.val).val x.val)

private theorem chart_mem {Y : AnalyticManifold} {V : Opens Y.space}
    (e : Chart Y) (x : V) (hx : x.val ∈ e.val.source) :
    e.val x.val ∈ chartDomain Y V e := by
  refine ⟨e.val.map_source hx, ?_⟩
  change e.val.symm (e.val x.val) ∈ interior (V : Set Y.space)
  rw [e.val.left_inv hx, V.isOpen.interior_eq]
  exact x.property

private theorem chart_eval {Y : AnalyticManifold} {V : Opens Y.space}
    (a : HolomorphicForm Y V 0) (e : Chart Y) (x : V) (hx : x.val ∈ e.val.source) :
    zeroFormValue a e (e.val x.val) = eval a x := by
  let f := selectedAtlasChart Y x.val
  have hf : x.val ∈ f.val.source := (Classical.choose_spec (Y.covers x.val)).2
  have hxV : x.val ∈ interior (V : Set Y.space) := by
    rw [V.isOpen.interior_eq]
    exact x.property
  have h := a.property.1.2 e f x.val hxV hx hf (fun i : Fin 0 => Fin.elim0 i)
  have hv : (fun i : Fin 0 =>
      fderiv ℂ (fun z => f.val (e.val.symm z)) (e.val x.val) (Fin.elim0 i)) =
      (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hv] at h
  exact h

private theorem eval_injective {Y : AnalyticManifold} {V : Opens Y.space} :
    Function.Injective (fun a : HolomorphicForm Y V 0 => eval a) := by
  intro a b hab
  apply Subtype.ext
  funext e z
  ext v
  by_cases hz : z ∈ chartDomain Y V e
  · let x : V := ⟨e.val.symm z, interior_subset hz.2⟩
    have hx : x.val ∈ e.val.source := e.val.map_target hz.1
    have h := (chart_eval a e x hx).trans
      ((congrFun hab x).trans (chart_eval b e x hx).symm)
    change zeroFormValue a e (e.val (e.val.symm z)) =
      zeroFormValue b e (e.val (e.val.symm z)) at h
    rw [e.val.right_inv hz.1] at h
    have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    simpa only [hv, zeroFormValue] using h
  · rw [a.property.1.1 e z hz, b.property.1.1 e z hz]

private theorem eval_continuous {Y : AnalyticManifold} {V : Opens Y.space}
    (a : HolomorphicForm Y V 0) : Continuous (eval a) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := selectedAtlasChart Y x.val
  have hx : x.val ∈ e.val.source := (Classical.choose_spec (Y.covers x.val)).2
  have ha := (a.property.2 e _ (chart_mem e x hx)).continuousAt
  let E := (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Coordinates Y) ℂ (Fin 0)).symm
  have hE : (fun z => zeroFormValue a e z) = E ∘ a.val e := by
    funext z
    have hv : (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Coordinates Y) = 0 :=
      Subsingleton.elim _ _
    change a.val e z (fun i : Fin 0 => Fin.elim0 i) = a.val e z 0
    rw [hv]
  have ha' : ContinuousAt (fun z => zeroFormValue a e z) (e.val x.val) := by
    rw [hE]
    exact E.continuous.continuousAt.comp ha
  have he : ContinuousAt (fun y : V => e.val y.val) x :=
    (e.val.continuousOn.continuousAt (e.val.open_source.mem_nhds hx)).comp continuous_subtype_val.continuousAt
  apply (ContinuousAt.comp (f := fun y : V => e.val y.val) (x := x) ha' he).congr
  filter_upwards [continuous_subtype_val.continuousAt (e.val.open_source.mem_nhds hx)] with y hy
  exact chart_eval a e y hy

private theorem eval_restrict {Y : AnalyticManifold} {U V : Opens Y.space}
    (h : U ≤ V) (a : HolomorphicForm Y V 0) (x : U) :
    eval (formRestrict Y h 0 a) x = eval a ⟨x.val, h x.property⟩ := by
  let e := selectedAtlasChart Y x.val
  have hx : x.val ∈ e.val.source := (Classical.choose_spec (Y.covers x.val)).2
  change (if e.val x.val ∈ chartDomain Y U e then a.val e (e.val x.val) else 0)
    (fun i : Fin 0 => Fin.elim0 i) = _
  rw [if_pos (chart_mem e x hx)] <;> rfl

abbrev dst := (restrict X.space r).obj ((TopCat.Sheaf.pushforward (ModuleCat ℂ) i).obj
  (forms Y))

theorem ext {G : Set Y.space} (hd : Dense G)
    (refine_open : ∀ (U : Opens X.space) (O : Opens Y.space) (y : Y.space),
      y ∈ G → y ∈ O → i y ∈ U →
        ∃ W : Opens X.space, i y ∈ W ∧ W ≤ U ∧ Opens.comap i.hom W ≤ O)
    (f g : src i M ⟶ dst i r)
    (h : ∀ (U : Opens X.space) (a : M),
      f.hom.app (op U) ((unit (Y := Y) M).app (op (Opens.comap i.hom U)) a) =
      g.hom.app (op U) ((unit (Y := Y) M).app (op (Opens.comap i.hom U)) a)) :
    f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let U := O.unop
  let A := constant (Y := Y) M
  let S := Opens.comap i.hom U
  let η := unit (Y := Y) M
  change (f.hom.app (op U)) s = (g.hom.app (op U)) s
  let a : HolomorphicForm Y S 0 := f.hom.app (op U) s
  let b : HolomorphicForm Y S 0 := g.hom.app (op U) s
  change a = b
  apply eval_injective
  let E : Set S := {x | eval a x = eval b x}
  have hE : IsClosed E := isClosed_eq (eval_continuous a) (eval_continuous b)
  have hDense : Dense (Subtype.val ⁻¹' G : Set S) := hd.preimage S.isOpen.isOpenMap_subtype_val
  have hsub : (Subtype.val ⁻¹' G : Set S) ⊆ E := by
    intro y hy
    have hloc : (Presheaf.imageSieve η s) ∈ Opens.grothendieckTopology Y.space S :=
      Presheaf.IsLocallySurjective.imageSieve_mem (f := η) s
    obtain ⟨N, j, ⟨t, ht⟩, hyN⟩ := hloc y.val y.property
    obtain ⟨W, hyW, hWU, hWN⟩ := refine_open U N y.val hy hyN y.property
    let R₀ := Opens.comap i.hom W
    let k : R₀ ⟶ N := homOfLE hWN
    let l : R₀ ⟶ S := homOfLE (fun _ hx => hWU hx)
    have hkl : k ≫ j = l := Subsingleton.elim _ _
    have he : A.obj.map l.op s = η.app (op R₀) t := by
      have hn := NatTrans.naturality_apply η k.op t
      change η.app (op R₀) t = A.obj.map k.op (η.app (op N) t) at hn
      have hm := ConcreteCategory.congr_hom (A.obj.map_comp j.op k.op) s
      change A.obj.map (j.op ≫ k.op) s = A.obj.map k.op (A.obj.map j.op s) at hm
      rw [← op_comp, hkl] at hm
      rw [show (η.app (op N)) t = A.obj.map j.op s from ht] at hn
      exact hm.trans hn.symm
    have hf := NatTrans.naturality_apply f.hom (homOfLE hWU).op s
    have hg := NatTrans.naturality_apply g.hom (homOfLE hWU).op s
    change f.hom.app (op W) (A.obj.map l.op s) = formRestrict Y (leOfHom l) 0 a at hf
    change g.hom.app (op W) (A.obj.map l.op s) = formRestrict Y (leOfHom l) 0 b at hg
    rw [he] at hf hg
    have ht' := (hf.symm.trans (h W t)).trans hg
    have heq := congrArg (fun p : HolomorphicForm Y R₀ 0 => eval p ⟨y.val, hyW⟩) ht'
    rw [eval_restrict, eval_restrict] at heq
    change eval a y = eval b y
    exact heq
  have hAll := closure_minimal hsub hE
  rw [hDense.closure_eq] at hAll
  funext y
  exact hAll (Set.mem_univ y)

end CodexAIGC.ResidueConstantDetermination

#print axioms CodexAIGC.ResidueConstantDetermination.ext
