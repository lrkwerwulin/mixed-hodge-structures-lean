import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Data.Finite.Sum
import Mathlib.LinearAlgebra.Multilinear.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.FiniteMultilinearStalk

variable {R : Type} [CommRing R] {T : TopCat.{0}}
variable (P Q : T.Presheaf (ModuleCat R)) (x : T)

structure Representative {ι : Type} (v : ι → P.stalk x) where
  U : Opens T
  mem : x ∈ U
  sections : ι → P.obj (op U)
  germ_eq : ∀ i, P.germ U x mem (sections i) = v i

theorem exists_representative {ι : Type} [Finite ι] (v : ι → P.stalk x) :
    Nonempty (Representative P x v) := by
  choose U hU a ha using fun i => P.exists_germ_eq (v i)
  let W : Opens T := ⟨⋂ i, (U i : Set T), isOpen_iInter_of_finite (fun i => (U i).isOpen)⟩
  have hW : x ∈ W := Set.mem_iInter.mpr hU
  let k (i : ι) : W ⟶ U i := homOfLE (fun y hy => Set.mem_iInter.mp hy i)
  refine ⟨⟨W, hW, fun i => P.map (k i).op (a i), ?_⟩⟩
  intro i
  exact (P.germ_res_apply (k i) x hW (a i)).trans (ha i)

section Operation

variable {ι : Type} [Finite ι]
variable (operation : ∀ V : Opens T,
  MultilinearMap R (fun _ : ι => P.obj (op V)) (Q.obj (op V)))
variable (commute : ∀ {U V : Opens T} (f : U ⟶ V) (a : ι → P.obj (op V)),
  Q.map f.op (operation V a) = operation U (fun i => P.map f.op (a i)))

include commute in
private theorem output_germ_eq {v : ι → P.stalk x}
    (a b : Representative P x v) :
    Q.germ a.U x a.mem (operation a.U a.sections) =
      Q.germ b.U x b.mem (operation b.U b.sections) := by
  choose V hxV f g hfg using fun i =>
    P.germ_eq x a.mem b.mem (a.sections i) (b.sections i)
      ((a.germ_eq i).trans (b.germ_eq i).symm)
  let N : Opens T := ⟨⋂ i, (V i : Set T), isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
  let W := (a.U ⊓ b.U) ⊓ N
  have hxW : x ∈ W := ⟨⟨a.mem,b.mem⟩,Set.mem_iInter.mpr hxV⟩
  let j₁ : W ⟶ a.U := homOfLE (fun y hy => hy.1.1)
  let j₂ : W ⟶ b.U := homOfLE (fun y hy => hy.1.2)
  let r (i : ι) : W ⟶ V i := homOfLE (fun y hy => Set.mem_iInter.mp hy.2 i)
  have heq (i : ι) : P.map j₁.op (a.sections i) = P.map j₂.op (b.sections i) := by
    have h₁ : j₁ = r i ≫ f i := Subsingleton.elim _ _
    have h₂ : j₂ = r i ≫ g i := Subsingleton.elim _ _
    rw [h₁,h₂,op_comp,op_comp,Functor.map_comp,Functor.map_comp,
      ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,hfg i]
  have ha := Q.germ_res_apply j₁ x hxW (operation a.U a.sections)
  have hb := Q.germ_res_apply j₂ x hxW (operation b.U b.sections)
  rw [commute] at ha hb
  rw [← ha, ← hb, funext heq]

private def value (v : ι → P.stalk x) : Q.stalk x :=
  let a := Classical.choice (exists_representative P x v)
  Q.germ a.U x a.mem (operation a.U a.sections)

include commute in
private theorem value_germ (V : Opens T) (hx : x ∈ V) (a : ι → P.obj (op V)) :
    value P Q x operation (fun i => P.germ V x hx (a i)) =
      Q.germ V x hx (operation V a) :=
  output_germ_eq P Q x operation commute _ (⟨V,hx,a,fun _ => rfl⟩ : Representative P x _)

/-- A compatible multilinear operation on sections induces a multilinear
operation on their germs. The output is computed on any common neighborhood. -/
def lift : MultilinearMap R (fun _ : ι => P.stalk x) (Q.stalk x) where
  toFun := value P Q x operation
  map_update_add' v i y z := by
    obtain ⟨⟨U, hx, a, ha⟩⟩ := exists_representative P x
      (Sum.elim v (fun j : Bool => if j then y else z))
    let η := (P.germ U x hx).hom
    let v₀ (j : ι) := a (.inl j)
    let y₀ := a (.inr true)
    let z₀ := a (.inr false)
    have hv : v = η ∘ v₀ := funext (fun j => (ha (.inl j)).symm)
    have hy : y = η y₀ := (ha (.inr true)).symm
    have hz : z = η z₀ := (ha (.inr false)).symm
    rw [hv,hy,hz,← map_add η,← Function.comp_update,← Function.comp_update,← Function.comp_update]
    change value P Q x operation (fun j => P.germ U x hx (Function.update v₀ i (y₀ + z₀) j)) =
      value P Q x operation (fun j => P.germ U x hx (Function.update v₀ i y₀ j)) +
        value P Q x operation (fun j => P.germ U x hx (Function.update v₀ i z₀ j))
    rw [value_germ P Q x operation commute, value_germ P Q x operation commute,
      value_germ P Q x operation commute, MultilinearMap.map_update_add]
    exact map_add (Q.germ U x hx).hom _ _
  map_update_smul' v i r y := by
    obtain ⟨⟨U, hx, a, ha⟩⟩ := exists_representative P x
      (Sum.elim v (fun _ : Unit => y))
    let η := (P.germ U x hx).hom
    let v₀ (j : ι) := a (.inl j)
    let y₀ := a (.inr ())
    have hv : v = η ∘ v₀ := funext (fun j => (ha (.inl j)).symm)
    have hy : y = η y₀ := (ha (.inr ())).symm
    rw [hv,hy,← map_smul η,← Function.comp_update,← Function.comp_update]
    change value P Q x operation (fun j => P.germ U x hx (Function.update v₀ i (r • y₀) j)) =
      r • value P Q x operation (fun j => P.germ U x hx (Function.update v₀ i y₀ j))
    rw [value_germ P Q x operation commute, value_germ P Q x operation commute,
      MultilinearMap.map_update_smul]
    exact map_smul (Q.germ U x hx).hom _ _

@[simp]
theorem lift_germ (V : Opens T) (hx : x ∈ V) (a : ι → P.obj (op V)) :
    lift P Q x operation commute (fun i => P.germ V x hx (a i)) =
      Q.germ V x hx (operation V a) :=
  value_germ P Q x operation commute V hx a

end Operation

end CodexAIGC.FiniteMultilinearStalk

#print axioms CodexAIGC.FiniteMultilinearStalk.lift_germ
