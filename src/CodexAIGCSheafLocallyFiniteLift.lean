import CodexAIGCSheafLocallyFiniteSum

/-! Locally finite weighted sections give a global lift whenever their
finite local images equal the prescribed section. This is the sheaf
gluing step used after support extension of partition-weighted lifts. -/
noncomputable section
open CategoryTheory TopCat TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SheafLocallyFiniteSum
universe u
variable {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
variable {ι κ : Type u}

theorem exists_global_lift_of_locally_finite_sections [DecidableEq ι]
    (f : F ⟶ G) (y : G.obj.obj (op (⊤ : Opens X)))
    (s : ι → F.obj.obj (op (⊤ : Opens X)))
    (U : κ → Opens X) (hcover : (⊤ : Opens X) ≤ iSup U)
    (indices : κ → Finset ι)
    (hvanish : ∀ k i, i ∉ indices k →
      F.obj.map (homOfLE (le_top : U k ≤ ⊤)).op (s i) = 0)
    (himage : ∀ k,
      ∑ i ∈ indices k,
        f.hom.app (op (U k))
          (F.obj.map (homOfLE (le_top : U k ≤ ⊤)).op (s i)) =
        G.obj.map (homOfLE (le_top : U k ≤ ⊤)).op y) :
    ∃ t : F.obj.obj (op (⊤ : Opens X)), f.hom.app (op ⊤) t = y := by
  obtain ⟨t,ht,_⟩ := exists_locally_finite_sum F s U hcover indices hvanish
  refine ⟨t,?_⟩
  apply G.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top) hcover
  intro k
  have hn := CategoryTheory.congr_fun
    (f.hom.naturality (homOfLE (le_top : U k ≤ ⊤)).op) t
  change f.hom.app (op (U k))
      (F.obj.map (homOfLE (le_top : U k ≤ ⊤)).op t) =
    G.obj.map (homOfLE (le_top : U k ≤ ⊤)).op
      (f.hom.app (op ⊤) t) at hn
  rw [← hn,ht k,map_sum]
  exact himage k

end CodexAIGC.MixedHodge.SheafLocallyFiniteSum
