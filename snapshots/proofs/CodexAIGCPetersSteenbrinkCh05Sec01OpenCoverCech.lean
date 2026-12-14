import CodexAIGCPetersSteenbrinkCh05Sec01OpenCoverIntersections
import CodexAIGCPetersSteenbrinkCh05Sec01GodementStatements
import CodexAIGCNativeGodementResolutionFlasque
import CodexAIGCModulePresheafFlasqueForget
import StacksFrontier.Topology.Sheaves.Cohomology.Cech.OrderedAlternatingComparison
import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.FlasqueCechVanishing

/-! The ordered Čech cochains and positive Čech acyclicity used in
Peters–Steenbrink (V–4) and (V–7). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TopologicalSpace
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeGodement
open scoped BigOperators

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

universe u
variable {X : TopCat.{u}} {I : Type u} [LinearOrder I] (U : I → Opens X)

/-- In the ordered Čech complex, an increasing tuple is the order embedding
which indexes the corresponding component of the open-cover nerve. -/
def orderedCechIndexEquiv (n : ℕ) :
    (Fin (n + 1) ↪o I) ≃ CechCochains.OrdIndex (I := I) n where
  toFun v := ⟨v, v.strictMono⟩
  invFun v := OrderEmbedding.ofStrictMono v.val v.property
  left_inv v := by ext i; rfl
  right_inv v := Subtype.ext rfl

/-- The Stacks degree-`n` cochains are the families of sections over the
ordered intersections in the actual nerve. -/
def orderedCechSectionsIso (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ) :
    CechCochains.OrdCochain U F n ≃+
      (∀ v : Fin (n + 1) ↪o I, ↑(F.obj (op (openCoverIntersection U v)))) where
  toFun s v := s (orderedCechIndexEquiv n v)
  invFun s v := s ((orderedCechIndexEquiv n).symm v)
  left_inv s := by funext v; rfl
  right_inv s := by funext v; rfl
  map_add' s t := by funext v; rfl

/-- Under the degreewise comparison, the Stacks differential uses the same
face restrictions and alternating signs as the geometric nerve. -/
theorem orderedCechSectionsIso_d (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (s : CechCochains.OrdCochain U F n) (v : Fin (n + 2) ↪o I) :
    orderedCechSectionsIso U F (n + 1) (CechCochains.ordD U F n s) v =
      ∑ j : Fin (n + 2),
        ((-1 : ℤ) ^ (j : ℕ)) •
          F.map (homOfLE (openCoverIntersection_le_face U (semiFace n j) v)).op
            (orderedCechSectionsIso U F n s ((SemiSimplexCategory.homEquiv (semiFace n j)).trans v)) :=
  rfl

/-- Actual abelian sheaf obtained by forgetting scalars on a Godement term. -/
def abelianGodementTerm (R : Type u) [Ring R] (F : SheafCategory R X) (p : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj
    (((resolutionFunctor R X).obj F).X p)

theorem abelianGodementTerm_isFlasque (R : Type u) [Ring R]
    (F : SheafCategory R X) (p : ℕ) : (abelianGodementTerm R F p).IsFlasque := by
  let G := ((resolutionFunctor R X).obj F).X p
  letI : G.IsFlasque := resolutionFunctor_X_isFlasque R X F p
  exact modulePresheaf_flasque_forget G.obj

/-- Positive ordered Čech cohomology of every actual Godement term
vanishes by the Stacks comparison and flasque acyclicity. -/
theorem godementOrderedCech_homology_isZero (R : Type u) [Ring R]
    (F : SheafCategory R X) (p n : ℕ) (hn : 0 < n) :
    Limits.IsZero ((Stacks.Cech.orderedCechComplex U (abelianGodementTerm R F p).obj).homology n) := by
  let G := abelianGodementTerm R F p
  letI : G.IsFlasque := abelianGodementTerm_isFlasque R F p
  exact (Stacks.Cohomology.FlasqueCech.isZero_cechComplex_homology_of_isFlasque
    G (⨆ i, U i) U rfl n hn).of_iso (Stacks.Cech.orderedCechHomologyIso U G.obj n)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
