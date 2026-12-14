import CodexAIGCPetersSteenbrinkCh02StructureSheaf
import CodexAIGCPetersSteenbrinkCh02AnalyticSupports
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! Complex analytic spaces and locally finitely presented sheaves of
modules over their structure sheaves, for the duality statements in §2.5. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Ch04 Opposite TopologicalSpace Topology

/-- The complex scalar action on the structure sheaf is specified on
all opens and commutes with the actual restrictions. -/
structure ComplexRingedSpace where
  space : TopCat.{0}
  structureSheaf : TopCat.Sheaf CommRingCat space
  scalar : ∀ U : Opens space, ℂ →+* structureSheaf.obj.obj (op U)
  scalar_restriction : ∀ {U V : Opens space} (g : op U ⟶ op V),
    (structureSheaf.obj.map g).hom.comp (scalar U) = scalar V
  local_stalk : ∀ x : space,
    IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat) (X := space) structureSheaf.obj x)

namespace ComplexRingedSpace

variable (A : ComplexRingedSpace)

/-- Mathlib's actual ring-valued sheaf for the category of O-module sheaves. -/
def ringSheaf : TopCat.Sheaf RingCat A.space :=
  (sheafCompose (Opens.grothendieckTopology A.space) (forget₂ CommRingCat RingCat)).obj A.structureSheaf

abbrev Modules := SheafOfModules.{0} A.ringSheaf

/-- Coherence for the analytic structure ring is local finite
presentation by the actual finite free module sheaves on each open. -/
def IsCoherent (M : A.Modules) : Prop :=
  ∀ x : A.space, ∃ U : Opens A.space, x ∈ U ∧ ∃ p q : ℕ,
    ∃ (r : SheafOfModules.free (R := A.ringSheaf.over U) (Fin p) ⟶
        SheafOfModules.free (R := A.ringSheaf.over U) (Fin q))
      (g : SheafOfModules.free (R := A.ringSheaf.over U) (Fin q) ⟶ M.over U)
      (h : r ≫ g = 0), Nonempty (IsColimit (CokernelCofork.ofπ g h))

end ComplexRingedSpace

/-- Image of opens along the open inclusion of U into A. -/
def openImage (A : ComplexRingedSpace) (U : Opens A.space) :
    Opens ((Opens.toTopCat A.space).obj U) ⥤ Opens A.space :=
  IsOpenMap.functor (f := Opens.inclusion' U) U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap

def ComplexRingedSpace.restrictOpen (A : ComplexRingedSpace) (U : Opens A.space) : ComplexRingedSpace where
  space := (Opens.toTopCat A.space).obj U
  structureSheaf := ⟨(openImage A U).op ⋙ A.structureSheaf.obj, by sorry⟩
  scalar V := A.scalar ((openImage A U).obj V)
  scalar_restriction := by sorry
  local_stalk := by sorry

/-- The structure sheaf of an ordinary complex manifold, with the
actual constant holomorphic functions giving scalar multiplication. -/
def manifoldRinged (M : AnalyticManifold) : ComplexRingedSpace where
  space := M.space
  structureSheaf := (manifoldAsVManifold M).holomorphicRingSheaf
  scalar U := (algebraMap ℂ ((manifoldAsVManifold M).holomorphicFunctions U))
  scalar_restriction := by sorry
  local_stalk := by sorry

/-- A local closed analytic embedding is given by the actual
structure-ring quotient of the ambient manifold. The local generators
of its ideal are represented by a common set of holomorphic sections. -/
structure LocalAnalyticEmbedding (A : ComplexRingedSpace) (U : Opens A.space) where
  ambient : AnalyticManifold
  inclusion : (Opens.toTopCat A.space).obj U ⟶ ambient.space
  closed : IsClosedEmbedding inclusion.hom
  ringMap : (manifoldRinged ambient).structureSheaf ⟶
    (TopCat.Sheaf.pushforward CommRingCat inclusion).obj (A.restrictOpen U).structureSheaf
  scalar_compatible : ∀ V : Opens ambient.space,
    (ringMap.hom.app (op V)).hom.comp ((manifoldRinged ambient).scalar V) =
      (A.restrictOpen U).scalar ((Opens.map inclusion).obj V)
  surjective_stalk : ∀ x : ambient.space, Function.Surjective
    (((TopCat.Presheaf.stalkFunctor CommRingCat x).map ringMap.hom).hom)
  finite_ideal : ∀ x : ambient.space, ∃ V : Opens ambient.space, x ∈ V ∧
    ∃ n : ℕ, ∃ generators : Fin n → (manifoldRinged ambient).structureSheaf.obj.obj (op V),
      ∀ y : ambient.space, ∀ hy : y ∈ V,
        RingHom.ker (((TopCat.Presheaf.stalkFunctor CommRingCat y).map ringMap.hom).hom) =
        Ideal.span (Set.range (fun j =>
          (TopCat.Presheaf.germ (C := CommRingCat)
            (manifoldRinged ambient).structureSheaf.obj V y hy).hom (generators j)))

/-- The equidimensional complex analytic spaces used in §2.5. -/
structure PureDimensionalAnalyticSpace extends ComplexRingedSpace where
  hausdorff : T2Space space
  secondCountable : SecondCountableTopology space
  dimension : ℕ
  local_embedding : ∀ x : space, ∃ U : Opens space, x ∈ U ∧ Nonempty (LocalAnalyticEmbedding toComplexRingedSpace U)
  dimension_stalk : ∀ x : space,
    ringKrullDim (TopCat.Presheaf.stalk (C := CommRingCat) (X := space) structureSheaf.obj x) = ↑dimension

/-- A finite holomorphic map of ringed spaces. The properness and finite
fibers are imposed on the actual continuous map. -/
structure FiniteAnalyticMap (A B : ComplexRingedSpace) where
  map : A.space ⟶ B.space
  structureMap : B.structureSheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat map).obj A.structureSheaf
  scalar_compatible : ∀ U : Opens B.space,
    (structureMap.hom.app (op U)).hom.comp (B.scalar U) = A.scalar ((Opens.map map).obj U)
  local_hom : ∀ x : A.space, IsLocalHom
    (((TopCat.Presheaf.stalkFunctor CommRingCat (map x)).map structureMap.hom ≫
      TopCat.Presheaf.stalkPushforward CommRingCat map A.structureSheaf.obj x).hom)
  proper : IsProperMap map
  finite_fibers : ∀ y : B.space, (map ⁻¹' {y}).Finite

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
