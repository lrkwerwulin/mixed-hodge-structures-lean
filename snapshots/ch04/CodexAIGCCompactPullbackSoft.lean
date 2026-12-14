/-
Adapted to native module sheaves from Stacks.Topology.isSoft_pullback_of_isFlasque,
AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b, Apache-2.0.
-/
import CodexAIGCCompactSectionRestriction
import CodexAIGCInjectiveModuleFlasque

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ProperBaseChange

variable {X : TopCat.{0}} {R : Type} [CommRing R]

/-- A section over a neighborhood of a closed subset extends to a global
section after shrinking its neighborhood. -/
def IsSoft (A : X.Sheaf (ModuleCat.{0} R)) : Prop :=
  ∀ (K : Set X), IsClosed K → ∀ (U : Opens X), K ⊆ (U : Set X) →
    ∀ (s : A.obj.obj (op U)), ∃ (t : A.obj.obj (op ⊤)) (W : Opens X) (hWU : W ≤ U),
      K ⊆ (W : Set X) ∧ A.obj.map (homOfLE (le_top : W ≤ ⊤)).op t =
        A.obj.map (homOfLE hWU).op s

theorem IsSoft.of_isFlasque (A : X.Sheaf (ModuleCat.{0} R)) [A.IsFlasque] : IsSoft A := by
  intro K _ U hU s
  let r : U ⟶ ⊤ := homOfLE le_top
  haveI : Epi (A.obj.map r.op) := TopCat.Presheaf.IsFlasque.epi r.op
  obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective (A.obj.map r.op)).1 inferInstance s
  exact ⟨t, U, le_rfl, hU, by simpa [r] using ht⟩

variable (A : X.Sheaf (ModuleCat.{0} R)) (Z : Set X)

private def ambientGerm {U : Opens (TopCat.of Z)} (a : (restriction A Z).obj.obj (op U))
    (x : Z) (hx : x ∈ U) : A.presheaf.stalk x.val :=
  (CodexAIGC.SheafPullbackStalk.iso R (subsetInclusion Z) A x).hom
    (TopCat.Presheaf.germ (restriction A Z).obj U x hx a)

private theorem localAmbientSection {U : Opens (TopCat.of Z)}
    (a : (restriction A Z).obj.obj (op U)) (x : Z) (hx : x ∈ U) :
    ∃ (V : Opens X) (_ : x.val ∈ V) (s : A.obj.obj (op V)),
      ∀ (y : Z) (hy : y.val ∈ V), ∃ hyU : y ∈ U,
        ambientGerm A Z a y hyU = A.presheaf.germ V y.val hy s := by
  let i := subsetInclusion Z
  let B : TopCat.Presheaf (ModuleCat R) (TopCat.of Z) := (restriction A Z).obj
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i).unit.app A
  obtain ⟨N, hxN, t, ht⟩ := A.presheaf.exists_germ_eq (ambientGerm A Z a x hx)
  let N' := (Opens.map i).obj N
  let t' := η.hom.app (op N) t
  have hcompare (y : Z) (hy : y.val ∈ N) :
      (CodexAIGC.SheafPullbackStalk.iso R i A y).hom (B.germ N' y hy t') =
        A.presheaf.germ N y.val hy t :=
    ConcreteCategory.congr_hom (CodexAIGC.SheafPullbackStalk.germ_normalized R i A y N hy) t
  have hsame : B.germ N' x hxN t' = B.germ U x hx a :=
    (ConcreteCategory.bijective_of_isIso (CodexAIGC.SheafPullbackStalk.iso R i A x).hom).1
      ((hcompare x hxN).trans ht)
  obtain ⟨W, hxW, u, v, hW⟩ := B.germ_eq x hxN hx t' a hsame
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp W.isOpen
  let V : Opens X := ⟨O, hO⟩ ⊓ N
  let r : V ⟶ N := homOfLE inf_le_right
  have hO' (y : Z) : y.val ∈ O ↔ y ∈ W := by
    change y ∈ Subtype.val ⁻¹' O ↔ y ∈ W.carrier
    exact Set.ext_iff.mp hOW y
  refine ⟨V, ⟨(hO' x).2 hxW, hxN⟩, A.obj.map r.op t, ?_⟩
  intro y hy
  have hyW : y ∈ W := (hO' y).1 hy.1
  refine ⟨v.le hyW, ?_⟩
  have he : B.germ N' y hy.2 t' = B.germ U y (v.le hyW) a := B.germ_ext W hyW u v hW
  calc
    _ = A.presheaf.germ N y.val hy.2 t :=
      (congrArg (fun s => (CodexAIGC.SheafPullbackStalk.iso R i A y).hom s) he.symm).trans
        (hcompare y hy.2)
    _ = _ := (A.presheaf.germ_res_apply r y.val hy t).symm

/-- A flasque module sheaf restricts to a soft sheaf on a compact subset
of a Hausdorff space. -/
theorem isSoft_restriction_of_isFlasque [T2Space X] [A.IsFlasque] (hZ : IsCompact Z) :
    IsSoft (restriction A Z) := by
  classical
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  intro K hK U hKU a
  let L : Set X := Subtype.val '' K
  have hL : IsCompact L := hK.isCompact.image continuous_subtype_val
  let σ (x : X) : A.presheaf.stalk x :=
    if hx : x ∈ Z then
      if hu : (⟨x, hx⟩ : Z) ∈ U then ambientGerm A Z a ⟨x, hx⟩ hu else 0
    else 0
  have σ_eq (x : Z) (hx : x ∈ U) : σ x.val = ambientGerm A Z a x hx := by
    cases x with
    | mk x hxZ => simp only [σ, dif_pos hxZ, dif_pos hx]
  have hσ (x : X) (hx : x ∈ L) :
      ∃ (V : Opens X) (_ : x ∈ V) (s : A.obj.obj (op V)),
        ∀ y, ∀ _ : y ∈ L, ∀ hy : y ∈ V, σ y = A.presheaf.germ V y hy s := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨V, hzV, s, hs⟩ := localAmbientSection A Z a z (hKU hz)
    refine ⟨V, hzV, s, ?_⟩
    intro y hy hyV
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨hwU, h⟩ := hs w hyV
    exact (σ_eq w hwU).trans h
  obtain ⟨V, hLV, s, hs⟩ := Stacks.Topology.exists_opens_germ_eq_of_isCompact A hL σ hσ
  let r : V ⟶ ⊤ := homOfLE le_top
  haveI : Epi (A.obj.map r.op) := TopCat.Presheaf.IsFlasque.epi r.op
  obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective (A.obj.map r.op)).1 inferInstance s
  let Wtop : OpenNeighborhood Z := ⟨⊤, fun _ _ => trivial⟩
  let b := restrictNeighborhoodSection A Z Wtop t
  have hgb (z : Z) (hz : z ∈ K) : ambientGerm A Z b z (by simp) =
      ambientGerm A Z a z (hKU hz) := by
    have hzV : z.val ∈ V := hLV ⟨z, hz, rfl⟩
    calc
      _ = A.presheaf.germ ⊤ z.val (by simp) t :=
        ConcreteCategory.congr_hom (restrictNeighborhoodSection_germ A Z Wtop z) t
      _ = A.presheaf.germ V z.val hzV (A.obj.map r.op t) :=
        (A.presheaf.germ_res_apply r z.val hzV t).symm
      _ = A.presheaf.germ V z.val hzV s := congrArg (A.presheaf.germ V z.val hzV).hom ht
      _ = σ z.val := (hs z.val ⟨z, hz, rfl⟩).symm
      _ = _ := σ_eq z (hKU hz)
  have hg (x : Z) (hx : x ∈ K) :
      (restriction A Z).presheaf.germ ⊤ x (by simp) b =
        (restriction A Z).presheaf.germ U x (hKU hx) a :=
    (ConcreteCategory.bijective_of_isIso (CodexAIGC.SheafPullbackStalk.iso R
      (subsetInclusion Z) A x).hom).1 (hgb x hx)
  obtain ⟨W, hKW, i, j, hw⟩ := Stacks.Topology.exists_opens_restrict_eq_of_germ_eqOn
    (restriction A Z) b a (fun _ _ => trivial) hKU hg
  exact ⟨b, W, j.le, hKW, hw⟩

theorem isSoft_restriction_of_injective [T2Space X] [Injective A] (hZ : IsCompact Z) :
    IsSoft (restriction A Z) := by
  letI := isFlasque_of_injective A
  exact isSoft_restriction_of_isFlasque A Z hZ

#print axioms IsSoft.of_isFlasque
#print axioms isSoft_restriction_of_injective

end CodexAIGC.ProperBaseChange
