import CodexAIGCKoszulIntersectionFibre
import CodexAIGCIntersectionCoordinateBasis

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace

namespace CodexAIGC.KoszulIntersectionPresheaf

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}

abbrev Active (D : SimpleNormalCrossingDivisor X) (x : X.space) :=
  {i : Fin D.count // x ∈ D.component i}

private def forgetActive (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    Active D x ↪ Fin D.count := ⟨Subtype.val, Subtype.val_injective⟩

def oneLabel (i : Active D x) : Fibre D 1 x :=
  ⟨⟨{i.val}, Finset.card_singleton _⟩, fun j hj => by
    rw [Finset.mem_singleton.mp hj]
    exact i.property⟩

def oneEquiv (D : SimpleNormalCrossingDivisor X) (x : X.space) : Active D x ≃ Fibre D 1 x := by
  refine Equiv.ofBijective oneLabel ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    have he := congrArg (fun I : Fibre D 1 x => I.val.val) h
    exact Finset.singleton_injective he
  · intro I
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp I.val.prop
    have hx : x ∈ D.component i := I.property i (by rw [hi]; exact Finset.mem_singleton_self i)
    refine ⟨⟨i,hx⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hi.symm

private def activeFinset {q : ℕ} (I : Fibre D q x) : Finset (Active D x) := by
  classical
  exact Finset.univ.filter (fun i => i.val ∈ I.val.val)

private theorem mem_activeFinset {q : ℕ} (I : Fibre D q x) (i : Active D x) :
    i ∈ activeFinset I ↔ i.val ∈ I.val.val := by
  classical
  simp [activeFinset]

private theorem activeFinset_map {q : ℕ} (I : Fibre D q x) :
    (activeFinset I).map (forgetActive D x) = I.val.val := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (mem_activeFinset I j).mp hj
  · intro hi
    let j : Active D x := ⟨i, I.property i hi⟩
    exact Finset.mem_map.mpr ⟨j, (mem_activeFinset I j).mpr hi, rfl⟩

def fibreEquiv (D : SimpleNormalCrossingDivisor X) (q : ℕ) (x : X.space) :
    Fibre D q x ≃ Set.powersetCard (Active D x) q where
  toFun I := ⟨activeFinset I, by
    change (activeFinset I).card = q
    rw [← Finset.card_map (forgetActive D x), activeFinset_map]
    exact I.val.prop⟩
  invFun J := ⟨⟨J.val.map (forgetActive D x), (Finset.card_map _).trans J.prop⟩, by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact j.property⟩
  left_inv I := Subtype.ext (Subtype.ext (activeFinset_map I))
  right_inv J := by
    apply Subtype.ext
    ext i
    rw [mem_activeFinset]
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
      exact (Subtype.ext hji : j = i) ▸ hj
    · intro hi
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩

theorem orderedActive {q : ℕ} (I : Fibre D q x) (j : Fin q) :
    (Set.powersetCard.ofFinEmbEquiv.symm (fibreEquiv D q x I) j).val =
      I.val.val.orderEmbOfFin I.val.prop j := by
  let J := fibreEquiv D q x I
  let f : Fin q → Fin D.count := fun j => (J.val.orderEmbOfFin J.prop j).val
  have hm (j : Fin q) : f j ∈ I.val.val :=
    (mem_activeFinset I _).mp (Finset.orderEmbOfFin_mem J.val J.prop j)
  have hs : StrictMono f := (J.val.orderEmbOfFin J.prop).strictMono
  exact congrFun (Finset.orderEmbOfFin_unique I.val.prop hm hs) j

#print axioms oneEquiv
#print axioms orderedActive

end CodexAIGC.KoszulIntersectionPresheaf

