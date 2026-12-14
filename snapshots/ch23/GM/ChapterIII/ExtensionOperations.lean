/- Actual pushouts, pullbacks, and direct sums of exact triples, III.5 Exercise 2. -/
module
public import GM.ChapterIII.ExtensionClasses
@[expose] public section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
namespace GM.ChapterIII.ExtensionClasses.Extension
variable {A : Type u} [Category.{v} A] [Abelian A]
variable {X Y X' Y' X'' Y'' : A}

def pushP (E : Extension X Y) (f : Y ⟶ Y') : pushout f E.i ⟶ X :=
  pushout.desc 0 E.p (by simp [E.zero])
instance (E : Extension X Y) (f : Y ⟶ Y') : Epi (pushP E f) := by
  have : Epi (pushout.inr f E.i ≫ pushP E f) := by simpa [pushP] using (inferInstance : Epi E.p)
  exact epi_of_epi (pushout.inr f E.i) _

def pushCokernel (E : Extension X Y) (f : Y ⟶ Y') :
    IsColimit (CokernelCofork.ofπ (f := pushout.inl f E.i) (pushP E f) (by simp [pushP])) := by
  apply CokernelCofork.IsColimit.ofπ'
  intro Z k hk
  let k' := pushout.inr f E.i ≫ k
  have hk' : E.i ≫ k' = 0 := by
    dsimp [k']; rw [← assoc,← pushout.condition,assoc,hk,comp_zero]
  let l := E.exact.gIsCokernel.desc (CokernelCofork.ofπ k' hk')
  have hl : E.p ≫ l = k' := by
    exact Cofork.IsColimit.π_desc E.exact.gIsCokernel (t := CokernelCofork.ofπ k' hk')
  refine ⟨l, ?_⟩
  apply pushout.hom_ext
  · simpa [pushP] using hk.symm
  · simpa [pushP] using hl

/-- The source's Y' amalgamated with E over Y, with its original inclusion. -/
def push (E : Extension X Y) (f : Y ⟶ Y') : Extension X Y' where
  middle := pushout f E.i
  i := pushout.inl f E.i
  p := pushP E f
  zero := by simp [pushP]
  exact := {
    exact := (ShortComplex.mk _ _ (by simp [pushP])).exact_of_g_is_cokernel (pushCokernel E f)
    mono_f := inferInstance
    epi_g := inferInstance }

def pushMap (E : Extension X Y) (f : Y ⟶ Y') : E.sequence ⟶ (E.push f).sequence where
  τ₁ := f
  τ₂ := pushout.inr f E.i
  τ₃ := 𝟙 X
  comm₁₂ := pushout.condition
  comm₂₃ := by simp [push,pushP]

def pullI (E : Extension X Y) (f : X' ⟶ X) : Y ⟶ pullback E.p f :=
  pullback.lift E.i 0 (by simp [E.zero])
instance (E : Extension X Y) (f : X' ⟶ X) : Mono (pullI E f) := by
  have : Mono (pullI E f ≫ pullback.fst E.p f) := by simpa [pullI] using (inferInstance : Mono E.i)
  exact mono_of_mono _ (pullback.fst E.p f)

def pullKernel (E : Extension X Y) (f : X' ⟶ X) :
    IsLimit (KernelFork.ofι (f := pullback.snd E.p f) (pullI E f) (by simp [pullI])) := by
  apply KernelFork.IsLimit.ofι'
  intro Z k hk
  let k' := k ≫ pullback.fst E.p f
  have hk' : k' ≫ E.p = 0 := by
    dsimp [k']; rw [assoc,pullback.condition,← assoc,hk,zero_comp]
  let l := E.exact.fIsKernel.lift (KernelFork.ofι k' hk')
  have hl : l ≫ E.i = k' := by
    exact Fork.IsLimit.lift_ι E.exact.fIsKernel (t := KernelFork.ofι k' hk')
  refine ⟨l, ?_⟩
  apply pullback.hom_ext
  · simpa [pullI] using hl
  · simpa [pullI] using hk.symm

/-- The actual fiber product of the middle object over the quotient endpoint. -/
def pull (E : Extension X Y) (f : X' ⟶ X) : Extension X' Y where
  middle := pullback E.p f
  i := pullI E f
  p := pullback.snd E.p f
  zero := by simp [pullI]
  exact := {
    exact := (ShortComplex.mk _ _ (by simp [pullI])).exact_of_f_is_kernel (pullKernel E f)
    mono_f := inferInstance
    epi_g := inferInstance }

def pullMap (E : Extension X Y) (f : X' ⟶ X) : (E.pull f).sequence ⟶ E.sequence where
  τ₁ := 𝟙 Y
  τ₂ := pullback.fst E.p f
  τ₃ := f
  comm₁₂ := by simp [pull,pullI]
  comm₂₃ := pullback.condition

/-- Pushout acts on the actual commuting middle maps. -/
def Map.push {E F : Extension X Y} (a : E.Map F) (f : Y ⟶ Y') : (E.push f).Map (F.push f) where
  middle := pushout.desc (pushout.inl f F.i) (a.middle ≫ pushout.inr f F.i)
    (by rw [← assoc,a.left,pushout.condition])
  left := by simp [Extension.push]
  right := by
    apply pushout.hom_ext <;> simp [Extension.push,pushP,a.right]

/-- Pullback acts on the actual commuting middle maps. -/
def Map.pull {E F : Extension X Y} (a : E.Map F) (f : X' ⟶ X) : (E.pull f).Map (F.pull f) where
  middle := pullback.lift (pullback.fst E.p f ≫ a.middle) (pullback.snd E.p f)
    (by rw [assoc,a.right,pullback.condition])
  left := by
    apply pullback.hom_ext <;> simp [Extension.pull,pullI,a.left]
  right := by simp [Extension.pull]

end GM.ChapterIII.ExtensionClasses.Extension
namespace GM.ChapterIII.ExtensionClasses
variable {A : Type u} [Category.{v} A] [Abelian A]
variable {X Y X' Y' : A}
/-- Pushout descends using the actual universal-property middle map. -/
def push (f : Y ⟶ Y') : Classes X Y → Classes X Y' :=
  Quotient.map (fun E => E.push f) (fun _ _ h => h.elim (fun a => ⟨a.push f⟩))
/-- Pullback descends using the actual universal-property middle map. -/
def pull (f : X' ⟶ X) : Classes X Y → Classes X' Y :=
  Quotient.map (fun E => E.pull f) (fun _ _ h => h.elim (fun a => ⟨a.pull f⟩))
@[simp] theorem push_classOf (E : Extension X Y) (f : Y ⟶ Y') :
    push f (classOf E) = classOf (E.push f) := rfl
@[simp] theorem pull_classOf (E : Extension X Y) (f : X' ⟶ X) :
    pull f (classOf E) = classOf (E.pull f) := rfl
end GM.ChapterIII.ExtensionClasses
