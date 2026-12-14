import CodexAIGCFiltrationSplitting
import CodexAIGCGradedQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.IncreasingFiltration
open scoped DirectSum
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def layer (W : IncreasingFiltration K V) (a : ℤ) : Submodule K V := W.reverse.layer (-a)

theorem layer_le_step (W : IncreasingFiltration K V) (a : ℤ) : W.layer a ≤ W.step a := by
  simpa only [layer,IncreasingFiltration.reverse,neg_neg] using W.reverse.layer_le_step (-a)

theorem step_split_layer (W : IncreasingFiltration K V) (a : ℤ) :
    W.step a=W.step (a-1) ⊔ W.layer a := by
  have hh := W.reverse.step_split_layer (-a)
  simpa only [IncreasingFiltration.reverse,neg_neg,neg_add_rev,add_comm,layer,
    sub_eq_add_neg] using hh

theorem layer_disjoint_predecessor (W : IncreasingFiltration K V) (a : ℤ) :
    Disjoint (W.step (a-1)) (W.layer a) := by
  have hh := W.reverse.layer_disjoint_successor (-a)
  simpa only [IncreasingFiltration.reverse,neg_add_rev,neg_neg,add_comm,layer,
    sub_eq_add_neg] using hh

theorem layers_span (W : IncreasingFiltration K V) : (⨆ a : ℤ, W.layer a)=⊤ := by
  have he : (⨆ a : ℤ, W.layer a)=(⨆ a : ℤ, W.reverse.layer a) := by
    apply le_antisymm
    · exact iSup_le fun a => le_iSup _ (-a)
    · apply iSup_le
      intro a
      simpa only [layer,neg_neg] using
        (le_iSup (fun b : ℤ => W.layer b) (-a))
  rw [he,W.reverse.layers_span]

theorem layers_independent (W : IncreasingFiltration K V) : iSupIndep W.layer :=
  W.reverse.layers_independent.comp (fun _ _ h => neg_injective h)

theorem layers_isInternal (W : IncreasingFiltration K V) : DirectSum.IsInternal W.layer :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨W.layers_independent,W.layers_span⟩

def decompositionEquiv (W : IncreasingFiltration K V) : (⨁ a : ℤ, W.layer a) ≃ₗ[K] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) W.layers_isInternal

@[simp] theorem decompositionEquiv_of (W : IncreasingFiltration K V) (a : ℤ) (x : W.layer a) :
    W.decompositionEquiv (DirectSum.of (fun a : ℤ => W.layer a) a x)=x.val :=
  DirectSum.coeAddMonoidHom_of W.layer a x

theorem step_eq_iSup_layers (W : IncreasingFiltration K V) (a : ℤ) :
    W.step a=⨆ b : {b : ℤ // b≤a}, W.layer b.val := by
  have hh := W.reverse.step_eq_iSup_layers (-a)
  change W.step (-(-a))=(⨆ r : {r : ℤ // -a≤r}, W.reverse.layer r.val) at hh
  rw [neg_neg] at hh
  rw [hh]
  apply le_antisymm
  · apply iSup_le
    intro r
    have he := le_iSup (fun b : {b : ℤ // b≤a} => W.layer b.val)
      ⟨-r.val,by have hr := r.property; omega⟩
    simpa only [layer,neg_neg] using he
  · apply iSup_le
    intro b
    exact le_iSup (fun r : {r : ℤ // -a≤r} => W.reverse.layer r.val)
      ⟨-b.val,by have hb := b.property; omega⟩
end CodexAIGC.MixedHodge.IncreasingFiltration

