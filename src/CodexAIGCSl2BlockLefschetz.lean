import CodexAIGCSl2BlockPowerEquivalences
import CodexAIGCSl2FiniteWeightSupport

/-! The actual L-power Lefschetz isomorphism in every Casimir block,
including blocks with zero relevant weight spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_block_eigenvalue_index (r : ℕ) (n : ℕ∞) {μ : ℝ}
    (hμ : (LieModule.toEnd ℝ RealSl2
      (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).HasEigenvalue μ) :
    ∃ j : Fin (r+1),-(r:ℝ)+2*(j.val:ℝ)=μ := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue r) n
  let B := LieModule.toEnd ℝ RealSl2 A b
  have hs : (⨆ j : Fin (r+1),B.eigenspace (-(r:ℝ)+2*(j.val:ℝ)))=⊤ := by
    calc
      _ = ⨆ j : Fin (r+1),bookPrimitiveLayer (V := A) j.val :=
        congrArg iSup (funext (fun j => book_casimirBlock_weight_eq_primitiveLayer (V := V) r n j))
      _ = ⊤ := (book_casimir_block_primitive_layers_internal (V := V) r n).submodule_iSup_eq_top
  obtain ⟨j,_,hj⟩ := eigenvalue_mem_of_finite_eigenspaces_span B Finset.univ
    (fun j : Fin (r+1) => -(r:ℝ)+2*(j.val:ℝ)) (by simpa using hs) hμ
  exact ⟨j,hj⟩

theorem book_block_negative_weight_index (r m : ℕ) (n : ℕ∞)
    (hμ : (LieModule.toEnd ℝ RealSl2
      (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).HasEigenvalue (-(m:ℝ))) :
    ∃ j : ℕ,r=m+2*j := by
  obtain ⟨j,hj⟩ := book_block_eigenvalue_index r n hμ
  refine ⟨j.val,?_⟩
  have heq : (r:ℝ)=((m+2*j.val:ℕ):ℝ) := by push_cast; linarith
  exact_mod_cast heq

theorem book_block_positive_weight_index (r m : ℕ) (n : ℕ∞)
    (hμ : (LieModule.toEnd ℝ RealSl2
      (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).HasEigenvalue (m:ℝ)) :
    ∃ j : ℕ,r=m+2*j := by
  obtain ⟨j,hj⟩ := book_block_eigenvalue_index r n hμ
  refine ⟨r-j.val,?_⟩
  have hsub : ((r-j.val:ℕ):ℝ)=(r:ℝ)-(j.val:ℝ) := by rw [Nat.cast_sub (by omega)]
  have heq : (r:ℝ)=((m+2*(r-j.val):ℕ):ℝ) := by push_cast; rw [hsub]; linarith
  exact_mod_cast heq

theorem book_block_lefschetz_exists (r m : ℕ) (n : ℕ∞) :
    ∃ e : (LieModule.toEnd ℝ RealSl2
      (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace (-(m:ℝ)) ≃ₗ[ℝ]
      (LieModule.toEnd ℝ RealSl2
        (bookCasimirBlock (V := V) (casimirEigenvalue r) n) b).eigenspace (m:ℝ),
      ∀ v,(e v : bookCasimirBlock (V := V) (casimirEigenvalue r) n)=
        ((raising (V := bookCasimirBlock (V := V) (casimirEigenvalue r) n) ell)^m) v := by
  classical
  by_cases h : ∃ j : ℕ,r=m+2*j
  · obtain ⟨j,rfl⟩ := h
    exact ⟨bookBlockLefschetzEquiv m j n,fun v => bookBlockLefschetzEquiv_coe m j n v⟩
  · let A := bookCasimirBlock (V := V) (casimirEigenvalue r) n
    let B := LieModule.toEnd ℝ RealSl2 A b
    have hneg : B.eigenspace (-(m:ℝ))=⊥ := by
      by_contra hn
      exact h (book_block_negative_weight_index r m n hn)
    have hpos : B.eigenspace (m:ℝ)=⊥ := by
      by_contra hp
      exact h (book_block_positive_weight_index r m n hp)
    letI : Subsingleton (B.eigenspace (-(m:ℝ))) := Submodule.subsingleton_iff_eq_bot.mpr hneg
    letI : Subsingleton (B.eigenspace (m:ℝ)) := Submodule.subsingleton_iff_eq_bot.mpr hpos
    refine ⟨LinearEquiv.ofSubsingleton _ _,?_⟩
    intro v
    have hv : v=0 := Subsingleton.elim _ _
    rw [hv]
    simp

end CodexAIGC.MixedHodge.Sl2Lefschetz
