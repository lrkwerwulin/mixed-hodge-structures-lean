import CodexAIGCSl2BookPrimitiveDiagonalization

/-! A unique primitive weight forces scalar Cartan action on the actual primitive kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_primitiveCartan_eq_smul_of_unique_primitive_weight (m : ℝ)
    (hp : ∀ {w : V} {μ : ℝ},PrimitiveWeightVector (-b) lambda w μ → μ=-m) :
    bookPrimitiveCartan (V := V)=m • 1 := by
  obtain ⟨n,hn⟩ := book_primitive_integer_decomposition (V := V)
  let Q := bookPrimitiveCartan (V := V)-m • 1
  have hs : (⊤:Submodule ℝ (primitiveSpace (V := V) lambda))≤LinearMap.ker Q := by
    rw [← hn]
    apply iSup_le
    intro j
    apply iSup_le
    intro _ x hx
    by_cases hz : x=0
    · simp only [hz,Submodule.zero_mem]
    have hh := Module.End.mem_eigenspace_iff.mp hx
    have hH := congrArg Subtype.val hh
    change ⁅-b,(x:V)⁆=(j:ℝ) • (x:V) at hH
    rw [neg_lie] at hH
    have hB : ⁅b,(x:V)⁆=-(j:ℝ) • (x:V) := by
      simpa only [neg_neg,neg_smul] using congrArg Neg.neg hH
    have hne : (x:V)≠0 := fun h => hz (Subtype.ext h)
    have hw := hp (bookPrimitiveVector hne x.property hB)
    have hj : (j:ℝ)=m := neg_inj.mp hw
    change bookPrimitiveCartan x-m • x=0
    rw [hh,hj,sub_self]
  have hq : Q=0 := by
    ext x
    exact congrArg Subtype.val (hs (show x∈⊤ from trivial))
  exact sub_eq_zero.mp hq

end CodexAIGC.MixedHodge.Sl2Lefschetz
