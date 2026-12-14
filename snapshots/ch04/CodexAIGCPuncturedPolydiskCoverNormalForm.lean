import CodexAIGCAlternatingCoordinateComplexification
import CodexAIGCPuncturedPolydiskAngularInvariance
import CodexAIGCSmoothCoordinateFormHomotopy
import CodexAIGCSmoothFiniteTranslationAverage

noncomputable section
set_option autoImplicit false

open Metric Set MeasureTheory
open scoped ContDiff

namespace CodexAIGC.PuncturedPolydiskCoverNormalForm

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskExponential PuncturedPolydiskLogRetraction
open SmoothCoordinateFormPullback SmoothCoordinateFormHomotopy SmoothPathFormHomotopy
open AlternatingCoordinateComplexification (extend ofReal)

variable {d p : ℕ} (K : Finset (Fin (d+1)))

private abbrev RForm (q : ℕ) := E (d+1) [⋀^Fin q]→L[ℝ] ℂ
private abbrev CForm (q : ℕ) := E (d+1) [⋀^Fin q]→L[ℂ] ℂ

private def imaginary : (Fin (d+1) → ℝ) →L[ℝ] E (d+1) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) i).smulRight Complex.I

private def unrotate : E (d+1) →L[ℂ] E (d+1) :=
  (-Complex.I) • ContinuousLinearMap.id ℂ (E (d+1))

private def angularExtension (a : RForm (d := d) p) : CForm (d := d) p :=
  (extend (a.compContinuousLinearMap imaginary)).compContinuousLinearMap unrotate

private theorem angularExtension_projection (a : RForm (d := d) p) (v : Fin p → E (d+1)) :
    angularExtension a (fun j => projection K (v j)) = a (fun j => projection K (v j)) := by
  let real (u : E (d+1)) (i : Fin (d+1)) : ℝ := if i ∈ K then (u i).im else 0
  have hI (u : E (d+1)) : imaginary (real u) = projection K u := by
    funext i
    rw [projection_apply]
    change real u i • Complex.I = _
    by_cases hi : i ∈ K <;> simp [real,hi]
  have hR (u : E (d+1)) : unrotate (projection K u) = ofReal (real u) := by
    funext i
    change -Complex.I * projection K u i = Complex.ofReal (real u i)
    rw [projection_apply]
    by_cases hi : i ∈ K
    · rw [if_pos hi]
      apply Complex.ext <;> simp [real,hi,Complex.mul_re,Complex.mul_im]
    · simp [real,hi]
  change extend (a.compContinuousLinearMap imaginary)
      (fun j => unrotate (projection K (v j))) = _
  rw [show (fun j => unrotate (projection K (v j))) = (fun j => ofReal (real (v j)))
    from funext (fun j => hR (v j)), AlternatingCoordinateComplexification.extend_apply]
  exact congrArg a (funext (fun j => hI (v j)))

private theorem pull_retract {r : ℝ} (a : E (d+1) → RForm (d := d) p) (w : E (d+1)) :
    pull (retract K r) a w = (a (retract K r w)).compContinuousLinearMap (projection K) := by
  have h : fderiv ℝ (retract K r) w = projection K := by
    unfold retract
    rw [fderiv_add_const,ContinuousLinearMap.fderiv]
  simp only [pull,h]

private theorem pull_id (a : E (d+1) → RForm (d := d) p) :
    pull id a = a := by
  funext w
  ext v
  change a w (fun j => fderiv ℝ id w (v j)) = a w v
  rw [fderiv_id]
  rfl

private theorem exterior_sub {q : ℕ}
    {a b : E (d+1) → RForm (d := d) q} {x : E (d+1)}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    extDeriv (a-b) x = extDeriv a x - extDeriv b x := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := q) ℝ (E (d+1)) ℂ
  change L (fderiv ℝ (a-b) x) = L (fderiv ℝ a x) - L (fderiv ℝ b x)
  rw [fderiv_sub ha hb,map_sub]

set_option maxHeartbeats 2200000 in
/-- A closed smooth form that is periodic in the normal directions of a
logarithmic cover differs from a constant complex alternating form by the
differential of a smooth primitive respecting all covering translations. -/
theorem normal {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (hA : ∀ i, IsOpen (A i)) (hDisk : ∀ i ∉ K, A i = ball (0 : ℂ) r) (hr : 0 < r)
    (a : E (d+1) → RForm (d := d) (p+1))
    (ha : ContDiffOn ℝ ∞ a (plane K A r)) (hClosed : EqOn (extDeriv a) 0 (plane K A r))
    (hP : ∀ i ∈ K, ∀ x ∈ plane K A r, a (x+axis i) = a x) :
    ∃ (B : CForm (d := d) (p+1)) (η : E (d+1) → RForm (d := d) p),
      ContDiffOn ℝ ∞ η (plane K A r) ∧
      (∀ i ∈ K, ∀ x ∈ plane K A r, η (x+axis i) = η x) ∧
      EqOn (extDeriv η) (fun x => a x - B.restrictScalars ℝ) (plane K A r) := by
  let W := plane K A r
  have hW : IsOpen W := isOpen_plane K hA r
  have hV (i : Fin (d+1)) (hi : i ∈ K) (x : E (d+1)) (hx : x ∈ W) (t : ℝ) :
      x+t • axis i ∈ W := translate_mem K hx hi t
  obtain ⟨b,c,hb,hc,hcD,hbc,hbP,hcInv⟩ :=
    CodexAIGCSmoothFiniteTranslationAverage.exists_invariant hW K axis hV a ha hClosed hP
  let B := angularExtension (c (center K r))
  let B₀ : E (d+1) → RForm (d := d) (p+1) := fun _ => B.restrictScalars ℝ
  have hBc : ContDiffOn ℝ ∞ B₀ W := contDiffOn_const
  have hBD : EqOn (extDeriv B₀) 0 W := by
    intro w _
    change extDeriv (fun _ : E (d+1) => B.restrictScalars ℝ) w = 0
    rw [extDeriv,fderiv_fun_const,Pi.zero_apply]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E (d+1)) ℂ).map_zero
  let H := path K r
  have hMaps := path_mapsTo K hDisk hr
  have hH := path_smooth K r
  have h0 : (fun y => H (0,y)) = id := funext (path_zero K r)
  have h1 : (fun y => H (1,y)) = retract K r := funext (path_one K r)
  let q := primitive (pull H c)
  let e := primitive (pull H B₀)
  obtain ⟨hq,hqD⟩ := closed_path hW hH hMaps hc hcD
  obtain ⟨he,heD⟩ := closed_path hW hH hMaps hBc hBD
  rw [h0,h1,pull_id] at hqD heD
  have hEnds (w : E (d+1)) : pull (retract K r) c w = pull (retract K r) B₀ w := by
    rw [pull_retract K c, pull_retract K B₀,
      PuncturedPolydiskAngularInvariance.retract_value K hDisk hr c hcInv]
    ext v
    exact (angularExtension_projection K (c (center K r)) v).symm
  refine ⟨B,e-q-b,(he.sub hq).sub hb,?_,?_⟩
  · intro i hi w hw
    have hqP := primitive_periodic (axis i) hMaps (fun z => path_translate K r z hi) c
      (fun x hx => by simpa only [one_smul] using hcInv i hi x hx 1) hw
    have heP := primitive_periodic (axis i) hMaps (fun z => path_translate K r z hi) B₀
      (fun _ _ => rfl) hw
    change e (w+axis i) - q (w+axis i) - b (w+axis i) = e w - q w - b w
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) heP hqP) (hbP i hi w hw)
  · intro w hw
    have he' : DifferentiableAt ℝ e w := (he.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)
    have hq' : DifferentiableAt ℝ q w := (hq.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)
    have hb' : DifferentiableAt ℝ b w := (hb.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)
    have hE : extDeriv e w = pull (retract K r) B₀ w - B₀ w := heD hw
    have hQ : extDeriv q w = pull (retract K r) c w - c w := hqD hw
    have hB : c w = a w + extDeriv b w := hbc hw
    change extDeriv (e-q-b) w = a w - B₀ w
    rw [exterior_sub (he'.sub hq') hb',exterior_sub he' hq',hE,hQ,hEnds,hB]
    abel

#print axioms normal

end CodexAIGC.PuncturedPolydiskCoverNormalForm
