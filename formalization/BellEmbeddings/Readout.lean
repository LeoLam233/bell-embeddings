import BellEmbeddings.Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Independent-copy path and single-share readout

The source-copy routing and the pointwise disagreement argument below do not
restrict the dimension of a source or the cardinality of a classical hidden
variable. The finite sample space in the estimates represents the **observable
label table**, not the underlying state space.
-/

noncomputable section
namespace BellEmbeddings.Readout

open scoped BigOperators

section Routing

/-- The copy at a recipient before a missing site is 0, otherwise 1. The
value at the missing site is immaterial; that site has no share of the source. -/
def copyIndex (hole i : ℕ) : Fin 2 := if i < hole then 0 else 1

/-- Consecutive recipients of the same source never see different copies. -/
theorem copyIndex_adjacent (i hole : ℕ) (hj : i + 1 ≠ hole) :
    copyIndex hole i = copyIndex hole (i + 1) := by
  by_cases h : i < hole
  · have h' : i + 1 < hole := by omega
    simp [copyIndex, h, h']
  · have h' : ¬ i + 1 < hole := by omega
    simp [copyIndex, h, h']

/-- If both endpoints are recipients, the missing site lies strictly between
them, so both endpoints of this non-designated source see different copies. -/
theorem copyIndex_endpoints (hole n : ℕ) (h₀ : 0 < hole) (hn : hole < n) :
    copyIndex hole 0 ≠ copyIndex hole n := by
  have h : ¬ n < hole := by omega
  simp [copyIndex, h₀, h]

/-- Maximality and absence of duplicate supports give the missing recipient,
for **every** enumeration of the designated support. -/
theorem exists_missing_index {V J : Type*} [DecidableEq V]
    {supports : Finset (Finset V)} {s h : Finset V}
    (hh : h ∈ supports) (hne : h ≠ s)
    (hmax : ∀ t ∈ supports, s ⊆ t → t = s)
    (e : J ≃ {v // v ∈ s}) :
    ∃ j : J, (e j).val ∉ h := by
  classical
  by_contra! hall
  apply hne
  apply hmax h hh
  intro v hv
  have eqv := e.apply_symm_apply (⟨v, hv⟩ : {v // v ∈ s})
  simpa only [eqv] using (hall (e.symm ⟨v, hv⟩))

end Routing

section Path

variable {A Ω : Type*} [DecidableEq A]

/-- The real-valued indicator of unequal labels. -/
def mismatch (a b : A) : ℝ := if a = b then 0 else 1

theorem mismatch_triangle (a b c : A) :
    mismatch a c ≤ mismatch a b + mismatch b c := by
  by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;>
    simp_all [mismatch]

/-- Pointwise path union bound. It includes paths of zero length and repeated
labels, and is independent of the ordering chosen for the source. -/
theorem mismatch_path (x : ℕ → A) (n : ℕ) :
    mismatch (x 0) (x n) ≤
      ∑ i ∈ Finset.range n, mismatch (x i) (x (i+1)) := by
  induction n with
  | zero => simp [mismatch]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (mismatch_triangle (x 0) (x n) (x (n+1))).trans
      (add_le_add ih (le_refl _))

/-- An expectation on observed outcomes. We do not need mass normalization
in order to prove the following two inequalities. -/
def average [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ ω, w ω * f ω

theorem average_mono [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    average w f ≤ average w g := by
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (hw ω)

/-- The first inequality in (3.1) for any jointly realized copy path. -/
theorem average_mismatch_path [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (x : Ω → ℕ → A) (n : ℕ) :
    average w (fun ω => mismatch (x ω 0) (x ω n)) ≤
      ∑ i ∈ Finset.range n, average w (fun ω => mismatch (x ω i) (x ω (i+1))) := by
  calc
    _ ≤ average w (fun ω => ∑ i ∈ Finset.range n, mismatch (x ω i) (x ω (i+1))) :=
      average_mono w hw (fun ω => mismatch_path (x ω) n)
    _ = _ := by
      simp only [average, Finset.mul_sum]
      exact Finset.sum_comm

/-- Indicator of disagreement anywhere on the original recipient list. -/
noncomputable def discord (x : ℕ → A) (n : ℕ) : ℝ := by
  classical
  exact if ∀ i ≤ n, x i = x 0 then 0 else 1

theorem mismatch_le_discord (x : ℕ → A) {i n : ℕ} (hi : i < n) :
    mismatch (x i) (x (i+1)) ≤ discord x n := by
  classical
  by_cases h : ∀ j ≤ n, x j = x 0
  · have heq : x i = x (i+1) :=
      (h i (by omega)).trans (h (i+1) (by omega)).symm
    rw [discord, if_pos h]
    simp [mismatch, heq]
  · by_cases heq : x i = x (i+1) <;> simp [mismatch, discord, h, heq]

/-- Exact coefficient, without an additive slack: with `n+1` recipients there
are `n` summands and each is bounded by the actual disagreement probability. -/
theorem sum_average_mismatch_le [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (x : Ω → ℕ → A) (n : ℕ) :
    (∑ i ∈ Finset.range n, average w (fun ω => mismatch (x ω i) (x ω (i+1)))) ≤
      (n : ℝ) * average w (fun ω => discord (x ω) n) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, average w (fun ω => discord (x ω) n) :=
      Finset.sum_le_sum fun i hi => average_mono w hw
        (fun ω => mismatch_le_discord (x ω) (Finset.mem_range.mp hi))
    _ = _ := by simp

end Path


section Matrices

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {I J O : Type*} [Fintype I] [Fintype J]

/-- The ordinary (unnormalized) partial trace over the second factor. -/
def partialTraceAux (M : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  ∑ j : J, M.submatrix (fun i : I => (i,j)) (fun i : I => (i,j))

@[simp] theorem partialTraceAux_apply (M : Matrix (I × J) (I × J) ℂ) (i i' : I) :
    partialTraceAux M i i' = ∑ j, M (i,j) (i',j) := by
  simp [partialTraceAux, Matrix.sum_apply, Matrix.submatrix_apply]

theorem partialTraceAux_posSemidef {M : Matrix (I × J) (I × J) ℂ}
    (h : M.PosSemidef) : (partialTraceAux M).PosSemidef :=
  Matrix.posSemidef_sum _ (fun j _ => h.submatrix (fun i : I => (i,j)))

theorem partialTraceAux_sum [Fintype O] (M : O → Matrix (I × J) (I × J) ℂ) :
    (∑ o, partialTraceAux (M o)) = partialTraceAux (∑ o, M o) := by
  ext i i'
  simp only [Matrix.sum_apply, partialTraceAux_apply]
  exact Finset.sum_comm

theorem partialTraceAux_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    partialTraceAux (A ⊗ₖ B) = B.trace • A := by
  ext i i'
  simp [Matrix.trace, Matrix.kronecker_apply, ← Finset.mul_sum, mul_comm]

/-- Trace duality tested with an arbitrary complex matrix. This stronger form
works on off-diagonal spectator blocks as well as on density matrices. -/
theorem trace_mul_partialTraceAux [DecidableEq J]
    (W : Matrix I I ℂ) (E : Matrix (I × J) (I × J) ℂ) :
    (W * partialTraceAux E).trace = ((W ⊗ₖ (1 : Matrix J J ℂ)) * E).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceAux_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_comm

variable [DecidableEq I] [DecidableEq J]

private theorem exists_gram_factor {η : Matrix J J ℂ} (h : η.PosSemidef) :
    ∃ B : Matrix J J ℂ, η = Bᴴ * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

/-- A fixed factor of the auxiliary state. It is chosen only from η, never from
the recipient ordering, never from a choice of missing site. -/
private def gramFactor (η : Matrix J J ℂ) (h : η.PosSemidef) : Matrix J J ℂ :=
  Classical.choose (exists_gram_factor h)

private theorem gramFactor_spec (η : Matrix J J ℂ) (h : η.PosSemidef) :
    (gramFactor η h)ᴴ * gramFactor η h = η :=
  (Classical.choose_spec (exists_gram_factor h)).symm

/-- Physical readout of a joint effect after supplying an auxiliary state.
No inverse, faithful state, or postselection is required. Since its trace
against every matrix is specified below, any Gram factor gives the same map. -/
def effectReadout (η : Matrix J J ℂ) (h : η.PosSemidef)
    (E : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  let K := (1 : Matrix I I ℂ) ⊗ₖ gramFactor η h
  partialTraceAux (K * E * Kᴴ)

theorem effectReadout_posSemidef (η : Matrix J J ℂ) (hη : η.PosSemidef)
    {E : Matrix (I × J) (I × J) ℂ} (hE : E.PosSemidef) :
    (effectReadout η hη E).PosSemidef :=
  partialTraceAux_posSemidef (hE.mul_mul_conjTranspose_same _)

theorem effectReadout_one (η : Matrix J J ℂ) (hη : η.PosSemidef) (htr : η.trace = 1) :
    effectReadout η hη (1 : Matrix (I × J) (I × J) ℂ) = 1 := by
  simp only [effectReadout, mul_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, partialTraceAux_kronecker]
  rw [Matrix.trace_mul_comm, gramFactor_spec, htr, one_smul]

theorem effectReadout_sum [Fintype O] (η : Matrix J J ℂ) (hη : η.PosSemidef)
    (E : O → Matrix (I × J) (I × J) ℂ) :
    (∑ o, effectReadout η hη (E o)) = effectReadout η hη (∑ o, E o) := by
  dsimp only [effectReadout]
  rw [partialTraceAux_sum, Matrix.mul_sum, Matrix.sum_mul]

theorem effectReadout_sum_one [Fintype O] (η : Matrix J J ℂ) (hη : η.PosSemidef)
    (htr : η.trace = 1) (E : O → Matrix (I × J) (I × J) ℂ) (hc : ∑ o, E o = 1) :
    (∑ o, effectReadout η hη (E o)) = 1 := by
  rw [effectReadout_sum, hc, effectReadout_one η hη htr]

/-- Feeding η into an effect is exactly dual to tensoring by η, tested against
any complex matrix, not just Hermitian traces or product-basis probabilities. -/
theorem trace_mul_effectReadout (W : Matrix I I ℂ) (η : Matrix J J ℂ)
    (hη : η.PosSemidef) (E : Matrix (I × J) (I × J) ℂ) :
    (W * effectReadout η hη E).trace = ((W ⊗ₖ η) * E).trace := by
  let B := gramFactor η hη
  let K := (1 : Matrix I I ℂ) ⊗ₖ B
  change (W * partialTraceAux (K * E * Kᴴ)).trace = _
  rw [trace_mul_partialTraceAux]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle]
  simp only [K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, mul_one, B, gramFactor_spec]


/-- Bundle the physical partial expectation into a complete POVM. -/
def readoutPOVM [Fintype O] (η : DensityMatrix J) (P : POVM (I × J) O) : POVM I O where
  effect := fun o => effectReadout η.matrix η.positive (P.effect o)
  positive := fun o => effectReadout_posSemidef _ _ (P.positive o)
  complete := effectReadout_sum_one _ _ η.trace_one _ P.complete

end Matrices


section ClassicalCopies

open MeasureTheory

variable {S : Type*} [Fintype S] {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]
variable (μ : ∀ s, Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)]

/-- One copy selected separately for each independent source. This is not a
mixture conditioned on the observed outcomes; the wire choice is deterministic. -/
def selectClassical (flag : S → Bool) (z : ∀ s, Ω s × Ω s) : ∀ s, Ω s :=
  fun s => if flag s then (z s).2 else (z s).1

/-- The selected hidden profile has the original joint law, even for completely
arbitrary measurable hidden-variable types. -/
theorem measurePreserving_selectClassical (flag : S → Bool) :
    MeasurePreserving (selectClassical (Ω := Ω) flag)
      (Measure.pi (fun s => (μ s).prod (μ s))) (Measure.pi μ) := by
  refine measurePreserving_pi (fun s => (μ s).prod (μ s)) μ
    (f := fun s (w : Ω s × Ω s) => if flag s then w.2 else w.1) ?_
  intro s
  cases he : flag s <;> simp only [he, Bool.false_eq_true, decide_false, ite_false, ite_true]
  · exact measurePreserving_fst
  · exact measurePreserving_snd

/-- A directly applicable change-of-variables form for bounded stochastic
responses; no source density or regular conditional probability is assumed. -/
theorem integral_selectClassical (flag : S → Bool) (f : (∀ s, Ω s) → ℝ) (hf : Measurable f) :
    (∫ z, f (selectClassical flag z) ∂(Measure.pi fun s => (μ s).prod (μ s))) =
    ∫ z, f z ∂(Measure.pi μ) := by
  let h := measurePreserving_selectClassical μ flag
  simpa only [h.map_eq] using (integral_map h.aemeasurable
    (hf.aestronglyMeasurable : AEStronglyMeasurable f
      ((Measure.pi fun s => (μ s).prod (μ s)).map (selectClassical flag)))).symm


/-- Rebracket the two independent profiles as one pair of independent draws
at every source. Valid on any finite collection of arbitrary measurable
spaces; independence is proved on the appropriate generating rectangles. -/
theorem measurePreserving_zipCopies :
    MeasurePreserving
      (fun z : (∀ s, Ω s) × (∀ s, Ω s) => fun s => (z.1 s, z.2 s))
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi fun s => (μ s).prod (μ s)) := by
  let zip := fun z : (∀ s, Ω s) × (∀ s, Ω s) => fun s => (z.1 s, z.2 s)
  have hm : Measurable zip := measurable_pi_iff.mpr fun s =>
    ((measurable_pi_apply s).comp measurable_fst).prodMk
      ((measurable_pi_apply s).comp measurable_snd)
  refine ⟨hm, (Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod)
    (fun s => (μ s).toFiniteSpanningSetsIn.prod (μ s).toFiniteSpanningSetsIn) ?_).symm⟩
  intro t ht
  choose a ha b hb hprod using ht
  have he (s : S) : t s = a s ×ˢ b s := (hprod s).symm
  have hpre : zip ⁻¹' (Set.univ.pi t) = (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext z
    simp [zip, Set.mem_univ_pi, he, forall_and]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi (fun s => (he s).symm ▸ (ha s).prod (hb s))),
    hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  simp [he]


variable [DecidableEq S]

theorem measurable_updateProfile (s : S) :
    Measurable (fun p : Ω s × (∀ s, Ω s) => Function.update p.2 s p.1) := by
  apply measurable_pi_iff.mpr
  intro t
  by_cases h : t = s
  · subst t; simpa using (measurable_fst : Measurable (Prod.fst : Ω s × (∀ i, Ω i) → Ω s))
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply t).comp measurable_snd

/-- A fresh hidden profile in which just one source is held in common with
another. This gives the endpoint law on completely arbitrary measurable
source spaces, without using regular conditional distributions. -/
theorem copiedEndpoint_integral (s : S) (U R : (∀ i, Ω i) → ℝ)
    (hU : Measurable U) (hR : Measurable R)
    (bU : ∀ x, 0 ≤ U x ∧ U x ≤ 1) (bR : ∀ x, 0 ≤ R x ∧ R x ≤ 1) :
    (∫ z : (∀ s, Ω s × Ω s),
      U (fun i => (z i).1) * R (Function.update (fun i => (z i).2) s (z s).1)
      ∂(Measure.pi fun i => (μ i).prod (μ i))) =
    ∫ x, U x * (∫ y, R (Function.update y s (x s)) ∂(Measure.pi μ)) ∂(Measure.pi μ) := by
  let P := Measure.pi μ
  let F := fun z : (∀ i, Ω i × Ω i) =>
    U (fun i => (z i).1) * R (Function.update (fun i => (z i).2) s (z s).1)
  let zip := fun z : (∀ i, Ω i) × (∀ i, Ω i) => fun i => (z.1 i, z.2 i)
  have hF : Measurable F :=
    (hU.comp (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i))).mul
    (hR.comp ((measurable_updateProfile s).comp
      ((measurable_fst.comp (measurable_pi_apply s)).prodMk
        (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)))))
  let hp := measurePreserving_zipCopies μ
  have hr : (∫ z, F z ∂(Measure.pi fun i => (μ i).prod (μ i))) =
      ∫ z, F (zip z) ∂(P.prod P) := by
    simpa only [hp.map_eq] using integral_map hp.aemeasurable
      (hF.aestronglyMeasurable : AEStronglyMeasurable F ((P.prod P).map zip))
  have hi : Integrable (fun z => F (zip z)) (P.prod P) := by
    apply (integrable_const (1 : ℝ)).mono' (hF.comp hp.measurable).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    change ‖U z.1 * R (Function.update z.2 s (z.1 s))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bU _).1 (bR _).1)]
    exact mul_le_one₀ (bU _).2 (bR _).1 (bR _).2
  change (∫ z, F z ∂_) = _
  rw [hr, integral_prod _ hi]
  congr 1
  funext x
  exact integral_const_mul (μ := P) (U x) (fun y => R (Function.update y s (x s)))

end ClassicalCopies

section Cores

open Matrix
open scoped Kronecker ComplexOrder

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

/-- Tensor of party effects in precisely the source-major coordinates used
by QuantumModel.stateMatrix. -/
def incidEffect (dim : S → V → ℕ)
    (M : ∀ v, Matrix (PartyBasis dim v) (PartyBasis dim v) ℂ) :
    Matrix (GlobalBasis dim) (GlobalBasis dim) ℂ :=
  fun i j => ∏ v, M v (fun s => i s v) (fun s => j s v)

/-- Sum over all unobserved outcomes by weighting each individual local effect.
The formula is for the actual network's matrices and arbitrary complex test
weights, not abstract joint laws equipped with marginal axioms. -/
theorem weighted_effect_sum (q : QuantumModel H O) (g : ∀ v, O v → ℂ) :
    (∑ o : Outcomes O, (∏ v, g v (o v)) • q.effectMatrix o) =
    incidEffect q.dim (fun v => ∑ a, g v a • (q.measure v).effect a) := by
  ext i j
  simp only [incidEffect, QuantumModel.effectMatrix, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem weighted_trace_sum (q : QuantumModel H O) (g : ∀ v, O v → ℂ) :
    (∑ o : Outcomes O, (∏ v, g v (o v)) * (q.stateMatrix * q.effectMatrix o).trace) =
    (q.stateMatrix * incidEffect q.dim (fun v => ∑ a, g v a • (q.measure v).effect a)).trace := by
  rw [← weighted_effect_sum, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o _
  simp [Matrix.mul_smul, Matrix.trace_smul]

/-- Product of source states after each source basis has already been split
into the factors at retained and discarded parties. -/
def splitState {A B : S → Type*} (M : ∀ s, Matrix (A s × B s) (A s × B s) ℂ) :
    Matrix ((∀ s, A s) × (∀ s, B s)) ((∀ s, A s) × (∀ s, B s)) ℂ :=
  fun i j => ∏ s, M s (i.1 s, i.2 s) (j.1 s, j.2 s)

/-- Tracing *all* unobserved shares of independently prepared sources
is exactly the tensor product of the individual source marginals. -/
theorem partialTraceAux_splitState {A B : S → Type*}
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (M : ∀ s, Matrix (A s × B s) (A s × B s) ℂ) (i j : ∀ s, A s) :
    partialTraceAux (splitState M) i j = ∏ s, partialTraceAux (M s) (i s) (j s) := by
  simp only [partialTraceAux_apply, splitState]
  exact (Fintype.prod_sum (fun (s : S) (b : B s) => M s (i s, b) (j s, b))).symm


/-- Canonical coordinate permutation that groups the observed components
of each source first and the discarded components second. -/
def splitCoordinates {X A B : S → Type*} (e : ∀ s, X s ≃ A s × B s) :
    (∀ s, X s) ≃ (∀ s, A s) × (∀ s, B s) where
  toFun x := (fun s => (e s (x s)).1, fun s => (e s (x s)).2)
  invFun x := fun s => (e s).symm (x.1 s, x.2 s)
  left_inv x := funext fun s => (e s).symm_apply_apply _
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> funext s <;> simp

theorem trace_submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I I ℂ) (e : J ≃ I) : (M.submatrix e e).trace = M.trace :=
  e.sum_comp (fun i => M i i)

/-- Born contraction with an arbitrary retained effect on a source-by-source
splitting of the actual quantum preparation. Traced-out inputs are not modeled
by a postulate: both the partial trace and product of reductions are computed. -/
theorem retainedState_expectation (q : QuantumModel H O) {A B : S → Type*}
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] [∀ s, DecidableEq (B s)]
    (e : ∀ s, SourceBasis q.dim s ≃ A s × B s)
    (C : Matrix (∀ s,A s) (∀ s,A s) ℂ) :
    (q.stateMatrix * (C ⊗ₖ (1 : Matrix (∀ s,B s) (∀ s,B s) ℂ)).submatrix
      (splitCoordinates e) (splitCoordinates e)).trace =
    ((Matrix.of (fun (i j : ∀ s,A s) => ∏ s,
        partialTraceAux ((q.state s).matrix.submatrix (e s).symm (e s).symm) (i s) (j s))) *
      C).trace := by
  let T := splitState fun s => (q.state s).matrix.submatrix (e s).symm (e s).symm
  let Z := splitCoordinates e
  have hstate : q.stateMatrix = T.submatrix Z Z := by
    ext i j
    simp [T, Z, splitState, splitCoordinates, Matrix.submatrix_apply, QuantumModel.stateMatrix]
  have hred : Matrix.of (fun (i j : ∀ s,A s) => ∏ s,
        partialTraceAux ((q.state s).matrix.submatrix (e s).symm (e s).symm) (i s) (j s)) =
      partialTraceAux T := by
    ext i j
    exact (partialTraceAux_splitState _ i j).symm
  rw [hred, hstate, Matrix.submatrix_mul_equiv _ _ _ Z _, trace_submatrix_equiv,
    Matrix.trace_mul_comm T _, ← trace_mul_partialTraceAux, Matrix.trace_mul_comm]


/-- Source coordinates retained when forgetting a chosen set of parties. -/
abbrev AtParties (dim : S → V → ℕ) (p : V → Prop) (s : S) :=
  (v : {v // p v}) → Fin (dim s v)

def cutCoordinates (dim : S → V → ℕ) (p : V → Prop) [DecidablePred p] (s : S) :
    SourceBasis dim s ≃ AtParties dim p s × AtParties dim (fun v => ¬p v) s :=
  Equiv.piEquivPiSubtypeProd p (fun v => Fin (dim s v))

/-- Tensor of the retained measurements in the compressed source-major basis. -/
def retainedEffect (dim : S → V → ℕ) (p : V → Prop) [DecidablePred p]
    (D : ∀ v : {v // p v}, Matrix (PartyBasis dim v.1) (PartyBasis dim v.1) ℂ) :
    Matrix (∀ s, AtParties dim p s) (∀ s, AtParties dim p s) ℂ :=
  fun i j => ∏ v : {v // p v}, D v (fun s => i s v) (fun s => j s v)

theorem incidEffect_retained (dim : S → V → ℕ) (p : V → Prop) [DecidablePred p]
    (D : ∀ v : {v // p v}, Matrix (PartyBasis dim v.1) (PartyBasis dim v.1) ℂ) :
    incidEffect dim (fun v => if hv : p v then D ⟨v,hv⟩ else 1) =
    ((retainedEffect dim p D) ⊗ₖ (1 : Matrix
      (∀ s, AtParties dim (fun v => ¬p v) s) (∀ s, AtParties dim (fun v => ¬p v) s) ℂ)).submatrix
      (splitCoordinates (cutCoordinates dim p)) (splitCoordinates (cutCoordinates dim p)) := by
  ext i j
  simp only [incidEffect]
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  have hdrop (v : {v // ¬p v}) : ¬p v.1 := v.2
  simp only [Subtype.property, hdrop, dite_true, dite_false]
  change (∏ v : {v // p v}, D v (fun s => i s v) (fun s => j s v)) *
    (∏ v : {v // ¬p v}, (1 : Matrix (PartyBasis dim v.1) (PartyBasis dim v.1) ℂ)
      (fun s => i s v) (fun s => j s v)) = _
  congr 1
  change (∏ v : {v // ¬p v}, (1 : Matrix (PartyBasis dim v.1) (PartyBasis dim v.1) ℂ)
      (fun s => i s v) (fun s => j s v)) =
    (1 : Matrix (∀ s, AtParties dim (fun v => ¬p v) s) (∀ s, AtParties dim (fun v => ¬p v) s) ℂ)
      (fun s v => i s v) (fun s v => j s v)
  simp only [Matrix.one_apply, Fintype.prod_boole, funext_iff]
  congr 1
  exact propext forall_comm

/-- The genuine retained-party Born law applied to arbitrary retained
matrices. This is the network step that precedes comparing the copied and
original source marginals on an adjacent pair or on the two endpoints. -/
theorem retained_party_born (q : QuantumModel H O) (p : V → Prop) [DecidablePred p]
    (D : ∀ v : {v // p v}, Matrix (PartyBasis q.dim v.1) (PartyBasis q.dim v.1) ℂ) :
    (q.stateMatrix * incidEffect q.dim (fun v => if hv : p v then D ⟨v,hv⟩ else 1)).trace =
    ((Matrix.of (fun (i j : ∀ s, AtParties q.dim p s) => ∏ s,
        partialTraceAux ((q.state s).matrix.submatrix (cutCoordinates q.dim p s).symm
          (cutCoordinates q.dim p s).symm) (i s) (j s))) * retainedEffect q.dim p D).trace := by
  rw [incidEffect_retained]
  exact retainedState_expectation q _ _


theorem trace_partialTraceAux {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix (I × J) (I × J) ℂ) : (partialTraceAux M).trace = M.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

/-- State on the first subsystem obtained from a true bipartite state. -/
def marginalLeft {I J : Type*} [Fintype I] [Fintype J] (ρ : DensityMatrix (I × J)) :
    DensityMatrix I where
  matrix := partialTraceAux ρ.matrix
  positive := partialTraceAux_posSemidef ρ.positive
  trace_one := (trace_partialTraceAux _).trans ρ.trace_one

/-- Coordinate change of the basis does not alter positivity or normalization. -/
def reindexState {I J : Type*} [Fintype I] [Fintype J]
    (ρ : DensityMatrix I) (e : J ≃ I) : DensityMatrix J where
  matrix := ρ.matrix.submatrix e e
  positive := ρ.positive.submatrix _
  trace_one := (trace_submatrix_equiv ρ.matrix e).trans ρ.trace_one

/-- The quantum state produced by using different independent source copies
for two disjoint groups of its recipients and discarding the unused shares.
This is a concrete density matrix, not a constraint on hypothetical pair laws. -/
def decoupleState {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    (ρ : DensityMatrix X) (e : X ≃ I × J) : DensityMatrix X :=
  let L := marginalLeft (reindexState ρ e.symm)
  let R := marginalLeft (reindexState ρ ((Equiv.prodComm J I).trans e.symm))
  let T : DensityMatrix (I × J) :=
    { matrix := L.matrix ⊗ₖ R.matrix,
      positive := L.positive.kronecker R.positive,
      trace_one := by rw [Matrix.trace_kronecker, L.trace_one, R.trace_one, one_mul] }
  reindexState T e

/-- Legal auxiliary experiment on the very same finite network: run every
original measurement unchanged and decouple only the non-designated sources,
at their chosen holes. An ordering is merely a way to specify these cuts. -/
def copiedQuantumModel (q : QuantumModel H O) (primary : S) (left : S → V → Prop)
    [∀ s, DecidablePred (left s)] : QuantumModel H O :=
  { q with state := fun s => if s = primary then q.state s
    else decoupleState (q.state s) (cutCoordinates q.dim (left s) s) }

@[simp] theorem copiedQuantumModel_primary (q : QuantumModel H O) (s : S)
    (left : S → V → Prop) [∀ t, DecidablePred (left t)] :
    (copiedQuantumModel q s left).state s = q.state s := by simp [copiedQuantumModel] <;> rfl

open MeasureTheory

variable {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]

/-- Direct classical auxiliary experiment with two independent samples per
source. The primary source need only choose the same copy at every recipient;
the second sample there is unused. -/
def copiedClassicalModel (C : ClassicalModel H O Ω) (flag : V → S → Bool) :
    ClassicalModel H O (fun s => Ω s × Ω s) where
  sourceLaw := fun s => (C.sourceLaw s).prod (C.sourceLaw s)
  sourceLaw_probability := by
    letI := C.sourceLaw_probability
    exact fun _ => inferInstance
  response := fun v z => C.response v (fun s => if flag v s.1 then (z s).2 else (z s).1)
  response_table := fun v z => C.response_table v _
  response_measurable := by
    intro v o
    apply (C.response_measurable v o).comp (measurable_pi_iff.mpr ?_)
    intro s
    cases hf : flag v s.1 <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true]
    · exact measurable_fst.comp (measurable_pi_apply s)
    · exact measurable_snd.comp (measurable_pi_apply s)

/-- Integrate the actual stochastic kernels after summing only the specified
local events. With the full event at an omitted party, its factor is 1. -/
theorem classical_rectangle (C : ClassicalModel H O Ω) (F : ∀ v, Finset (O v)) :
    (∑ o ∈ Fintype.piFinset F, C.law o) =
    ∫ z, ∏ v, ∑ a ∈ F v, C.response v (fun s => z s.1) a ∂(Measure.pi C.sourceLaw) := by
  change (∑ o ∈ _, ∫ z, C.conditionalLaw z o ∂(Measure.pi C.sourceLaw)) = _
  rw [← integral_finsetSum _ (fun o _ => C.conditionalLaw_integrable o)]
  congr 1
  funext z
  exact (Finset.prod_univ_sum _ _).symm


/-- Whenever all participating occurrences of every source use a common
wire, the *entire joint law* on these test parties is unchanged. The remaining
parties are summed out and impose no restriction on their wire choices. -/
theorem classical_copied_rectangle_of_common
    (C : ClassicalModel H O Ω) (flag : V → S → Bool) (common : S → Bool)
    (F : ∀ v, Finset (O v))
    (hc : ∀ v, F v ≠ Finset.univ → ∀ s : H.Incident v, flag v s.1 = common s.1) :
    (∑ o ∈ Fintype.piFinset F, (copiedClassicalModel C flag).law o) =
      ∑ o ∈ Fintype.piFinset F, C.law o := by
  classical
  letI := C.sourceLaw_probability
  rw [classical_rectangle, classical_rectangle]
  let f := fun z : (∀ s, Ω s) => ∏ v, ∑ a ∈ F v, C.response v (fun s => z s.1) a
  have hf : Measurable f := Finset.univ.measurable_fun_prod fun v _ =>
    (F v).measurable_fun_sum fun a _ =>
      (C.response_measurable v a).comp (measurable_pi_iff.mpr fun s => measurable_pi_apply s.1)
  change _ = ∫ z, f z ∂(Measure.pi C.sourceLaw)
  rw [← integral_selectClassical C.sourceLaw common f hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  apply Finset.prod_congr rfl
  intro v _
  by_cases hv : F v = Finset.univ
  · rw [hv, ((copiedClassicalModel C flag).response_table v _).2, (C.response_table v _).2]
  · have heq : (fun s : H.Incident v =>
          if flag v s.1 then (z s.1).2 else (z s.1).1) =
        fun s : H.Incident v => selectClassical common z s.1 := by
      funext s; simp [selectClassical, hc v hv s]
    change (∑ a ∈ F v, C.response v _ a) = _
    rw [heq]

/-- Copy routing as a Boolean selector (true = second copy). -/
def pathFlag (primary : S) (pos : V → ℕ) (hole : S → ℕ) (v : V) (s : S) : Bool :=
  if s = primary then false else decide (hole s ≤ pos v)

theorem classical_adjacent_rect (C : ClassicalModel H O Ω)
    (primary : S) (pos : V → ℕ) (hole : S → ℕ) (u v : V)
    (hv : pos v = pos u + 1)
    (hmiss : ∀ s : H.Incident v, s.1 ≠ primary → pos v ≠ hole s.1)
    (F : ∀ w, Finset (O w)) (hF : ∀ w, F w ≠ Finset.univ → w = u ∨ w = v) :
    (∑ o ∈ Fintype.piFinset F, (copiedClassicalModel C (pathFlag primary pos hole)).law o) =
      ∑ o ∈ Fintype.piFinset F, C.law o := by
  apply classical_copied_rectangle_of_common C _ (pathFlag primary pos hole u)
  intro w hw s
  rcases hF w hw with hwu | hwv
  · subst w; rfl
  · subst w
    by_cases hsp : s.1 = primary
    · simp [pathFlag, hsp]
    · have hn := hmiss s hsp
      have hiff : hole s.1 ≤ pos v ↔ hole s.1 ≤ pos u := by omega
      simp [pathFlag, hsp, hiff]

/-- Stochastic readout kernel obtained by filling the other source variables
with independent draws from their true laws, holding only the selected value.
Defined on **every** hidden-source value, including null fibers. -/
def classicalReadout (C : ClassicalModel H O Ω) (s : S) (r : V) (a : O r) (ξ : Ω s) : ℝ :=
  ∫ z, C.response r (fun t => Function.update z s ξ t.1) a ∂(Measure.pi C.sourceLaw)

private theorem measurable_readout_integrand (C : ClassicalModel H O Ω)
    (s : S) (r : V) (a : O r) :
    Measurable (fun p : Ω s × (∀ s, Ω s) =>
      C.response r (fun t => Function.update p.2 s p.1 t.1) a) := by
  apply (C.response_measurable r a).comp (measurable_pi_iff.mpr ?_)
  intro t
  rcases t with ⟨t,ht⟩
  by_cases h : t = s
  · subst t; simpa using (measurable_fst : Measurable (Prod.fst : Ω s × (∀ s, Ω s) → Ω s))
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply t).comp
      (measurable_snd : Measurable (Prod.snd : Ω s × (∀ s, Ω s) → (∀ s, Ω s)))

theorem classicalReadout_measurable (C : ClassicalModel H O Ω) (s : S) (r : V) (a : O r) :
    Measurable (classicalReadout C s r a) := by
  letI := C.sourceLaw_probability
  exact (measurable_readout_integrand C s r a).stronglyMeasurable.integral_prod_right'.measurable

theorem classicalReadout_table (C : ClassicalModel H O Ω) (s : S) (r : V) (ξ : Ω s) :
    IsTable (fun a => classicalReadout C s r a ξ) := by
  letI := C.sourceLaw_probability
  constructor
  · intro a; exact integral_nonneg fun z => (C.response_table r _).1 a
  · unfold classicalReadout
    have hint (a : O r) : Integrable (fun z : (∀ t, Ω t) =>
        C.response r (fun t => Function.update z s ξ t.1) a) (Measure.pi C.sourceLaw) := by
      apply (integrable_const (1 : ℝ)).mono'
        ((measurable_readout_integrand C s r a).comp measurable_prodMk_left).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun z => by
        change ‖C.response r (fun t => Function.update z s ξ t.1) a‖ ≤ (1 : ℝ)
        rw [Real.norm_eq_abs, abs_of_nonneg ((C.response_table r _).1 a)]
        exact (C.response_table r _).le_one a
    rw [← integral_finsetSum _ (fun a _ => hint a)]
    simp [(fun z : (∀ t, Ω t) => (C.response_table r (fun t => Function.update z s ξ t.1)).2)]


/-- Replace only the reporter's measurement, using a genuine one-source kernel
with its own finite output tuple. A label can then be read by coarse-graining
this entire tuple; the replacement is independent of the recipient ordering. -/
def readoutClassicalModel (C : ClassicalModel H O Ω) (s : S) (r : V) (hs : r ∈ H.support s) :
    ClassicalModel H O Ω where
  sourceLaw := C.sourceLaw
  sourceLaw_probability := C.sourceLaw_probability
  response := fun v z a => if hv : v = r then
    classicalReadout C s v a (z ⟨s,hv.symm ▸ hs⟩) else C.response v z a
  response_table := by
    intro v z
    by_cases hv : v = r
    · subst v; simpa using classicalReadout_table C s r (z ⟨s,hs⟩)
    · simpa [hv] using C.response_table v z
  response_measurable := by
    intro v a
    by_cases hv : v = r
    · subst v
      simp only [dite_eq_left rfl]
      exact (classicalReadout_measurable C s r a).comp (measurable_pi_apply (⟨s, hs⟩ : H.Incident r))
    · simpa [hv] using C.response_measurable v a

theorem classical_pair_rectangle (C : ClassicalModel H O Ω) (u r : V) (hne : u ≠ r)
    (F : ∀ v, Finset (O v)) (hF : ∀ v, v ≠ u → v ≠ r → F v = Finset.univ) :
    (∑ o ∈ Fintype.piFinset F, C.law o) =
      ∫ z, (∑ a ∈ F u, C.response u (fun t => z t.1) a) *
        (∑ a ∈ F r, C.response r (fun t => z t.1) a) ∂(Measure.pi C.sourceLaw) := by
  classical
  rw [classical_rectangle]
  apply integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  rw [← Finset.prod_subset (Finset.subset_univ ({u,r} : Finset V)) ?_]
  · simp [hne]
  · intro v _ hv
    have hd := hF v (by aesop) (by aesop)
    rw [hd]
    exact (C.response_table _ _).2


/-- Probability of a finite output event at one local kernel, lifted to the
full source profile without enlarging the party's information. -/
def localEvent (C : ClassicalModel H O Ω) (v : V) (F : Finset (O v)) (z : ∀ s, Ω s) : ℝ :=
  ∑ a ∈ F, C.response v (fun t => z t.1) a

theorem localEvent_measurable (C : ClassicalModel H O Ω) (v : V) (F : Finset (O v)) :
    Measurable (localEvent C v F) :=
  F.measurable_fun_sum fun a _ =>
    (C.response_measurable v a).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

theorem localEvent_range (C : ClassicalModel H O Ω) (v : V) (F : Finset (O v)) (z : ∀ s, Ω s) :
    0 ≤ localEvent C v F z ∧ localEvent C v F z ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => (C.response_table v _).1 _
  · apply (Finset.sum_le_univ_sum_of_nonneg fun a => (C.response_table v _).1 _).trans
    rw [(C.response_table _ _).2]

theorem classicalReadout_event (C : ClassicalModel H O Ω) (s : S) (v : V) (F : Finset (O v))
    (ξ : Ω s) :
    (∑ a ∈ F, classicalReadout C s v a ξ) =
      ∫ z, localEvent C v F (Function.update z s ξ) ∂(Measure.pi C.sourceLaw) := by
  letI := C.sourceLaw_probability
  unfold classicalReadout localEvent
  rw [← integral_finsetSum]
  intro a _
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_readout_integrand C s v a).comp measurable_prodMk_left).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  change ‖C.response v (fun t => Function.update z s ξ t.1) a‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg ((C.response_table v _).1 a)]
  exact (C.response_table v _).le_one a

/-- The physical endpoint table of a path of copied independent classical
sources equals the table measured by the original party and the one-share
readout in the original network. All *full* output rectangle probabilities
are preserved, not merely a selected scalar mismatch. -/
theorem classical_endpoint_rectangle (C : ClassicalModel H O Ω) (s : S) (u r : V)
    (hne : u ≠ r) (hs : r ∈ H.support s) (flag : V → S → Bool)
    (hu : ∀ t : H.Incident u, flag u t.1 = false)
    (hr : ∀ t : H.Incident r, flag r t.1 = decide (t.1 ≠ s))
    (F : ∀ v, Finset (O v)) (hF : ∀ v, v ≠ u → v ≠ r → F v = Finset.univ) :
    (∑ o ∈ Fintype.piFinset F, (copiedClassicalModel C flag).law o) =
      ∑ o ∈ Fintype.piFinset F, (readoutClassicalModel C s r hs).law o := by
  classical
  letI := C.sourceLaw_probability
  rw [classical_pair_rectangle _ u r hne F hF, classical_pair_rectangle _ u r hne F hF]
  have hleft (z : ∀ t, Ω t × Ω t) :
      (fun t : H.Incident u => if flag u t.1 then (z t.1).2 else (z t.1).1) =
      (fun t : H.Incident u => (z t.1).1) := by funext t; simp [hu t]
  have hright (z : ∀ t, Ω t × Ω t) :
      (fun t : H.Incident r => if flag r t.1 then (z t.1).2 else (z t.1).1) =
      (fun t : H.Incident r => Function.update (fun i => (z i).2) s (z s).1 t.1) := by
    funext t
    rcases t with ⟨t,ht⟩
    by_cases hts : t = s
    · subst t; simp [hr ⟨s,ht⟩]
    · simp [hr ⟨t,ht⟩, hts, Function.update_of_ne hts]
  simp only [copiedClassicalModel, readoutClassicalModel, dite_eq_right hne, dite_true,
    hleft, hright, classicalReadout_event]
  exact copiedEndpoint_integral C.sourceLaw s (localEvent C u (F u)) (localEvent C r (F r))
    (localEvent_measurable ..) (localEvent_measurable ..)
    (localEvent_range C u (F u)) (localEvent_range C r (F r))


/-- Finite pushforward of arbitrary real weights. -/
def pushMass {Z A : Type*} [Fintype Z] [DecidableEq A] (w : Z → ℝ) (f : Z → A) (a : A) : ℝ :=
  ∑ z, if f z = a then w z else 0

theorem average_pushMass {Z A : Type*} [Fintype Z] [Fintype A] [DecidableEq A] (w : Z → ℝ)
    (f : Z → A) (g : A → ℝ) :
    average w (fun z => g (f z)) = average (pushMass w f) g := by
  simp only [average, pushMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Cylinder fixing the two labelled output coordinates. -/
def labelRect {A : Type*} [DecidableEq A] (L : ∀ v, O v → A) (u r : V) (a b : A)
    (v : V) : Finset (O v) :=
  Finset.univ.filter fun o => (v = u → L v o = a) ∧ (v = r → L v o = b)

theorem labelRect_full {A : Type*} [DecidableEq A] (L : ∀ v, O v → A) (u r : V) (a b : A)
    (v : V) (hu : v ≠ u) (hr : v ≠ r) : labelRect L u r a b v = Finset.univ := by
  simp [labelRect, hu, hr]

theorem mem_pi_labelRect {A : Type*} [DecidableEq A] (L : ∀ v, O v → A)
    (u r : V) (a b : A) (o : Outcomes O) :
    o ∈ Fintype.piFinset (labelRect L u r a b) ↔ L u (o u) = a ∧ L r (o r) = b := by
  simp only [Fintype.mem_piFinset, labelRect, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨(h u).1 rfl, (h r).2 rfl⟩
  · intro h v; exact ⟨fun h' => h' ▸ h.1, fun h' => h' ▸ h.2⟩

theorem pushMass_pair_labelRect {A : Type*} [DecidableEq A] (L : ∀ v, O v → A)
    (u r : V) (a b : A) (p : Outcomes O → ℝ) :
    pushMass p (fun o => (L u (o u), L r (o r))) (a,b) =
      ∑ o ∈ Fintype.piFinset (labelRect L u r a b), p o := by
  classical
  have hset : Fintype.piFinset (labelRect L u r a b) = Finset.univ.filter
      (fun o : Outcomes O => (L u (o u), L r (o r)) = (a,b)) := by
    ext o
    rw [mem_pi_labelRect]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  rw [hset, Finset.sum_filter]
  rfl

/-- Equality of actual joint rectangle tables transports every two-label test. -/
theorem pair_test_eq_of_rect {A : Type*} [Fintype A] [DecidableEq A]
    (L : ∀ v, O v → A) (u r : V) (p q : Outcomes O → ℝ)
    (hpq : ∀ a b : A, (∑ o ∈ Fintype.piFinset (labelRect L u r a b), p o) =
      ∑ o ∈ Fintype.piFinset (labelRect L u r a b), q o)
    (g : A → A → ℝ) :
    average p (fun o => g (L u (o u)) (L r (o r))) =
      average q (fun o => g (L u (o u)) (L r (o r))) := by
  let f := fun o : Outcomes O => (L u (o u), L r (o r))
  have h : pushMass p f = pushMass q f := by
    funext ⟨a,b⟩; exact (pushMass_pair_labelRect L u r a b p).trans <|
      (hpq a b).trans (pushMass_pair_labelRect L u r a b q).symm
  exact (average_pushMass p f (fun ab => g ab.1 ab.2)).trans
    ((congrArg (fun w => average w (fun ab : A × A => g ab.1 ab.2)) h).trans
      (average_pushMass q f (fun ab => g ab.1 ab.2)).symm)

/-- Enumerate recipients at the first n+1 natural indices only. -/
def pathVertex {n : ℕ} {s : Finset V} (e : Fin (n+1) ≃ s) (i : ℕ) : V :=
  (e ⟨min i n, by omega⟩).1

theorem pathVertex_mem {n : ℕ} {s : Finset V} (e : Fin (n+1) ≃ s) (i : ℕ) :
    pathVertex e i ∈ s := (e ⟨min i n, by omega⟩).2

def pathPos {n : ℕ} {s : Finset V} (e : Fin (n+1) ≃ s) (v : V) : ℕ :=
  if hv : v ∈ s then (e.symm ⟨v,hv⟩).val else 0

@[simp] theorem pos_pathVertex {n : ℕ} {s : Finset V} (e : Fin (n+1) ≃ s) (i : ℕ)
    (hi : i ≤ n) : pathPos e (pathVertex e i) = i := by
  rw [pathPos, dif_pos (pathVertex_mem e i)]
  change (e.symm (e ⟨min i n, by omega⟩)).val = i
  simp [Nat.min_eq_left hi]

/-- Every nondesignated source misses an actual path index by maximality. -/
theorem exists_geometry {n : ℕ} (s : S) (e : Fin (n+1) ≃ H.support s)
    (maximal : ∀ t ≠ s, ¬ H.support s ⊆ H.support t) :
    ∃ hole : S → ℕ,
      (∀ t, hole t ≤ n) ∧ (∀ t ≠ s, pathVertex e (hole t) ∉ H.support t) := by
  classical
  have hm : ∀ t ≠ s, ∃ i : Fin (n+1), (e i).1 ∉ H.support t := by
    intro t hts
    by_contra! hall
    apply maximal _ hts
    intro v hv
    simpa using hall (e.symm ⟨v,hv⟩)
  let h := fun t => if ht : t = s then (0 : Fin (n+1)) else (hm t ht).choose
  refine ⟨fun t => (h t).val, fun t => Nat.le_of_lt_succ (h t).isLt, ?_⟩
  intro t ht
  have hle : (h t).val ≤ n := by have := (h t).isLt; omega
  change (e ⟨min (h t).val n, _⟩).1 ∉ H.support t
  have hid : (⟨min (h t).val n, by omega⟩ : Fin (n+1)) = h t := Fin.ext (Nat.min_eq_left hle)
  rw [hid]
  simpa [h, ht] using (hm t ht).choose_spec

/-- Classical single-share setting readout: the output kernel does not depend
on the ordering or holes; both inequalities and the reporter marginal hold. -/
theorem classical_singleShare_readout {A : Type*} [Fintype A] [DecidableEq A]
    (C : ClassicalModel H O Ω) (s : S) (maximal : ∀ t ≠ s, ¬ H.support s ⊆ H.support t)
    {n : ℕ} (hn : 0 < n) (e : Fin (n+1) ≃ H.support s) (L : ∀ v, O v → A) :
    let path := pathVertex e
    let measured := readoutClassicalModel C s (path n) (pathVertex_mem e n)
    let labels := fun (o : Outcomes O) (i : ℕ) => L (path i) (o (path i))
    (∀ b : A, average measured.law (fun o => if labels o n = b then 1 else 0) =
        average C.law (fun o => if labels o n = b then 1 else 0)) ∧
    (average measured.law (fun o => mismatch (labels o 0) (labels o n)) ≤
       ∑ i ∈ Finset.range n, average C.law (fun o => mismatch (labels o i) (labels o (i+1)))) ∧
    ((∑ i ∈ Finset.range n, average C.law (fun o => mismatch (labels o i) (labels o (i+1)))) ≤
       (n : ℝ) * average C.law (fun o => discord (labels o) n)) := by
  classical
  dsimp only
  obtain ⟨hole, hle, hmiss⟩ := exists_geometry s e maximal
  let path := pathVertex e
  let pos := pathPos e
  let Ls := fun (o : Outcomes O) i => L (path i) (o (path i))
  let flag := pathFlag s pos hole
  let K := copiedClassicalModel C flag
  let D := readoutClassicalModel C s (path n) (pathVertex_mem e n)
  have hpos (i : ℕ) (hi : i ≤ n) : pos (path i) = i := pos_pathVertex e i hi
  have hne : path 0 ≠ path n := by
    intro he
    have h := congrArg pos he
    rw [hpos 0 (by omega), hpos n (by omega)] at h
    omega
  have hleft (t : H.Incident (path 0)) : flag (path 0) t.1 = false := by
    by_cases h : t.1 = s
    · simp [flag, pathFlag, h]
    · have hx : hole t.1 ≠ 0 := by
        intro he
        have hn' := hmiss t.1 h
        rw [he] at hn'
        exact hn' t.2
      have hgt : ¬hole t.1 ≤ 0 := by omega
      simp [flag, pathFlag, h, hpos 0 (by omega), hgt]
  have hright (t : H.Incident (path n)) : flag (path n) t.1 = decide (t.1 ≠ s) := by
    by_cases h : t.1 = s <;> simp [flag, pathFlag, h, hpos n (by omega), hle]
  have endTest (g : A → A → ℝ) :
      average K.law (fun o => g (Ls o 0) (Ls o n)) = average D.law (fun o => g (Ls o 0) (Ls o n)) := by
    apply pair_test_eq_of_rect L (path 0) (path n) K.law D.law _ g
    intro a b
    exact classical_endpoint_rectangle C s (path 0) (path n) hne (pathVertex_mem e n)
      flag hleft hright _ (labelRect_full L (path 0) (path n) a b)
  have reporter (b : A) : average K.law (fun o => if Ls o n = b then 1 else 0) =
      average C.law (fun o => if Ls o n = b then 1 else 0) := by
    apply pair_test_eq_of_rect L (path n) (path n) K.law C.law _ (fun _ a => if a = b then 1 else 0)
    intro a b
    apply classical_copied_rectangle_of_common C flag (flag (path n))
    intro w hw t
    by_cases h : w = path n
    · subst w; rfl
    · exact False.elim (hw (labelRect_full _ _ _ _ _ w h h))
  have adj (i : ℕ) (hi : i < n) : average K.law (fun o => mismatch (Ls o i) (Ls o (i+1))) =
      average C.law (fun o => mismatch (Ls o i) (Ls o (i+1))) := by
    apply pair_test_eq_of_rect L (path i) (path (i+1)) K.law C.law _ mismatch
    intro a b
    apply classical_adjacent_rect C s pos hole (path i) (path (i+1))
    · rw [hpos _ (by omega), hpos _ (by omega)]
    · intro t ht he
      rw [hpos _ (by omega)] at he
      have hm := hmiss t.1 ht
      rw [← he] at hm
      exact hm t.2
    · intro w hw
      by_contra! h
      exact hw (labelRect_full _ _ _ _ _ w h.1 h.2)
  refine ⟨fun b => (endTest (fun _ a => if a = b then 1 else 0)).symm.trans (reporter b), ?_, ?_⟩
  · calc
      average D.law (fun o => mismatch (Ls o 0) (Ls o n)) =
        average K.law (fun o => mismatch (Ls o 0) (Ls o n)) := (endTest mismatch).symm
      _ ≤ _ := average_mismatch_path K.law K.law_isTable.1 Ls n
      _ = _ := Finset.sum_congr rfl (fun i hi => adj i (Finset.mem_range.mp hi))
  · exact sum_average_mismatch_le C.law C.law_isTable.1 Ls n

end Cores



section QuantumTests
open Matrix
open scoped Kronecker ComplexOrder
variable {W : Type*} [Fintype W] [DecidableEq W] {X : W → Type*}

def piTensor (F : ∀ w, Matrix (X w) (X w) ℂ) : Matrix (∀ w,X w) (∀ w,X w) ℂ :=
  fun i j => ∏ w, F w (i w) (j w)

theorem piTensor_one [∀ w, DecidableEq (X w)] :
    piTensor (fun w => (1 : Matrix (X w) (X w) ℂ)) = 1 := by
  ext i j
  simp [piTensor, Matrix.one_apply, Fintype.prod_boole, funext_iff]

theorem piTensor_single [∀ w, DecidableEq (X w)] (i j : ∀ w, X w) :
    piTensor (fun w => Matrix.single (i w) (j w) (1 : ℂ)) = Matrix.single i j 1 := by
  ext i' j'
  simp [piTensor, Matrix.single, Fintype.prod_boole, funext_iff, forall_and]

/-- Product probes separate *all* matrices, including entangled states. -/
theorem eq_of_piTensor_tests [∀ w, Fintype (X w)]
    {M N : Matrix (∀ w,X w) (∀ w,X w) ℂ}
    (ht : ∀ F : ∀ w, Matrix (X w) (X w) ℂ, (M * piTensor F).trace = (N * piTensor F).trace) :
    M = N := by
  classical
  ext i j
  simpa [piTensor_single, Matrix.trace_mul_single] using ht
    (fun w => Matrix.single (j w) (i w) (1 : ℂ))

theorem piTensor_split (p : W → Prop) [DecidablePred p] (F : ∀ w, Matrix (X w) (X w) ℂ) :
    piTensor F =
    ((piTensor (fun w : {w // p w} => F w)) ⊗ₖ piTensor (fun w : {w // ¬p w} => F w)).submatrix
      (Equiv.piEquivPiSubtypeProd p X) (Equiv.piEquivPiSubtypeProd p X) := by
  ext i j
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun w => F w (i w) (j w))).symm

theorem trace_pullback_test {K L : Type*} [Fintype K] [Fintype L]
    (ρ : Matrix K K ℂ) (e : K ≃ L) (E : Matrix L L ℂ) :
    (ρ * E.submatrix e e).trace = ((ρ.submatrix e.symm e.symm) * E).trace := by
  have hρ : ρ = (ρ.submatrix e.symm e.symm).submatrix e e := by ext i j; simp
  conv_lhs => rw [hρ, Matrix.submatrix_mul_equiv _ _ _ e _, trace_submatrix_equiv]

theorem marginalLeft_test {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    [DecidableEq J] (ρ : DensityMatrix K) (e : K ≃ I × J) (A : Matrix I I ℂ) :
    (ρ.matrix * (A ⊗ₖ (1 : Matrix J J ℂ)).submatrix e e).trace =
      ((marginalLeft (reindexState ρ e.symm)).matrix * A).trace := by
  rw [trace_pullback_test, Matrix.trace_mul_comm _ _, ← trace_mul_partialTraceAux, Matrix.trace_mul_comm]
  rfl

theorem marginalRight_test {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    [DecidableEq I] (ρ : DensityMatrix K) (e : K ≃ I × J) (B : Matrix J J ℂ) :
    (ρ.matrix * ((1 : Matrix I I ℂ) ⊗ₖ B).submatrix e e).trace =
      ((marginalLeft (reindexState ρ ((Equiv.prodComm J I).trans e.symm))).matrix * B).trace := by
  let e' := e.trans (Equiv.prodComm I J)
  have he : ((1 : Matrix I I ℂ) ⊗ₖ B).submatrix e e =
      (B ⊗ₖ (1 : Matrix I I ℂ)).submatrix e' e' := by
    ext i j; exact mul_comm _ _
  rw [he, marginalLeft_test]
  rfl

theorem decoupleState_prod_test {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    (ρ : DensityMatrix K) (e : K ≃ I × J) (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    ((decoupleState ρ e).matrix * (A ⊗ₖ B).submatrix e e).trace =
      ((marginalLeft (reindexState ρ e.symm)).matrix * A).trace *
      ((marginalLeft (reindexState ρ ((Equiv.prodComm J I).trans e.symm))).matrix * B).trace := by
  let L := marginalLeft (reindexState ρ e.symm)
  let R := marginalLeft (reindexState ρ ((Equiv.prodComm J I).trans e.symm))
  change (((L.matrix ⊗ₖ R.matrix).submatrix e e) * (A ⊗ₖ B).submatrix e e).trace = _
  rw [Matrix.submatrix_mul_equiv _ _ _ e _, trace_submatrix_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]

theorem decoupleState_left_test {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    [DecidableEq J] (ρ : DensityMatrix K) (e : K ≃ I × J) (A : Matrix I I ℂ) :
    ((decoupleState ρ e).matrix * (A ⊗ₖ (1 : Matrix J J ℂ)).submatrix e e).trace =
      (ρ.matrix * (A ⊗ₖ (1 : Matrix J J ℂ)).submatrix e e).trace := by
  rw [decoupleState_prod_test, marginalLeft_test, mul_one, DensityMatrix.trace_one, mul_one]

theorem decoupleState_right_test {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    [DecidableEq I] (ρ : DensityMatrix K) (e : K ≃ I × J) (B : Matrix J J ℂ) :
    ((decoupleState ρ e).matrix * ((1 : Matrix I I ℂ) ⊗ₖ B).submatrix e e).trace =
      (ρ.matrix * ((1 : Matrix I I ℂ) ⊗ₖ B).submatrix e e).trace := by
  rw [decoupleState_prod_test, marginalRight_test, mul_one, DensityMatrix.trace_one, one_mul]

theorem decouple_piTensor_preserves [∀ w, Fintype (X w)] [∀ w, DecidableEq (X w)]
    (ρ : DensityMatrix (∀ w,X w)) (p : W → Prop) [DecidablePred p]
    (F : ∀ w, Matrix (X w) (X w) ℂ)
    (side : (∀ w, ¬p w → F w = 1) ∨ (∀ w, p w → F w = 1)) :
    ((decoupleState ρ (Equiv.piEquivPiSubtypeProd p X)).matrix * piTensor F).trace =
      (ρ.matrix * piTensor F).trace := by
  rw [piTensor_split p F]
  rcases side with h | h
  · have he : (fun w : {w // ¬p w} => F w.1) = fun w : {w // ¬p w} => (1 : Matrix (X w.1) (X w.1) ℂ) :=
      funext fun w => h w w.2
    rw [he, piTensor_one, decoupleState_left_test]
  · have he : (fun w : {w // p w} => F w.1) = fun w : {w // p w} => (1 : Matrix (X w.1) (X w.1) ℂ) :=
      funext fun w => h w w.2
    rw [he, piTensor_one, decoupleState_right_test]

end QuantumTests

section QuantumRestriction
open Matrix
open scoped Kronecker ComplexOrder
variable {W : Type*} [Fintype W] [DecidableEq W] {X : W → Type*}
variable [∀ w, Fintype (X w)] [∀ w, DecidableEq (X w)]

def maskTest (p : W → Prop) [DecidablePred p] (F : ∀ w : {w // p w}, Matrix (X w) (X w) ℂ)
    (w : W) : Matrix (X w) (X w) ℂ :=
  if h : p w then F ⟨w,h⟩ else 1

theorem maskTest_split (p : W → Prop) [DecidablePred p] (F : ∀ w : {w // p w}, Matrix (X w) (X w) ℂ) :
    piTensor (maskTest p F) = ((piTensor F) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix
      (Equiv.piEquivPiSubtypeProd p X) (Equiv.piEquivPiSubtypeProd p X) := by
  rw [piTensor_split p]
  have h1 : (fun w : {w // p w} => maskTest p F w.1) = F := by
    funext w; simp [maskTest, w.2]
  have h2 : (fun w : {w // ¬p w} => maskTest p F w.1) = fun w : {w // ¬p w} => (1 : Matrix (X w.1) (X w.1) ℂ) := by
    funext w; simp [maskTest, w.2]
  rw [h1, h2, piTensor_one]

theorem matrix_single_one_subsingleton {I : Type*} [DecidableEq I] [Subsingleton I] (i j : I) :
    Matrix.single i j (1 : ℂ) = 1 := by
  ext a b
  simp [Matrix.single, Matrix.one_apply, Subsingleton.elim a i, Subsingleton.elim b j,
    Subsingleton.elim i j]

def restriction (p : W → Prop) [DecidablePred p] (ρ : DensityMatrix (∀ w, X w)) :=
  marginalLeft (reindexState ρ (Equiv.piEquivPiSubtypeProd p X).symm)

theorem restriction_test (p : W → Prop) [DecidablePred p] (ρ : DensityMatrix (∀ w, X w))
    (F : ∀ w : {w // p w}, Matrix (X w) (X w) ℂ) :
    ((restriction p ρ).matrix * piTensor F).trace = (ρ.matrix * piTensor (maskTest p F)).trace := by
  rw [maskTest_split, marginalLeft_test]
  rfl

/-- Retained absent shares on the opposite side are one-dimensional and need
no extra hypotheses beyond the original network's dimension rule. -/
theorem decouple_restriction (p l : W → Prop) [DecidablePred p] [DecidablePred l]
    (ρ : DensityMatrix (∀ w, X w))
    (side : (∀ w, p w → ¬l w → Subsingleton (X w)) ∨ (∀ w, p w → l w → Subsingleton (X w))) :
    (restriction p (decoupleState ρ (Equiv.piEquivPiSubtypeProd l X))).matrix =
      (restriction p ρ).matrix := by
  classical
  ext i j
  let F := fun w : {w // p w} => Matrix.single (j w) (i w) (1 : ℂ)
  have he : (piTensor F) = Matrix.single j i 1 := piTensor_single j i
  have hside : (∀ w, ¬l w → maskTest p F w = 1) ∨ (∀ w, l w → maskTest p F w = 1) := by
    rcases side with h | h
    · left; intro w hw
      by_cases hp : p w
      · letI := h w hp hw
        simpa [maskTest,hp,F] using matrix_single_one_subsingleton (j ⟨w,hp⟩) (i ⟨w,hp⟩)
      · simp [maskTest,hp]
    · right; intro w hw
      by_cases hp : p w
      · letI := h w hp hw
        simpa [maskTest,hp,F] using matrix_single_one_subsingleton (j ⟨w,hp⟩) (i ⟨w,hp⟩)
      · simp [maskTest,hp]
  have h := (restriction_test p (decoupleState ρ (Equiv.piEquivPiSubtypeProd l X)) F).trans
    ((decouple_piTensor_preserves ρ l (maskTest p F) hside).trans (restriction_test p ρ F).symm)
  simpa [he, Matrix.trace_mul_single] using h

end QuantumRestriction

section QuantumCells
open Matrix
open scoped Kronecker ComplexOrder
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

theorem quantum_rectangle (q : QuantumModel H O) (F : ∀ v, Finset (O v)) :
    (∑ o ∈ Fintype.piFinset F, q.law o) = (q.stateMatrix *
      incidEffect q.dim (fun v => ∑ a ∈ F v, (q.measure v).effect a)).trace.re := by
  have he : (∑ o ∈ Fintype.piFinset F, q.effectMatrix o) =
      incidEffect q.dim (fun v => ∑ a ∈ F v, (q.measure v).effect a) := by
    ext i j
    simp only [Matrix.sum_apply, QuantumModel.effectMatrix, incidEffect]
    exact (Finset.prod_univ_sum F (fun v a => (q.measure v).effect a (fun t => i t v) (fun t => j t v))).symm
  rw [← he, Matrix.mul_sum, Matrix.trace_sum]
  simp [QuantumModel.law]

theorem retained_quantum_rectangle (q : QuantumModel H O) (p : V → Prop) [DecidablePred p]
    (F : ∀ v, Finset (O v)) (hF : ∀ v, ¬p v → F v = Finset.univ) :
    (∑ o ∈ Fintype.piFinset F, q.law o) =
      ((Matrix.of (fun (i j : ∀ s, AtParties q.dim p s) => ∏ s,
        (restriction p (q.state s)).matrix (i s) (j s))) *
        retainedEffect q.dim p (fun v => ∑ a ∈ F v, (q.measure v.1).effect a)).trace.re := by
  rw [quantum_rectangle]
  have hloc : (fun v => ∑ a ∈ F v, (q.measure v).effect a) =
      fun v => if hv : p v then (∑ a ∈ F v, (q.measure v).effect a) else 1 := by
    funext v
    by_cases hv : p v
    · simp [hv]
    · simp [hv, hF v hv, (q.measure v).complete]
  rw [hloc]
  exact congrArg Complex.re (retained_party_born q p (fun v => ∑ a ∈ F v.1, (q.measure v.1).effect a))

theorem quantum_copied_rectangle_of_common (q : QuantumModel H O) (primary : S)
    (left : S → V → Prop) [∀ t, DecidablePred (left t)] (p : V → Prop) [DecidablePred p]
    (F : ∀ v, Finset (O v)) (hF : ∀ v, ¬p v → F v = Finset.univ)
    (common : ∀ t ≠ primary, (∀ v, p v → v ∈ H.support t → left t v) ∨
      (∀ v, p v → v ∈ H.support t → ¬left t v)) :
    (∑ o ∈ Fintype.piFinset F, (copiedQuantumModel q primary left).law o) =
      ∑ o ∈ Fintype.piFinset F, q.law o := by
  classical
  rw [retained_quantum_rectangle _ p F hF, retained_quantum_rectangle _ p F hF]
  let K := copiedQuantumModel q primary left
  have he (t : S) : (restriction p (K.state t)).matrix = (restriction p (q.state t)).matrix := by
    by_cases ht : t = primary
    · subst t; rw [show K.state primary = q.state primary from copiedQuantumModel_primary ..]; rfl
    · change (restriction p (if t = primary then q.state t else
        decoupleState (q.state t) (cutCoordinates q.dim (left t) t))).matrix = _
      rw [ite_eq_right ht]
      apply decouple_restriction
      have hsub (v : V) (hn : v ∉ H.support t) : Subsingleton (Fin (q.dim t v)) := by
        rw [q.dim_absent t v hn]; infer_instance
      rcases common t ht with h | h
      · left; intro v hv hside; exact hsub v (fun hm => hside (h v hv hm))
      · right; intro v hv hside; exact hsub v (fun hm => (h v hv hm) hside)
  change ((Matrix.of (fun (i j : ∀ s, AtParties q.dim p s) => ∏ s,
      (restriction p (K.state s)).matrix (i s) (j s))) * _).trace.re = _
  simp_rw [he]
  rfl
end QuantumCells

section QuantumWireTools
open Matrix
open scoped Kronecker ComplexOrder

variable {W : Type*} [Fintype W] [DecidableEq W] {X : W → Type*}
variable [∀ w, Fintype (X w)] [∀ w, DecidableEq (X w)]

/-- Include just one coordinate observable with identity everywhere else. -/
def wireAt (v : W) (A : Matrix (X v) (X v) ℂ) (w : W) : Matrix (X w) (X w) ℂ :=
  Function.update (fun w => (1 : Matrix (X w) (X w) ℂ)) v A w

@[simp] theorem wireAt_self (v : W) (A : Matrix (X v) (X v) ℂ) : wireAt v A v = A := by
  simp [wireAt]

theorem wireAt_other (v w : W) (h : w ≠ v) (A : Matrix (X v) (X v) ℂ) : wireAt v A w = 1 := by
  simp [wireAt,Function.update_of_ne h]

theorem product_at_compl {M : Type*} [CommMonoid M] (v : W) (f : W → M) :
    (∏ w, f w) = f v * ∏ w : {w // w ≠ v}, f w := by
  exact Fintype.prod_eq_mul_prod_subtype_ne f v


theorem piTensor_wireAt (v : W) (A : Matrix (X v) (X v) ℂ) :
    piTensor (wireAt v A) = (A ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (Equiv.piSplitAt v X) (Equiv.piSplitAt v X) := by
  ext i j
  change (∏ w, wireAt v A w (i w) (j w)) = _
  rw [product_at_compl v, wireAt_self]
  have h (w : {w // w ≠ v}) : wireAt v A w.1 = 1 := wireAt_other _ _ w.2 A
  simp only [h,Matrix.submatrix_apply,Matrix.kronecker_apply,Equiv.piSplitAt_apply,Matrix.one_apply,
    Fintype.prod_boole,funext_iff]

def wireMarginal (v : W) (ρ : DensityMatrix (∀ w,X w)) : DensityMatrix (X v) :=
  marginalLeft (reindexState ρ (Equiv.piSplitAt v X).symm)

theorem wireMarginal_test (ρ : DensityMatrix (∀ w,X w)) (v : W) (A : Matrix (X v) (X v) ℂ) :
    (ρ.matrix * piTensor (wireAt v A)).trace = ((wireMarginal v ρ).matrix * A).trace := by
  rw [piTensor_wireAt, marginalLeft_test]
  rfl

def tensorDensity (ρ : ∀ w, DensityMatrix (X w)) : DensityMatrix (∀ w, X w) where
  matrix := piTensor fun w => (ρ w).matrix
  positive := posSemidef_entryProd Finset.univ (fun w => (ρ w).matrix.submatrix
    (fun i : ∀ w, X w => i w) (fun i : ∀ w, X w => i w)) (fun w => (ρ w).positive.submatrix _)
  trace_one := by
    change (∑ i : ∀ w,X w, ∏ w, (ρ w).matrix (i w) (i w)) = 1
    rw [← Fintype.prod_sum (fun w (x : X w) => (ρ w).matrix x x)]
    change (∏ w, (ρ w).matrix.trace) = 1
    simp [fun w => (ρ w).trace_one]

/-- Two separated product probes on independent copies factor exactly. -/
theorem decouple_piTensor_factor (ρ : DensityMatrix (∀ w, X w)) (p : W → Prop) [DecidablePred p]
    (F G : ∀ w, Matrix (X w) (X w) ℂ)
    (hF : ∀ w, ¬p w → F w = 1) (hG : ∀ w, p w → G w = 1) :
    ((decoupleState ρ (Equiv.piEquivPiSubtypeProd p X)).matrix * piTensor (fun w => F w * G w)).trace =
      (ρ.matrix * piTensor F).trace * (ρ.matrix * piTensor G).trace := by
  let U := piTensor fun w : {w // p w} => F w.1
  let R := piTensor fun w : {w // ¬p w} => G w.1
  let e := Equiv.piEquivPiSubtypeProd p X
  have hF' : (fun w : {w // ¬p w} => F w.1) = fun w : {w // ¬p w} => (1 : Matrix (X w.1) (X w.1) ℂ) :=
    funext fun w => hF w w.2
  have hG' : (fun w : {w // p w} => G w.1) = fun w : {w // p w} => (1 : Matrix (X w.1) (X w.1) ℂ) :=
    funext fun w => hG w w.2
  have hL : (fun w : {w // p w} => F w.1 * G w.1) = fun w : {w // p w} => F w.1 := by
    funext w; rw [hG w w.2, mul_one]
  have hR : (fun w : {w // ¬p w} => F w.1 * G w.1) = fun w : {w // ¬p w} => G w.1 := by
    funext w; rw [hF w w.2, one_mul]
  rw [piTensor_split p (fun w => F w * G w), hL, hR, decoupleState_prod_test,
    piTensor_split p F, hF', piTensor_one, marginalLeft_test, piTensor_split p G,
    hG', piTensor_one, marginalRight_test]

theorem effectReadout_single {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (η : DensityMatrix J) (a b : I × J) :
    effectReadout η.matrix η.positive (Matrix.single a b 1) =
      η.matrix b.2 a.2 • Matrix.single a.1 b.1 1 := by
  ext i j
  have he := trace_mul_effectReadout (Matrix.single j i 1) η.matrix η.positive (Matrix.single a b 1)
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_single, Matrix.trace_mul_single] at he
  simpa [Matrix.kronecker_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
    eq_comm, mul_ite, ite_mul, and_comm] using he

theorem effectReadout_linear {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (η : DensityMatrix J) : ∃ L : Matrix (I × J) (I × J) ℂ →ₗ[ℂ] Matrix I I ℂ,
      ∀ E, L E = effectReadout η.matrix η.positive E := by
  refine ⟨{ toFun := effectReadout η.matrix η.positive, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro E E'
    ext i j
    simp [effectReadout,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Finset.sum_add_distrib]
  · intro c E
    ext i j
    simp [effectReadout,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

end QuantumWireTools

section QuantumNetworkTools
open Matrix
open scoped Kronecker ComplexOrder
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

theorem network_product_test (q : QuantumModel H O)
    (E : ∀ (v : V) (s : S), Matrix (Fin (q.dim s v)) (Fin (q.dim s v)) ℂ) :
    (q.stateMatrix * incidEffect q.dim (fun v => piTensor (E v))).trace =
      ∏ s, ((q.state s).matrix * piTensor (fun v => E v s)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QuantumModel.stateMatrix,
    incidEffect, piTensor, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_comm (f := fun v s => E v s (j s v) (i s v)), Finset.prod_mul_distrib]

/-- Nuisance shares are in their actual product of one-party reduced states. -/
def quantumNuisance (q : QuantumModel H O) (s : S) (r : V) :
    DensityMatrix ((t : {t // t ≠ s}) → Fin (q.dim t.1 r)) :=
  tensorDensity fun t => wireMarginal r (q.state t.1)

/-- A fixed ordering-independent POVM on exactly one source share. -/
def quantumReadout (q : QuantumModel H O) (s : S) (r : V) :
    POVM (Fin (q.dim s r)) (O r) :=
  let e := Equiv.piSplitAt s (fun t => Fin (q.dim t r))
  readoutPOVM (quantumNuisance q s r) (Routing.reindexPOVM (q.measure r) e.symm)

def liftPOVM {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype A] (P : POVM I A) : POVM (I × J) A where
  effect a := P.effect a ⊗ₖ (1 : Matrix J J ℂ)
  positive a := (P.positive a).kronecker .one
  complete := by
    calc
      _ = (∑ a,(P.effect a)) ⊗ₖ (1 : Matrix J J ℂ) := by
        ext ⟨i,k⟩ ⟨j,l⟩
        simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]
      _ = 1 := by rw [P.complete, Matrix.one_kronecker_one]

def readoutQuantumModel (q : QuantumModel H O) (s : S) (r : V) : QuantumModel H O :=
  let d := Routing.reindexPOVM (liftPOVM (J := (t : {t // t ≠ s}) → Fin (q.dim t.1 r)) (quantumReadout q s r))
    (Equiv.piSplitAt s (fun t => Fin (q.dim t r)))
  { q with measure := Function.update q.measure r d }

def pathLeft (s : S) (pos : V → ℕ) (hole : S → ℕ) (t : S) (w : V) : Prop :=
  pathFlag s pos hole w t = false

instance (s : S) (pos : V → ℕ) (hole : S → ℕ) (t : S) : DecidablePred (pathLeft s pos hole t) :=
  fun w => inferInstanceAs (Decidable (pathFlag s pos hole w t = false))

theorem quantum_adjacent_rect (q : QuantumModel H O)
    (s : S) (pos : V → ℕ) (hole : S → ℕ) (u v : V)
    (hv : pos v = pos u + 1) (hmiss : ∀ t : H.Incident v, t.1 ≠ s → pos v ≠ hole t.1)
    (F : ∀ w, Finset (O w)) (hF : ∀ w, w ≠ u → w ≠ v → F w = Finset.univ) :
    (∑ o ∈ Fintype.piFinset F, (copiedQuantumModel q s (pathLeft s pos hole)).law o) =
      ∑ o ∈ Fintype.piFinset F, q.law o := by
  classical
  apply quantum_copied_rectangle_of_common q s _ (fun w => w = u ∨ w = v) F
  · intro w hw; exact hF w (fun h => hw (.inl h)) (fun h => hw (.inr h))
  · intro t ht
    have hagree (hm : v ∈ H.support t) : pathLeft s pos hole t v ↔ pathLeft s pos hole t u := by
      have h : pos v ≠ hole t := hmiss ⟨t,hm⟩ ht
      have eq : hole t ≤ pos v ↔ hole t ≤ pos u := by omega
      simp [pathLeft,pathFlag,ht,eq]
    by_cases h : pathLeft s pos hole t u
    · left; intro w hw hm
      rcases hw with he|he <;> subst w
      · exact h
      · exact (hagree hm).mpr h
    · right; intro w hw hm
      rcases hw with he|he <;> subst w
      · exact h
      · exact fun h' => h ((hagree hm).mp h')

end QuantumNetworkTools



section QuantumPairTools
open Matrix
open scoped Kronecker ComplexOrder
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

def entryLinear {I : Type*} (i j : I) : Matrix I I ℂ →ₗ[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bilinear functional of two arbitrary endpoint matrices, with the identity
inserted everywhere else. This permits a matrix-unit test without restricting
entangled measurements on the multiple inputs of either party. -/
def pairBorn (q : QuantumModel H O) (u r : V) :
    Matrix (PartyBasis q.dim u) (PartyBasis q.dim u) ℂ →ₗ[ℂ]
    Matrix (PartyBasis q.dim r) (PartyBasis q.dim r) ℂ →ₗ[ℂ] ℂ :=
  ∑ i : GlobalBasis q.dim, ∑ j : GlobalBasis q.dim,
    (q.stateMatrix i j * ∏ w ∈ (Finset.univ.erase u).erase r,
      (1 : Matrix (PartyBasis q.dim w) (PartyBasis q.dim w) ℂ) (fun s => j s w) (fun s => i s w)) •
    (entryLinear (fun s => j s u) (fun s => i s u)).smulRight
      (entryLinear (fun s => j s r) (fun s => i s r))

theorem pairProduct {M : Type*} [CommMonoid M] (u r : V) (h : u ≠ r) (f : V → M) :
    (∏ w, f w) = f u * f r * ∏ w ∈ (Finset.univ.erase u).erase r, f w := by
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hr : r ∈ (Finset.univ : Finset V).erase u := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ f hu, ← Finset.mul_prod_erase _ f hr, mul_assoc]

theorem pairBorn_trace (q : QuantumModel H O) (u r : V) (h : u ≠ r)
    (A : Matrix (PartyBasis q.dim u) (PartyBasis q.dim u) ℂ)
    (B : Matrix (PartyBasis q.dim r) (PartyBasis q.dim r) ℂ) :
    pairBorn q u r A B =
      (q.stateMatrix * incidEffect q.dim (fun w => wireAt u A w * wireAt r B w)).trace := by
  simp only [pairBorn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    entryLinear, LinearMap.coe_mk, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, incidEffect]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change (_ * _) * (A (fun s => j s u) (fun s => i s u) * B (fun s => j s r) (fun s => i s r)) =
    q.stateMatrix i j * ∏ w, (wireAt u A w * wireAt r B w) (fun s => j s w) (fun s => i s w)
  rw [pairProduct u r h (fun w => (wireAt u A w * wireAt r B w) (fun s => j s w) (fun s => i s w))]
  rw [wireAt_self,wireAt_self,wireAt_other r u h,wireAt_other u r h.symm,mul_one,one_mul]
  have he : (∏ w ∈ (Finset.univ.erase u).erase r, (wireAt u A w * wireAt r B w) (fun s => j s w) (fun s => i s w)) =
      ∏ w ∈ (Finset.univ.erase u).erase r, (1 : Matrix (PartyBasis q.dim w) (PartyBasis q.dim w) ℂ) (fun s => j s w) (fun s => i s w) := by
    apply Finset.prod_congr rfl; intro w hw
    rw [wireAt_other u w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
      wireAt_other r w (Finset.mem_erase.mp hw).1, one_mul]
  rw [he]
  ring

theorem pair_quantum_rectangle (q : QuantumModel H O) (u r : V) (hne : u ≠ r)
    (F : ∀ v, Finset (O v)) (hF : ∀ v, v ≠ u → v ≠ r → F v = Finset.univ) :
    (∑ o ∈ Fintype.piFinset F, q.law o) =
      (pairBorn q u r (∑ a ∈ F u,(q.measure u).effect a) (∑ b ∈ F r,(q.measure r).effect b)).re := by
  rw [quantum_rectangle,pairBorn_trace q u r hne]
  have he : (fun v => ∑ a ∈ F v, (q.measure v).effect a) =
      fun w => wireAt u (∑ a ∈ F u,(q.measure u).effect a) w * wireAt r (∑ b ∈ F r,(q.measure r).effect b) w := by
    funext v
    by_cases hu : v = u
    · subst v; simp [wireAt_other r u hne]
    by_cases hr : v = r
    · subst v; simp [wireAt_other u r hne.symm]
    simp [wireAt_other u v hu,wireAt_other r v hr,hF v hu hr,(q.measure v).complete]
  rw [he]

theorem piTensor_mul {W : Type*} [Fintype W] [DecidableEq W] {X : W → Type*} [∀ w,Fintype (X w)]
    (F G : ∀ w, Matrix (X w) (X w) ℂ) :
    piTensor (fun w => F w * G w) = piTensor F * piTensor G := by
  ext a b
  simp only [piTensor,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem wireAt_piTensor_site (q : QuantumModel H O) (u : V)
    (A : ∀ s, Matrix (Fin (q.dim s u)) (Fin (q.dim s u)) ℂ) (w : V) :
    piTensor (fun s => wireAt (X := fun v => Fin (q.dim s v)) u (A s) w) =
    wireAt (X := fun v => PartyBasis q.dim v) u (piTensor A) w := by
  by_cases h : w = u
  · subst w; simp
  · simp [wireAt_other _ _ h, piTensor_one]

theorem pairBorn_product (q : QuantumModel H O) (u r : V) (hne : u ≠ r)
    (A : ∀ s, Matrix (Fin (q.dim s u)) (Fin (q.dim s u)) ℂ)
    (B : ∀ s, Matrix (Fin (q.dim s r)) (Fin (q.dim s r)) ℂ) :
    pairBorn q u r (piTensor A) (piTensor B) = ∏ s,
      ((q.state s).matrix * piTensor (fun w =>
        wireAt (X := fun v => Fin (q.dim s v)) u (A s) w *
        wireAt (X := fun v => Fin (q.dim s v)) r (B s) w)).trace := by
  rw [pairBorn_trace q u r hne, ← network_product_test q]
  have he (w : V) : piTensor (fun s =>
      wireAt (X := fun v => Fin (q.dim s v)) u (A s) w * wireAt (X := fun v => Fin (q.dim s v)) r (B s) w) =
      wireAt u (piTensor A) w * wireAt r (piTensor B) w := by
    rw [piTensor_mul, wireAt_piTensor_site, wireAt_piTensor_site]
  simp_rw [he]

theorem linear_agrees_on_units {I Z : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Z] [Module ℂ Z] {f g : Matrix I I ℂ →ₗ[ℂ] Z}
    (h : ∀ i j, f (Matrix.single i j 1) = g (Matrix.single i j 1)) : f = g := by
  ext M : 1
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  congr! 2 with i hi j hj
  have he : Matrix.single i j (M i j) = (M i j) • Matrix.single i j (1 : ℂ) := by simp
  rw [he, map_smul, map_smul, h]

def submatrixLinear {I J : Type*} (e : J → I) : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ where
  toFun E := E.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kronIdentityLinear {I J : Type*} [DecidableEq J] :
    Matrix I I ℂ →ₗ[ℂ] Matrix (I × J) (I × J) ℂ where
  toFun E := E ⊗ₖ (1 : Matrix J J ℂ)
  map_add' _ _ := by ext i j; exact add_mul .. 
  map_smul' _ _ := by ext i j; exact mul_assoc .. 

def effectiveLiftL (q : QuantumModel H O) (s : S) (r : V) :
    Matrix (PartyBasis q.dim r) (PartyBasis q.dim r) ℂ →ₗ[ℂ]
    Matrix (PartyBasis q.dim r) (PartyBasis q.dim r) ℂ :=
  let e := Equiv.piSplitAt s (fun t => Fin (q.dim t r))
  let η := quantumNuisance q s r
  submatrixLinear e ∘ₗ kronIdentityLinear ∘ₗ (effectReadout_linear η).choose ∘ₗ submatrixLinear e.symm

theorem effectiveLift_apply (q : QuantumModel H O) (s : S) (r : V)
    (B : Matrix (PartyBasis q.dim r) (PartyBasis q.dim r) ℂ) :
    let e := Equiv.piSplitAt s (fun t => Fin (q.dim t r))
    let η := quantumNuisance q s r
    effectiveLiftL q s r B = ((effectReadout η.matrix η.positive (B.submatrix e.symm e.symm)) ⊗ₖ 1).submatrix e e := by
  dsimp only
  simp [effectiveLiftL, submatrixLinear, kronIdentityLinear, (effectReadout_linear _).choose_spec]; rfl

theorem reindexed_single {I J : Type*} [DecidableEq I] [DecidableEq J] (e : I ≃ J) (a b : I) :
    (Matrix.single a b (1 : ℂ)).submatrix e.symm e.symm = Matrix.single (e a) (e b) 1 := by
  ext i j
  simp [Matrix.single_apply, Equiv.eq_symm_apply]

theorem effectiveLift_unit (q : QuantumModel H O) (s : S) (r : V) (a b : PartyBasis q.dim r) :
    effectiveLiftL q s r (Matrix.single a b 1) =
      (∏ t : {t // t ≠ s}, (wireMarginal r (q.state t.1)).matrix (b t.1) (a t.1)) •
        piTensor (wireAt s (Matrix.single (a s) (b s) 1)) := by
  let e := Equiv.piSplitAt s (fun t => Fin (q.dim t r))
  rw [effectiveLift_apply,reindexed_single, effectReadout_single, piTensor_wireAt]
  ext i j
  change ((_ • Matrix.single _ _ (1 : ℂ)) (i s) (j s)) * _ = _ * (Matrix.single _ _ _ _ _ * _)
  exact mul_assoc _ _ _ 

theorem readoutQuantumModel_effect (q : QuantumModel H O) (s : S) (r : V) (a : O r) :
    ((readoutQuantumModel q s r).measure r).effect a = effectiveLiftL q s r ((q.measure r).effect a) := by
  rw [effectiveLift_apply]
  simp [readoutQuantumModel, quantumReadout, liftPOVM, Routing.reindexPOVM, readoutPOVM]

end QuantumPairTools
section QuantumEndpoint
open Matrix
open scoped Kronecker ComplexOrder
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

theorem wireAt_one {W : Type*} [DecidableEq W] {X : W → Type*} [∀ w,DecidableEq (X w)]
    (v w : W) : wireAt (X := X) v (1 : Matrix (X v) (X v) ℂ) w = 1 := by
  by_cases h : w = v
  · subst w; simp [wireAt]
  · simp [wireAt, Function.update_of_ne h]

set_option maxHeartbeats 600000 in
theorem copied_endpoint_born_units (q : QuantumModel H O) (s : S) (u r : V) (hne : u ≠ r)
    (l : S → V → Prop) [∀ t, DecidablePred (l t)]
    (hU : ∀ t ≠ s, u ∈ H.support t → l t u) (hR : ∀ t ≠ s, r ∈ H.support t → ¬l t r)
    (i j : PartyBasis q.dim u) (a b : PartyBasis q.dim r) :
    pairBorn (copiedQuantumModel q s l) u r (Matrix.single i j 1) (Matrix.single a b 1) =
      pairBorn q u r (Matrix.single i j 1) (effectiveLiftL q s r (Matrix.single a b 1)) := by
  classical
  let K := copiedQuantumModel q s l
  let U := fun t => Matrix.single (i t) (j t) (1 : ℂ)
  let R := fun t => Matrix.single (a t) (b t) (1 : ℂ)
  let D := wireAt (X := fun t => Fin (q.dim t r)) s (R s)
  let AA := fun t => wireAt (X := fun v => Fin (q.dim t v)) u (U t)
  let BB := fun t => wireAt (X := fun v => Fin (q.dim t v)) r (R t)
  let DD := fun t => wireAt (X := fun v => Fin (q.dim t v)) r (D t)
  let c := fun t => (wireMarginal r (q.state t)).matrix (b t) (a t)
  let σ : ∀ t, DensityMatrix (SourceBasis q.dim t) := fun t => K.state t
  let joint := fun t => ((σ t).matrix * piTensor (fun w => AA t w * BB t w)).trace
  let base := fun t => ((q.state t).matrix * piTensor (fun w => AA t w * DD t w)).trace
  have hs : joint s = base s := by
    change ((σ s).matrix * piTensor (fun w => AA s w * BB s w)).trace = _
    rw [show σ s = q.state s from copiedQuantumModel_primary ..]
    have he : D s = R s := wireAt_self .. 
    simp only [base,BB,DD,he]
  have hsub (t : S) (w : V) (h : w ∉ H.support t) : Subsingleton (Fin (q.dim t w)) := by
    rw [q.dim_absent t w h]; infer_instance
  have hsep (t : S) (ht : t ≠ s) : joint t = base t * c t := by
    have hUA (w : V) (hw : ¬l t w) : AA t w = 1 := by
      by_cases h : w = u
      · subst w
        letI := hsub t u (fun h => hw (hU t ht h))
        rw [show AA t u = U t from wireAt_self ..]
        exact matrix_single_one_subsingleton .. 
      · exact wireAt_other _ _ h _
    have hRB (w : V) (hw : l t w) : BB t w = 1 := by
      by_cases h : w = r
      · subst w
        letI := hsub t r (fun h => (hR t ht h) hw)
        rw [show BB t r = R t from wireAt_self ..]
        exact matrix_single_one_subsingleton .. 
      · exact wireAt_other _ _ h _
    have hz (w : V) : DD t w = 1 := by
      change wireAt (X := fun v => Fin (q.dim t v)) r (D t) w = 1
      rw [show D t = 1 from wireAt_other _ _ ht _, wireAt_one]
    have hk : σ t = decoupleState (q.state t) (cutCoordinates q.dim (l t) t) := by
      simp [σ,K,copiedQuantumModel,ht]
    have he := decouple_piTensor_factor (q.state t) (l t) (AA t) (BB t) hUA hRB
    change ((σ t).matrix * piTensor (fun w => AA t w * BB t w)).trace = _
    rw [hk,cutCoordinates,he]
    dsimp only [base,c]
    simp_rw [hz, mul_one]
    apply congrArg (fun z : ℂ => ((q.state t).matrix * piTensor (AA t)).trace * z)
    change ((q.state t).matrix * piTensor (wireAt r (R t))).trace = _
    rw [wireMarginal_test]
    simp [R,Matrix.trace_mul_single]
  have total : (∏ t, joint t) = (∏ t : {t // t ≠ s}, c t) * ∏ t, base t := by
    rw [product_at_compl s joint, product_at_compl s base, hs]
    have h : (∏ t : {t // t ≠ s}, joint t.1) = ∏ t : {t // t ≠ s}, (base t.1 * c t.1) :=
      Finset.prod_congr rfl (fun t _ => hsep t t.2)
    rw [h,Finset.prod_mul_distrib]
    ring
  let T : Matrix (PartyBasis q.dim u) (PartyBasis q.dim u) ℂ →ₗ[ℂ]
      Matrix (PartyBasis q.dim r) (PartyBasis q.dim r) ℂ →ₗ[ℂ] ℂ := pairBorn K u r
  change T (Matrix.single i j 1) (Matrix.single a b 1) = _
  rw [effectiveLift_unit,map_smul,smul_eq_mul,
    ← show piTensor U = Matrix.single i j 1 from piTensor_single i j,
    ← show piTensor R = Matrix.single a b 1 from piTensor_single a b]
  have hl : T (piTensor U) (piTensor R) = ∏ t, joint t := pairBorn_product K u r hne U R
  have hr : pairBorn q u r (piTensor U) (piTensor D) = ∏ t, base t := pairBorn_product q u r hne U D
  change T (piTensor U) (piTensor R) = (∏ t : {t // t ≠ s}, c t) * pairBorn q u r (piTensor U) (piTensor D)
  rw [hl,hr]; exact total

theorem copied_endpoint_born (q : QuantumModel H O) (s : S) (u r : V) (hne : u ≠ r)
    (l : S → V → Prop) [∀ t, DecidablePred (l t)]
    (hU : ∀ t ≠ s, u ∈ H.support t → l t u) (hR : ∀ t ≠ s, r ∈ H.support t → ¬l t r)
    (A : Matrix (PartyBasis q.dim u) (PartyBasis q.dim u) ℂ)
    (B : Matrix (PartyBasis q.dim r) (PartyBasis q.dim r) ℂ) :
    pairBorn (copiedQuantumModel q s l) u r A B = pairBorn q u r A (effectiveLiftL q s r B) := by
  let K := copiedQuantumModel q s l
  have onU (i j : PartyBasis q.dim u) : pairBorn K u r (Matrix.single i j 1) =
      (pairBorn q u r (Matrix.single i j 1)).comp (effectiveLiftL q s r) :=
    linear_agrees_on_units (fun a b => copied_endpoint_born_units q s u r hne l hU hR i j a b)
  have both : (pairBorn K u r).flip B = (pairBorn q u r).flip (effectiveLiftL q s r B) := by
    apply linear_agrees_on_units
    intro i j
    exact congrArg (fun f => f B) (onU i j)
  exact congrArg (fun f => f A) both

theorem quantum_endpoint_rectangle (q : QuantumModel H O) (s : S) (u r : V) (hne : u ≠ r)
    (l : S → V → Prop) [∀ t, DecidablePred (l t)]
    (hU : ∀ t ≠ s, u ∈ H.support t → l t u) (hR : ∀ t ≠ s, r ∈ H.support t → ¬l t r)
    (F : ∀ w, Finset (O w)) (hF : ∀ w, w ≠ u → w ≠ r → F w = Finset.univ) :
    (∑ o ∈ Fintype.piFinset F,(copiedQuantumModel q s l).law o) =
      ∑ o ∈ Fintype.piFinset F,(readoutQuantumModel q s r).law o := by
  rw [pair_quantum_rectangle _ u r hne F hF, pair_quantum_rectangle _ u r hne F hF]
  have hu : (readoutQuantumModel q s r).measure u = q.measure u := Function.update_of_ne hne ..
  rw [hu]
  simp_rw [readoutQuantumModel_effect]
  change (pairBorn (copiedQuantumModel q s l) u r (∑ a ∈ F u,(q.measure u).effect a) (∑ b ∈ F r,(q.measure r).effect b)).re =
    (pairBorn q u r (∑ a ∈ F u,(q.measure u).effect a) (∑ b ∈ F r,(effectiveLiftL q s r) ((q.measure r).effect b))).re
  have hs : (∑ b ∈ F r,(effectiveLiftL q s r) ((q.measure r).effect b)) =
      (effectiveLiftL q s r) (∑ b ∈ F r, (q.measure r).effect b) := (map_sum _ _ _).symm
  rw [hs]
  exact congrArg Complex.re (copied_endpoint_born q s u r hne l hU hR _ _)

end QuantumEndpoint
section QuantumConclusion
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

/-- Complete quantum single-share readout with a fixed physical POVM, exact
marginal, and both original sharp inequalities for every recipient ordering. -/
theorem quantum_singleShare_readout {A : Type*} [Fintype A] [DecidableEq A]
    (q : QuantumModel H O) (s : S) (maximal : ∀ t ≠ s, ¬ H.support s ⊆ H.support t)
    {n : ℕ} (hn : 0 < n) (e : Fin (n+1) ≃ H.support s) (L : ∀ v, O v → A) :
    let path := pathVertex e
    let measured := readoutQuantumModel q s (path n)
    let labels := fun (o : Outcomes O) (i : ℕ) => L (path i) (o (path i))
    (∀ b : A, average measured.law (fun o => if labels o n = b then 1 else 0) =
        average q.law (fun o => if labels o n = b then 1 else 0)) ∧
    (average measured.law (fun o => mismatch (labels o 0) (labels o n)) ≤
       ∑ i ∈ Finset.range n, average q.law (fun o => mismatch (labels o i) (labels o (i+1)))) ∧
    ((∑ i ∈ Finset.range n, average q.law (fun o => mismatch (labels o i) (labels o (i+1)))) ≤
       (n : ℝ) * average q.law (fun o => discord (labels o) n)) := by
  classical
  dsimp only
  obtain ⟨hole, hle, hmiss⟩ := exists_geometry s e maximal
  let path := pathVertex e
  let pos := pathPos e
  let Ls := fun (o : Outcomes O) i => L (path i) (o (path i))
  let flag := pathFlag s pos hole
  let low := pathLeft s pos hole
  let K := copiedQuantumModel q s low
  let D := readoutQuantumModel q s (path n)
  have hpos (i : ℕ) (hi : i ≤ n) : pos (path i) = i := pos_pathVertex e i hi
  have hne : path 0 ≠ path n := by
    intro he
    have h := congrArg pos he
    rw [hpos 0 (by omega), hpos n (by omega)] at h
    omega
  have hleft (t : H.Incident (path 0)) : flag (path 0) t.1 = false := by
    by_cases h : t.1 = s
    · simp [flag, pathFlag, h]
    · have hx : hole t.1 ≠ 0 := by
        intro he
        have hn' := hmiss t.1 h
        rw [he] at hn'
        exact hn' t.2
      have hgt : ¬hole t.1 ≤ 0 := by omega
      simp [flag, pathFlag, h, hpos 0 (by omega), hgt]
  have hright (t : H.Incident (path n)) : flag (path n) t.1 = decide (t.1 ≠ s) := by
    by_cases h : t.1 = s <;> simp [flag, pathFlag, h, hpos n (by omega), hle]
  have endTest (g : A → A → ℝ) :
      average K.law (fun o => g (Ls o 0) (Ls o n)) = average D.law (fun o => g (Ls o 0) (Ls o n)) := by
    apply pair_test_eq_of_rect L (path 0) (path n) K.law D.law _ g
    intro a b
    apply quantum_endpoint_rectangle q s (path 0) (path n) hne low
    · intro t ht hm; exact hleft ⟨t,hm⟩
    · intro t ht hm
      have h : flag (path n) t = true := by simpa [ht] using hright ⟨t,hm⟩
      exact fun hx => Bool.noConfusion (h.symm.trans hx)
    · exact labelRect_full L (path 0) (path n) a b
  have reporter (b : A) : average K.law (fun o => if Ls o n = b then 1 else 0) =
      average q.law (fun o => if Ls o n = b then 1 else 0) := by
    apply pair_test_eq_of_rect L (path n) (path n) K.law q.law _ (fun _ a => if a = b then 1 else 0)
    intro a b
    apply quantum_copied_rectangle_of_common q s low (fun w => w = path n)
    · intro w hw; exact labelRect_full _ _ _ _ _ w hw hw
    · intro t ht
      by_cases h : low t (path n)
      · exact Or.inl (fun w hw _ => hw ▸ h)
      · exact Or.inr (fun w hw _ => hw ▸ h)
  have adj (i : ℕ) (hi : i < n) : average K.law (fun o => mismatch (Ls o i) (Ls o (i+1))) =
      average q.law (fun o => mismatch (Ls o i) (Ls o (i+1))) := by
    apply pair_test_eq_of_rect L (path i) (path (i+1)) K.law q.law _ mismatch
    intro a b
    apply quantum_adjacent_rect q s pos hole (path i) (path (i+1))
    · rw [hpos _ (by omega), hpos _ (by omega)]
    · intro t ht he
      rw [hpos _ (by omega)] at he
      have hm := hmiss t.1 ht
      rw [← he] at hm
      exact hm t.2
    · exact labelRect_full L (path i) (path (i+1)) a b
  refine ⟨fun b => (endTest (fun _ a => if a = b then 1 else 0)).symm.trans (reporter b), ?_, ?_⟩
  · calc
      average D.law (fun o => mismatch (Ls o 0) (Ls o n)) =
        average K.law (fun o => mismatch (Ls o 0) (Ls o n)) := (endTest mismatch).symm
      _ ≤ _ := average_mismatch_path K.law K.law_isTable.1 Ls n
      _ = _ := Finset.sum_congr rfl (fun i hi => adj i (Finset.mem_range.mp hi))
  · exact sum_average_mismatch_le q.law q.law_isTable.1 Ls n


end QuantumConclusion
end BellEmbeddings.Readout
