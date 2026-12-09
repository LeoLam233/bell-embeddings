import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Algebra.Field.Subfield.Basic
import BellEmbeddings.Model

/-! The algebraic five-setting limit in the appendix. The trace obstruction is over genuinely
arbitrary finite-dimensional complex spaces; none of the theorems assumes nonattainment. -/
namespace BellEmbeddings.FiveLimit

open Filter
open scoped Topology BigOperators

/-- Upper fixed point in Appendix A. -/
noncomputable def endpoint : ℝ := (5 + Real.sqrt 5) / 2

theorem endpoint_bounds : 3 < endpoint ∧ endpoint < 4 := by
  have h := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  have h0 := Real.sqrt_nonneg (5 : ℝ)
  dsimp [endpoint]
  constructor <;> nlinarith

theorem endpoint_polynomial : endpoint ^ 2 - 5 * endpoint + 5 = 0 := by
  have h := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  unfold endpoint
  nlinarith

theorem endpoint_irrational : Irrational endpoint := by
  have h : Irrational (Real.sqrt 5) := by norm_num
  simpa [endpoint] using (h.natCast_add 5).div_natCast (m := 2) (by decide)

theorem endpoint_mul_dim_ne_nat (d k : ℕ) (hd : d ≠ 0) :
    endpoint * (d : ℝ) ≠ (k : ℝ) :=
  (endpoint_irrational.mul_natCast hd).ne_nat k

/-- The scalar obtained by compressing and complementing the five projections. -/
noncomputable def step (x : ℝ) : ℝ := 4 - 1 / (x - 1)

theorem step_endpoint : step endpoint = endpoint := by
  have h := endpoint_bounds.1
  have hne : endpoint - 1 ≠ 0 := by linarith
  unfold step
  field_simp
  nlinarith [endpoint_polynomial]

theorem step_error {x : ℝ} (hx : endpoint ≤ x) :
    step x - endpoint = (x - endpoint) / ((x - 1) * (endpoint - 1)) := by
  have h := endpoint_bounds.1
  have hc : endpoint - 1 ≠ 0 := by linarith
  have hx' : x - 1 ≠ 0 := by linarith
  calc
    _ = step x - step endpoint := by rw [step_endpoint]
    _ = _ := by unfold step; field_simp; ring

theorem step_error_bounds {x : ℝ} (hx : endpoint ≤ x) :
    0 ≤ step x - endpoint ∧ step x - endpoint ≤ (x - endpoint) / 2 := by
  have h := endpoint_bounds.1
  have hden : 2 ≤ (x - 1) * (endpoint - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ x - 3 by linarith) (show 0 ≤ endpoint - 3 by linarith)]
  rw [step_error hx]
  exact ⟨div_nonneg (sub_nonneg.mpr hx) (by linarith),
    div_le_div_of_nonneg_left (sub_nonneg.mpr hx) (by norm_num) hden⟩

noncomputable def scalar : ℕ → ℝ
  | 0 => 5
  | n + 1 => step (scalar n)

theorem scalar_error (n : ℕ) :
    0 ≤ scalar n - endpoint ∧
      scalar n - endpoint ≤ (1 / 2 : ℝ) ^ n * (5 - endpoint) := by
  induction n with
  | zero => simpa [scalar] using (show 0 ≤ (5 : ℝ) - endpoint by linarith [endpoint_bounds.2])
  | succ n ih =>
    have h := step_error_bounds (sub_nonneg.mp ih.1)
    refine ⟨h.1, ?_⟩
    change step (scalar n) - endpoint ≤ (1 / 2 : ℝ) ^ (n + 1) * (5 - endpoint)
    rw [pow_succ]
    linarith [ih.2, h.2]

theorem scalar_tendsto : Tendsto scalar atTop (𝓝 endpoint) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbound := hpow.mul_const (5 - endpoint)
  have hz : Tendsto (fun n => scalar n - endpoint) atTop (𝓝 0) :=
    squeeze_zero (fun n => (scalar_error n).1) (fun n => (scalar_error n).2) (by simpa using hbound)
  simpa using hz.add_const endpoint

/-- The entry for simultaneous answers 1,1. -/
noncomputable def joint (c : ℝ) (i j : Fin 5) : ℝ :=
  if i = j then c/5 else c*(c-1)/20

/-- All four cells, including both mismatches. -/
noncomputable def table (c : ℝ) (i j : Fin 5) (a b : Bool) : ℝ :=
  match a, b with
  | true, true => joint c i j
  | true, false | false, true => c/5 - joint c i j
  | false, false => 1 - 2*(c/5) + joint c i j

theorem table_row_normalized (c : ℝ) (i j : Fin 5) :
    table c i j true true + table c i j true false +
      table c i j false true + table c i j false false = 1 := by
  simp only [table]
  ring

theorem sum_joint (c : ℝ) : ∑ i : Fin 5, ∑ j : Fin 5, joint c i j = c ^ 2 := by
  norm_num [Fin.sum_univ_succ, joint]; ring

theorem continuous_cell (i j : Fin 5) (a b : Bool) :
    Continuous (fun c => table c i j a b) := by
  cases a <;> cases b <;> by_cases h : i = j <;> simp [table, joint, h] <;> fun_prop

theorem table_coordinate_tendsto (i j : Fin 5) (a b : Bool) :
    Tendsto (fun n => table (scalar n) i j a b) atTop (𝓝 (table endpoint i j a b)) :=
  (continuous_cell i j a b).continuousAt.tendsto.comp scalar_tendsto

/-- The last contradiction in the paper, in linear-map form on the actual support.
Even idempotency, without any orthogonality assumption, suffices for this obstruction. -/
theorem no_scalar_sum (E : Type*) [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (P : Fin 5 → Module.End ℂ E)
    (hP : ∀ i, IsIdempotentElem (P i)) :
    ∑ i, P i ≠ (endpoint : ℂ) • (1 : Module.End ℂ E) := by
  classical
  intro h
  let k := ∑ i, Module.finrank ℂ (LinearMap.range (P i))
  have htrace (i : Fin 5) :
      LinearMap.trace ℂ E (P i) = (Module.finrank ℂ (LinearMap.range (P i)) : ℂ) :=
    ((LinearMap.isProj_range_iff_isIdempotentElem (P i)).2 (hP i)).trace
  have ht := congrArg (LinearMap.trace ℂ E) h
  simp only [map_sum, htrace, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  have hc : (k : ℂ) = (endpoint : ℂ) * (Module.finrank ℂ E : ℂ) := by
    simpa [k] using ht
  have hr := congrArg Complex.re hc
  exact endpoint_mul_dim_ne_nat (Module.finrank ℂ E) k (ne_of_gt Module.finrank_pos)
    (by simpa [Complex.mul_re] using hr.symm)


/-- Left words applied to a single vector; the order records the physical Alice action. -/
def orbitWord {E : Type*} [AddCommGroup E] [Module ℂ E] (A : Fin 5 → Module.End ℂ E)
    (v : E) : List (Fin 5) → E
  | [] => v
  | i::w => A i (orbitWord A v w)

/-- Every Alice orbit vector has a Bob operator representative commuting with all Alice effects.
Only synchrony on the *initial* vector is needed; no invariant-support assumption. -/
theorem orbit_as_commutant {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B : Fin 5 → Module.End ℂ E) (v : E)
    (hAB : ∀ i j, Commute (A i) (B j)) (hsync : ∀ i, A i v = B i v)
    (w : List (Fin 5)) :
    ∃ T : Module.End ℂ E, (∀ i, Commute (A i) T) ∧ orbitWord A v w = T v := by
  induction w with
  | nil => exact ⟨1, fun i => Commute.one_right _, rfl⟩
  | cons j w ih =>
    obtain ⟨T, hT, hw⟩ := ih
    refine ⟨T * B j, fun i => (hT i).mul_right (hAB i j), ?_⟩
    change A j (orbitWord A v w) = T (B j v)
    rw [hw, ← hsync j]
    exact congrArg (fun f : Module.End ℂ E => f v) (hT j).eq

/-- The obstruction extends from honest projections to synchronous effects on a single
nonzero vector with the zero-variance and idempotency identities. The finite-dimensional
space on which one takes the trace is *constructed*, not assumed invariant. -/
theorem no_synchronous_vector {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A B : Fin 5 → Module.End ℂ E) (v : E)
    (hv : v ≠ 0) (hAB : ∀ i j, Commute (A i) (B j))
    (hsync : ∀ i, A i v = B i v) (hid : ∀ i, A i (A i v) = A i v)
    (hvariance : (∑ i, A i) v = (endpoint : ℂ) • v) : False := by
  classical
  let D : Submodule ℂ E := Submodule.span ℂ (Set.range (orbitWord A v))
  have hmem (w) : orbitWord A v w ∈ D := Submodule.subset_span ⟨w, rfl⟩
  have hvD : v ∈ D := hmem []
  have hstable (i : Fin 5) : D ≤ D.comap (A i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact hmem (i::w)
  let P (i : Fin 5) : Module.End ℂ D := (A i).restrict (fun _ hx => hstable i hx)
  have hDId (i : Fin 5) : D ≤ LinearMap.ker (A i * A i - A i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    obtain ⟨T,hT,hw⟩ := orbit_as_commutant A B v hAB hsync w
    have ht (x : E) : A i (T x) = T (A i x) :=
      congrArg (fun f : Module.End ℂ E => f x) (hT i).eq
    change A i (A i (orbitWord A v w)) - A i (orbitWord A v w) = 0
    rw [hw, ht, ht, hid i, sub_self]
  have hDVar : D ≤ LinearMap.ker ((∑ i, A i) - (endpoint : ℂ) • (1 : Module.End ℂ E)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    obtain ⟨T,hT,hw⟩ := orbit_as_commutant A B v hAB hsync w
    have ht (i) : A i (T v) = T (A i v) :=
      congrArg (fun f : Module.End ℂ E => f v) (hT i).eq
    change (∑ i, A i) (orbitWord A v w) - (endpoint : ℂ) • orbitWord A v w = 0
    rw [hw, LinearMap.sum_apply]
    simp_rw [ht]
    rw [← map_sum, ← LinearMap.sum_apply, hvariance, map_smul, sub_self]
  let : Nontrivial D := ⟨⟨⟨v,hvD⟩, 0, fun he => hv (congrArg Subtype.val he)⟩⟩
  have hP (i : Fin 5) : IsIdempotentElem (P i) := by
    change P i * P i = P i
    ext x
    change A i (A i x.val) = A i x.val
    exact sub_eq_zero.mp ((LinearMap.mem_ker.mp (hDId i x.property)))
  apply no_scalar_sum D P hP
  ext x
  have hx := sub_eq_zero.mp (LinearMap.mem_ker.mp (hDVar x.property))
  simpa [LinearMap.sum_apply, P] using hx


section ZeroWeight
open scoped Matrix ComplexOrder MatrixOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Weighted trace zero for positive matrices annihilates the density's whole range.
The model's probabilities only supply real parts; positivity recovers the imaginary part. -/
theorem annihilate_of_zero_weight {R C : Matrix I I ℂ} (hR : R.PosSemidef)
    (hC : C.PosSemidef) (hzero : (R*C).trace.re = 0) : C*R = 0 := by
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  let M := c * rᴴ
  have heq : (Mᴴ*M).trace = (R*C).trace := by
    rw [hr,hc]
    simp only [M, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (r*cᴴ*c) rᴴ
  have him := (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).2
  have hm : (Mᴴ*M).trace = 0 :=
    Complex.ext (by rw [heq]; exact hzero) him
  have hM := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hm
  rw [hr,hc]
  simp only [Matrix.star_eq_conjTranspose]
  change cᴴ * c * (rᴴ*r) = 0
  calc
    _ = cᴴ * (c*rᴴ) * r := by simp only [Matrix.mul_assoc]
    _ = 0 := by change cᴴ*M*r = 0; rw [hM]; simp

/-- Weighted squared norm zero, for a possibly non-Hermitian operator. -/
theorem annihilate_of_zero_square {R X : Matrix I I ℂ} (hR : R.PosSemidef)
    (hzero : (R*(Xᴴ*X)).trace.re = 0) : X*R = 0 :=
  (Matrix.conjTranspose_mul_self_mul_eq_zero X R).mp
    (annihilate_of_zero_weight hR (Matrix.posSemidef_conjTranspose_mul_self X) hzero)

end ZeroWeight


section Bipartite
open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

private def weight {I : Type*} [Fintype I] (R X : Matrix I I ℂ) : ℝ := (R*X).trace.re

private theorem weight_add {I : Type*} [Fintype I] (R X Y : Matrix I I ℂ) :
    weight R (X+Y) = weight R X + weight R Y := by simp [weight, mul_add]

private theorem weight_sub {I : Type*} [Fintype I] (R X Y : Matrix I I ℂ) :
    weight R (X-Y) = weight R X - weight R Y := by simp [weight, mul_sub, Matrix.trace_sub]

private theorem weight_smul {I : Type*} [Fintype I] (R X : Matrix I I ℂ) (t : ℝ) :
    weight R ((t : ℂ) • X) = t * weight R X := by
  simp [weight, Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re]

private theorem weight_sum {I K : Type*} [Fintype I] [Fintype K] (R : Matrix I I ℂ)
    (X : K → Matrix I I ℂ) :
    weight R (∑ i, X i) = ∑ i, weight R (X i) := by
  simp [weight, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem weight_of_right_eq {I : Type*} [Fintype I]
    {R X Y : Matrix I I ℂ} (h : X * R = Y * R) : weight R X = weight R Y := by
  unfold weight
  rw [Matrix.trace_mul_comm R X, Matrix.trace_mul_comm R Y, h]

private theorem zero_variance {I : Type*} [Fintype I] [DecidableEq I]
    {R J : Matrix I I ℂ} (hR : R.PosSemidef) (htr : R.trace = 1)
    (hJ : J.IsHermitian) (c : ℝ) (h1 : weight R J = c) (h2 : weight R (J*J) = c^2) :
    J*R = (c : ℂ) • R := by
  let X := J - (c : ℂ) • (1 : Matrix I I ℂ)
  have hX : X.IsHermitian :=
    hJ.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hunit : weight R 1 = 1 := by simp [weight, htr]
  have hZ : weight R (Xᴴ * X) = 0 := by
    rw [hX.eq]
    simp only [X, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      weight_sub, weight_smul, h1, h2, hunit]
    ring
  have hh := annihilate_of_zero_square hR hZ
  simpa only [X, sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] using hh

/-- The endpoint cannot be produced by *any* actual finite bipartite quantum strategy,
with arbitrary density and arbitrary binary POVMs. Positive-operator zero weights and
the cyclic support are both derived, not added to the public root's hypotheses. -/
theorem endpoint_not_in_Cq : table endpoint ∉ Cq (Fin 5) (Fin 5) Bool Bool := by
  classical
  rintro ⟨q,hq⟩
  let I := Fin q.dimA × Fin q.dimB
  let R : Matrix I I ℂ := q.state.matrix
  let EA (i : Fin 5) (a : Bool) := (q.alice i).effect a
  let EB (j : Fin 5) (b : Bool) := (q.bob j).effect b
  let A (i : Fin 5) : Matrix I I ℂ := EA i true ⊗ₖ (1 : Matrix (Fin q.dimB) (Fin q.dimB) ℂ)
  let B (j : Fin 5) : Matrix I I ℂ := (1 : Matrix (Fin q.dimA) (Fin q.dimA) ℂ) ⊗ₖ EB j true
  let AB (i j : Fin 5) (a b : Bool) : Matrix I I ℂ := EA i a ⊗ₖ EB j b
  have hR : R.PosSemidef := q.state.positive
  have hTr : R.trace = 1 := q.state.trace_one
  have hRne : R ≠ 0 := by intro hh; simp [hh] at hTr
  have hlaw (i j : Fin 5) (a b : Bool) : weight R (AB i j a b) = table endpoint i j a b := by
    exact congrFun (congrFun (congrFun (congrFun hq i) j) a) b
  have hpos (i j : Fin 5) (a b : Bool) : (AB i j a b).PosSemidef :=
    ((q.alice i).positive a).kronecker ((q.bob j).positive b)
  have hApos (i) : (A i).PosSemidef :=
    ((q.alice i).positive true).kronecker Matrix.PosSemidef.one
  have hEA (i) : EA i false + EA i true = 1 := by
    simpa [EA, Fintype.sum_bool, add_comm] using (q.alice i).complete
  have hEB (i) : EB i false + EB i true = 1 := by
    simpa [EB, Fintype.sum_bool, add_comm] using (q.bob i).complete
  have hsplitA (i j) : A i = AB i j true false + AB i j true true := by
    change EA i true ⊗ₖ 1 = _
    dsimp only [AB]
    rw [← Matrix.kronecker_add, hEB]
  have hsplitB (i j) : B j = AB i j false true + AB i j true true := by
    change 1 ⊗ₖ EB j true = _
    dsimp only [AB]
    rw [← Matrix.add_kronecker, hEA]
  have hprod (i j) : A i * B j = AB i j true true := by
    simpa only [A, B, AB, Matrix.mul_one, Matrix.one_mul] using (Matrix.mul_kronecker_mul (EA i true) (1 : Matrix (Fin q.dimA) (Fin q.dimA) ℂ) (1 : Matrix (Fin q.dimB) (Fin q.dimB) ℂ) (EB j true)).symm
  have hrev (i j) : B j * A i = AB i j true true := by
    simpa only [A, B, AB, Matrix.mul_one, Matrix.one_mul] using (Matrix.mul_kronecker_mul (1 : Matrix (Fin q.dimA) (Fin q.dimA) ℂ) (EA i true) (EB j true) (1 : Matrix (Fin q.dimB) (Fin q.dimB) ℂ)).symm
  have hAB (i j) : Commute (A i) (B j) := (hprod i j).trans (hrev i j).symm
  have hTF (i) : AB i i true false * R = 0 :=
    annihilate_of_zero_weight hR (hpos i i true false)
      (by simpa [table, joint, weight] using hlaw i i true false)
  have hFT (i) : AB i i false true * R = 0 :=
    annihilate_of_zero_weight hR (hpos i i false true)
      (by simpa [table, joint, weight] using hlaw i i false true)
  have hAt (i) : A i * R = AB i i true true * R := by
    rw [hsplitA i i, add_mul, hTF i, zero_add]
  have hBt (i) : B i * R = AB i i true true * R := by
    rw [hsplitB i i, add_mul, hFT i, zero_add]
  have hsync (i) : A i * R = B i * R := (hAt i).trans (hBt i).symm
  have hidem (i) : A i * (A i * R) = A i * R := by
    calc
      _ = A i * (B i * R) := by rw [hsync i]
      _ = (A i * B i) * R := (mul_assoc _ _ _).symm
      _ = A i * R := by rw [hprod i i]; exact (hAt i).symm
  let J := ∑ i, A i
  have hJ : J.IsHermitian := by
    change (∑ i, A i)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i _ => (hApos i).isHermitian.eq)
  have hfirst (i) : weight R (A i) = endpoint / 5 := by
    rw [weight_of_right_eq (hAt i), hlaw]
    simp [table, joint]
  have htwo (i j) : weight R (A i * A j) = joint endpoint i j := by
    calc
      _ = weight R (A i * B j) := weight_of_right_eq (by simp only [mul_assoc, hsync j])
      _ = _ := by rw [hprod i j, hlaw]; rfl
  have h1 : weight R J = endpoint := by
    simp only [J, weight_sum, hfirst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have h2 : weight R (J*J) = endpoint^2 := by
    simp only [J, Matrix.sum_mul, Matrix.mul_sum, weight_sum, htwo]
    first | exact sum_joint endpoint | rw [Finset.sum_comm]; exact sum_joint endpoint
  have hv := zero_variance hR hTr hJ endpoint h1 h2
  let L := Algebra.lmul ℂ (Matrix I I ℂ)
  refine no_synchronous_vector (fun i => L (A i)) (fun i => L (B i)) R hRne
    (fun i j => (hAB i j).map L) hsync hidem ?_
  change (∑ i, L (A i)) R = _
  rw [← map_sum]
  exact hv
end Bipartite

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix
noncomputable section
/-- A scalar sum in a nonzero finite corner. The ambient dimension need not equal the rank
of its support; no isomorphism between a range and an ad hoc finite basis is required. -/
structure CornerFamily (I : Type) [Fintype I] [DecidableEq I] (c : ℝ) where
  E : Matrix I I ℂ
  P : Fin 5 → Matrix I I ℂ
  Eherm : E.IsHermitian
  Eid : E * E = E
  Ene : E ≠ 0
  Pherm : ∀ i, (P i).IsHermitian
  Pid : ∀ i, P i * P i = P i
  PE : ∀ i, P i * E = P i
  total : ∑ i, P i = (c : ℂ) • E

variable {I : Type} [Fintype I] [DecidableEq I]

private def slot (I : Type) [DecidableEq I] (i : Fin 5) : Matrix (Fin 5 × I) I ℂ :=
  fun x y => if x.1 = i then (1 : Matrix I I ℂ) x.2 y else 0

private theorem slot_orth (i j : Fin 5) :
    (slot I i)ᴴ * slot I j = if i=j then (1 : Matrix I I ℂ) else 0 := by
  classical
  ext a b
  by_cases hij : i=j
  · subst j
    simp [Matrix.mul_apply, Fintype.sum_prod_type, slot, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, slot, Matrix.conjTranspose_apply,
      Matrix.one_apply,hij,Ne.symm hij]

/-- One step of the five-projection construction, retaining an honest, nonzero support. -/
theorem corner_step {c : ℝ} (H : CornerFamily I c) (hc : 1 < c) :
    Nonempty (CornerFamily (Fin 5 × I) (step c)) := by
  classical
  let S := slot I
  let L (i : Fin 5) := S i * H.P i * (S i)ᴴ
  let U := ∑ i, S i * H.P i
  let D := ∑ i, L i
  let G := U * Uᴴ
  let F := D - ((c : ℂ)⁻¹) • G
  let Y (i : Fin 5) := F * L i * F
  let k : ℂ := (c : ℂ) / ((c : ℂ) - 1)
  let t : ℂ := 1 - (c : ℂ)⁻¹
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by linarith)
  have hc1 : (c : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hc))
  have ht : t ≠ 0 := by
    dsimp [t]; intro h; field_simp at h; exact hc1 (by linear_combination h)
  have hkt : k*t = 1 := by dsimp [k,t]; field_simp
  have hkreal : IsSelfAdjoint k := by simp [k, IsSelfAdjoint]
  have htstep : (step c : ℂ) = 5-k := by
    rw [step, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sub]
    dsimp [k]
    field_simp
    ring
  have hSH (i j : Fin 5) :
      (S i)ᴴ * S j = if i = j then (1 : Matrix I I ℂ) else 0 := slot_orth i j
  have hSHU (i) : (S i)ᴴ * U = H.P i := by
    simp only [U, Matrix.mul_sum, ← Matrix.mul_assoc, hSH]
    simp [ite_mul]
  have hUE : U*H.E = U := by
    simp only [U, Matrix.sum_mul, Matrix.mul_assoc, H.PE]
  have hLh (i) : (L i).IsHermitian := by
    change (S i * H.P i * (S i)ᴴ)ᴴ = _
    simp only [Matrix.conjTranspose_mul, (H.Pherm _).eq, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp only [L,Matrix.mul_assoc]
  have hLL (i j : Fin 5) : L i * L j = if i=j then L i else 0 := by
    change (S i * H.P i * (S i)ᴴ) * (S j * H.P j * (S j)ᴴ) = _
    calc
      _ = S i * H.P i * ((S i)ᴴ * S j) * H.P j * (S j)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hSH]
        by_cases h : i=j
        · subst j
          simp only [ite_true, Matrix.mul_one, L, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (H.P i), H.Pid]
        · simp [h]
  have hDi (i) : D * L i = L i := by simp [D, Matrix.sum_mul, hLL]
  have hiD (i) : L i * D = L i := by simp [D, Matrix.mul_sum, hLL]
  have hD2 : D*D=D := by
    change D * (∑ i, L i) = _
    simp only [Matrix.mul_sum, hDi, D]
  have hDh : D.IsHermitian := by
    change (∑ i, L i)ᴴ = _
    simp only [Matrix.conjTranspose_sum, (hLh _).eq, D]
  have hLU (i) : L i * U = S i * H.P i := by simp only [L, Matrix.mul_assoc, hSHU, H.Pid]
  have hUL (i) : Uᴴ * L i = H.P i * (S i)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, (H.Pherm i).eq, (hLh i).eq] using
      congrArg Matrix.conjTranspose (hLU i)
  have hDU : D*U=U := by simp only [D, Matrix.sum_mul, hLU, U]
  have hUD : Uᴴ*D=Uᴴ := by
    simpa only [Matrix.conjTranspose_mul, hDh.eq] using congrArg Matrix.conjTranspose hDU
  have hUH : Uᴴ * U = (c : ℂ) • H.E := by
    change (∑ i, S i * H.P i)ᴴ * U = _
    simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
      (H.Pherm _).eq, Matrix.mul_assoc, hSHU, H.Pid, H.total]
  have hG2 : G * G = (c : ℂ) • G := by
    calc
      _ = U * (Uᴴ*U) * Uᴴ := by simp only [G, Matrix.mul_assoc]
      _ = _ := by rw [hUH, Matrix.mul_smul, hUE, Matrix.smul_mul]
  have hDG : D*G=G := by rw [show D*G=(D*U)*Uᴴ by simp only [G,Matrix.mul_assoc],hDU]
  have hGD : G*D=G := by simp only [G,Matrix.mul_assoc,hUD]
  have hFh : F.IsHermitian :=
    hDh.sub ((Matrix.isHermitian_mul_conjTranspose_self U).smul (by simp [IsSelfAdjoint]))
  have hF2 : F*F=F := by
    simp only [F, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, hDG, hGD, hG2, hD2,
      smul_smul]
    match_scalars <;> field_simp <;> ring
  have hDF : D*F=F := by simp only [F, mul_sub, Matrix.mul_smul, hD2, hDG]
  have hFD : F*D=F := by simp only [F, sub_mul, Matrix.smul_mul, hD2, hGD]
  have hLGL (i) : L i * G * L i = L i := by
    calc
      _ = (L i * U) * (Uᴴ * L i) := by simp only [G, Matrix.mul_assoc]
      _ = _ := by rw [hLU,hUL]; simp only [L, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (H.P i), H.Pid]
  have hLFL (i) : L i * F * L i = t • L i := by
    simp only [F, mul_sub, sub_mul, hiD, hLL i i, ite_true, Matrix.mul_smul, Matrix.smul_mul, hLGL]
    simp [t, sub_smul]
  have hFne : F ≠ 0 := by
    intro hf
    have hLz (i) : L i = 0 := by
      have h := hLFL i
      simp only [hf, Matrix.mul_zero,Matrix.zero_mul] at h
      simpa only [smul_smul,hkt,one_smul,smul_zero] using congrArg (fun X => k • X) h.symm
    have hPz (i) : H.P i = 0 := by
      have g := hLU i
      rw [hLz, Matrix.zero_mul] at g
      have q := congrArg ((S i)ᴴ * ·) g
      simpa only [Matrix.mul_zero, ← Matrix.mul_assoc, hSH, ite_true, Matrix.one_mul] using q.symm
    have bad := H.total
    simp only [hPz,Finset.sum_const_zero] at bad
    exact H.Ene (by simpa only [smul_smul,inv_mul_cancel₀ hc0,one_smul,smul_zero] using congrArg (fun X => (c : ℂ)⁻¹ • X) bad.symm)
  have hFY (i) : F*Y i = Y i := by
    calc
      _ = (F*F)*L i*F := by simp only [Y, Matrix.mul_assoc]
      _ = _ := by rw [hF2]
  have hYF (i) : Y i*F = Y i := by simp only [Y, Matrix.mul_assoc, hF2]
  have hY2 (i) : Y i*Y i=t • Y i := by
    calc
      _ = F * L i * (F*F) * L i * F := by simp only [Y,Matrix.mul_assoc]
      _ = F * (L i*F*L i) * F := by rw [hF2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLFL, Matrix.mul_smul, Matrix.smul_mul]
  have hYh (i) : (Y i).IsHermitian := by
    change (F*L i*F)ᴴ = F*L i*F
    simp only [Matrix.conjTranspose_mul, hFh.eq, (hLh _).eq, Matrix.mul_assoc]
  have hYsum : (∑ i, Y i) = F := by
    calc
      _ = F*D*F := by simp only [Y,D, Matrix.mul_sum, Matrix.sum_mul]
      _ = _ := by rw [hFD,hF2]
  refine ⟨⟨F, fun i => F - k • Y i, hFh, hF2, hFne, (fun i => hFh.sub ((hYh i).smul hkreal)), ?_, ?_, ?_⟩⟩
  · intro i
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, hF2, hFY, hYF, hY2,
      smul_smul, hkt, mul_one]
    module
  · intro i; simp only [sub_mul, Matrix.smul_mul, hF2, hYF]
  · rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hYsum, htstep, sub_smul]
    simp [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]


/-- Every parameter in the appendix iteration is an exact finite scalar sum on a nonzero
support. The corner lives in an actual matrix space, not an abstract oracle. -/
theorem finite_corners (n : ℕ) : ∃ I : Type, ∃ f : Fintype I, ∃ d : DecidableEq I,
    Nonempty (@CornerFamily I f d (scalar n)) := by
  induction n with
  | zero =>
    refine ⟨Fin 1, inferInstance, inferInstance,
      ⟨⟨1, fun _ => 1, Matrix.isHermitian_one, Matrix.one_mul _, one_ne_zero,
      fun _ => Matrix.isHermitian_one, fun _ => Matrix.one_mul _, fun _ => Matrix.one_mul _, ?_⟩⟩⟩
    simp [scalar, ← Nat.cast_smul_eq_nsmul ℂ]
  | succ n ih =>
    obtain ⟨I,f,d,⟨H⟩⟩ := ih
    let := f
    let := d
    exact ⟨Fin 5 × I,inferInstance,inferInstance,
      corner_step H (by linarith [(scalar_error n).1,endpoint_bounds.1])⟩

end

open scoped Matrix ComplexOrder MatrixOrder Kronecker BigOperators
open Matrix
noncomputable section
private theorem trace_equiv {I J : Type*} [Fintype I] [Fintype J] (e : J ≃ I)
    (M : Matrix I I ℂ) : (M.submatrix e e).trace = M.trace :=
  e.sum_comp (fun i => M i i)

private def transport {K L O : Type*} [Fintype K] [Fintype L] [Fintype O] [DecidableEq K]
      [DecidableEq L] (g : L ≃ K) (P : POVM K O) : POVM L O :=
  {effect := fun a => (P.effect a).submatrix g g
   positive := fun a => (P.positive a).submatrix g
   complete := by
     ext i j
     simpa [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply] using
         congrArg (fun m : Matrix K K ℂ => m (g i) (g j)) P.complete }

/-- Every actually specified finite-basis density and two POVM families yield a member
of the canonical Fin-indexed quantum model, without assuming a separate change-of-basis axiom. -/
theorem mem_Cq_of_finite_basis {I J X Y A B : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    [Fintype A] [Fintype B] (R : DensityMatrix (I × J))
    (M : X → POVM I A) (N : Y → POVM J B) :
    (fun x y a b => (R.matrix * tensorMatrix ((M x).effect a) ((N y).effect b)).trace.re) ∈
      Cq X Y A B := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let ef := Equiv.prodCongr e f
  let q : BellQuantumModel X Y A B :=
    { dimA := Fintype.card I
      dimB := Fintype.card J
      dimA_pos := Fintype.card_pos
      dimB_pos := Fintype.card_pos
      state := ⟨_, R.positive.submatrix ef, (trace_equiv ef _).trans R.trace_one⟩
      alice := fun x => transport e (M x)
      bob := fun y => transport f (N y) }
  refine ⟨q,?_⟩
  funext x y a b
  change ((R.matrix.submatrix ef ef) *
    ((tensorMatrix ((M x).effect a) ((N y).effect b)).submatrix ef ef)).trace.re = _
  rw [Matrix.submatrix_mul_equiv, trace_equiv]

private theorem exists_perm_pair (i j k l : Fin 5) (h : i ≠ j) (h' : k ≠ l) :
    ∃ s : Equiv.Perm (Fin 5), s i = k ∧ s j = l := by
  let u := Equiv.swap i k
  have hui : u i = k := Equiv.swap_apply_left _ _
  have huj : u j ≠ k := by
    intro he
    exact h (u.injective (hui.trans he.symm))
  let z := Equiv.swap (u j) l
  refine ⟨z * u, ?_, ?_⟩
  · change z (u i) = k
    rw [hui]
    exact Equiv.swap_apply_of_ne_of_ne huj.symm h'
  · exact Equiv.swap_apply_left _ _

variable {I : Type} [Fintype I] [DecidableEq I] {c : ℝ}

private abbrev G := Equiv.Perm (Fin 5)

private def symP (H : CornerFamily I c) (i : Fin 5) : Matrix (I × G) (I × G) ℂ :=
  Matrix.blockDiagonal (fun s : G => H.P (s i))

private def symE (H : CornerFamily I c) : Matrix (I × G) (I × G) ℂ :=
  Matrix.blockDiagonal (fun _ : G => H.E)

private theorem symP_trace_mul (H : CornerFamily I c) (i j : Fin 5) :
    ((symP H i)*(symP H j)).trace = ∑ s : G, ((H.P (s i))*(H.P (s j))).trace := by
  rw [symP,symP,← Matrix.blockDiagonal_mul,Matrix.trace_blockDiagonal]

private theorem sym_moment_perm (H : CornerFamily I c) (s : G) (i j : Fin 5) :
    ((symP H (s i))*(symP H (s j))).trace = ((symP H i)*(symP H j)).trace := by
  rw [symP_trace_mul,symP_trace_mul]
  exact Equiv.sum_comp (Equiv.mulRight s) (fun g : G => (H.P (g i)*H.P (g j)).trace)

private def symFamily (H : CornerFamily I c) : CornerFamily (I × G) c where
  E := symE H
  P := symP H
  Eherm := by
    ext x y
    simp only [symE, Matrix.conjTranspose_apply,Matrix.blockDiagonal_apply]
    by_cases h : x.2=y.2 <;> simp [h, eq_comm, H.Eherm.apply]
  Eid := by
    rw [symE, ← Matrix.blockDiagonal_mul]
    congr 1
    funext s
    exact H.Eid
  Ene := by
    intro he
    apply H.Ene
    ext a b
    have h := congrArg (fun M : Matrix (I × G) (I × G) ℂ => M (a,1) (b,1)) he
    simpa [symE] using h
  Pherm := by
    intro i
    ext x y
    simp only [symP, Matrix.conjTranspose_apply,Matrix.blockDiagonal_apply]
    by_cases h : x.2=y.2 <;> simp [h, eq_comm, (H.Pherm _).apply]
  Pid := by
    intro i
    rw [symP, ← Matrix.blockDiagonal_mul]
    congr 1
    funext s
    exact H.Pid _
  PE := by
    intro i
    rw [symP,symE, ← Matrix.blockDiagonal_mul]
    congr 1
    funext s
    exact H.PE _
  total := by
    ext ⟨a,s⟩ ⟨b,r⟩
    by_cases h : s=r
    · subst r
      simpa [symP,symE,Matrix.sum_apply,Equiv.sum_comp s (fun i => H.P i a b)] using
        congrArg (fun M : Matrix I I ℂ => M a b) H.total
    · simp [symP,symE,Matrix.sum_apply,Matrix.blockDiagonal_apply,h]


private theorem five_pair_sum (d o : ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, if i=j then d else o) = 5*d + 20*o := by
  norm_num [Fin.sum_univ_succ]; ring

private theorem symmetric_moments (H : CornerFamily I c) :
    (∀ i, ((symFamily H).P i).trace.re = (c/5) * (symFamily H).E.trace.re) ∧
    ∀ i j, (((symFamily H).P i)*((symFamily H).P j)).trace.re =
      joint c i j * (symFamily H).E.trace.re := by
  let K := symFamily H
  let d := (K.P 0).trace.re
  let o := ((K.P 0)*(K.P 1)).trace.re
  have hd (i : Fin 5) : (K.P i).trace.re = d := by
    let s := Equiv.swap (0 : Fin 5) i
    have z : s 0 = i := Equiv.swap_apply_left _ _
    have h := sym_moment_perm H s 0 0
    change ((K.P (s 0))*(K.P (s 0))).trace = ((K.P 0)*(K.P 0)).trace at h
    rw [z,K.Pid,K.Pid] at h
    exact congrArg Complex.re h
  have hpair (i j : Fin 5) : (K.P i*K.P j).trace.re = if i=j then d else o := by
    by_cases h : i=j
    · subst j; simpa only [ite_true,K.Pid] using hd i
    · obtain ⟨s,hi,hj⟩ := exists_perm_pair 0 1 i j (by decide) h
      have a := sym_moment_perm H s 0 1
      change ((K.P (s 0))*(K.P (s 1))).trace = ((K.P 0)*(K.P 1)).trace at a
      rw [hi,hj] at a
      simpa [h,o] using congrArg Complex.re a
  have hsingle := congrArg (fun M : Matrix (I×G) (I×G) ℂ => M.trace.re) K.total
  simp only [Matrix.trace_sum, Complex.re_sum, hd, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsingle
  have hsum : (∑ i, K.P i) * (∑ j, K.P j) = ((c : ℂ) * (c : ℂ)) • K.E := by
    rw [K.total, Matrix.smul_mul, Matrix.mul_smul, K.Eid, smul_smul]
  have hdouble := congrArg (fun M : Matrix (I×G) (I×G) ℂ => M.trace.re) hsum
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hpair,
    Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hdouble
  rw [Finset.sum_comm, five_pair_sum] at hdouble
  constructor
  · intro i
    change (K.P i).trace.re = c/5 * K.E.trace.re
    rw [hd]
    linarith
  · intro i j
    change (K.P i*K.P j).trace.re = _
    rw [hpair]
    change (if i=j then d else o) = joint c i j * K.E.trace.re
    by_cases h : i=j
    · simp [joint,h]; linarith
    · simp [joint,h]; linarith

/-- The raw rank-one density on the vectorized support, before normalization. -/
private def rawDensity (H : CornerFamily I c) : Matrix (I×I) (I×I) ℂ :=
  vecMulVec H.E.vec (star H.E.vec)

private theorem raw_weight (H : CornerFamily I c) (X Y : Matrix I I ℂ) :
    (rawDensity H * (Xᵀ ⊗ₖ Y)).trace = (H.E * (Y * H.E * X)).trace := by
  rw [Matrix.trace_mul_comm, rawDensity, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose,
    Matrix.star_vec_dotProduct_vec, H.Eherm.eq]

private theorem Epsd (H : CornerFamily I c) : H.E.PosSemidef := by
  simpa only [H.Eherm.eq,H.Eid] using Matrix.posSemidef_conjTranspose_mul_self H.E

private theorem support_mass (H : CornerFamily I c) :
    0 < H.E.trace.re ∧ H.E.trace = (H.E.trace.re : ℂ) := by
  have ht := RCLike.nonneg_iff.mp (Epsd H).trace_nonneg
  have heq : H.E.trace = (H.E.trace.re : ℂ) := Complex.ext rfl ht.2
  refine ⟨lt_of_le_of_ne ht.1 (fun h => ?_),heq⟩
  apply H.Ene
  apply (Epsd H).trace_eq_zero_iff.mp
  rw [heq,← h]
  norm_num

private def density (H : CornerFamily I c) : DensityMatrix (I × I) where
  matrix := ((H.E.trace.re : ℂ)⁻¹) • rawDensity H
  positive := (Matrix.posSemidef_vecMulVec_self_star _).smul
    (by exact inv_nonneg.mpr (by exact_mod_cast (support_mass H).1.le))
  trace_one := by
    simp only [rawDensity, Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec]
    rw [dotProduct_comm, Matrix.star_vec_dotProduct_vec, H.Eherm.eq,H.Eid]
    nth_rw 2 [(support_mass H).2]
    exact inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt (support_mass H).1))

private def bin (H : CornerFamily I c) (i : Fin 5) (a : Bool) : Matrix I I ℂ :=
  if a then H.P i else 1 - H.P i

private theorem bin_pos (H : CornerFamily I c) (i : Fin 5) (a : Bool) :
    (bin H i a).PosSemidef := by
  cases a with
  | true => simpa only [bin,ite_true,H.Pherm i |>.eq,H.Pid] using
      Matrix.posSemidef_conjTranspose_mul_self (H.P i)
  | false =>
    let T := (1 : Matrix I I ℂ) - H.P i
    have hT : T.IsHermitian := Matrix.isHermitian_one.sub (H.Pherm i)
    have hi : T*T=T := by
      simp [T,sub_mul,mul_sub,H.Pid]
    simpa only [hT.eq,hi,bin,Bool.false_eq_true,ite_false,T] using
      Matrix.posSemidef_conjTranspose_mul_self T

private def rightPOVM (H : CornerFamily I c) (j : Fin 5) : POVM I Bool :=
  ⟨bin H j, bin_pos H j, by simp [bin]⟩

private def leftPOVM (H : CornerFamily I c) (i : Fin 5) : POVM I Bool :=
  ⟨fun a => (bin H i a)ᵀ, fun a => (bin_pos H i a).transpose, by
    simpa only [rightPOVM,Fintype.sum_bool,← Matrix.transpose_add,Matrix.transpose_one] using
      congrArg Matrix.transpose (rightPOVM H i).complete⟩


private theorem left_support (K : CornerFamily I c) (i) : K.E * K.P i = K.P i := by
  simpa only [Matrix.conjTranspose_mul,K.Eherm.eq,(K.Pherm i).eq] using
    congrArg Matrix.conjTranspose (K.PE i)

/-- Every projection corner (balanced by an *explicit*, finite block-diagonal family)
yields the paper's conditional table by positive-complete measurements on a true density. -/
theorem table_in_Cq_of_corner (H : CornerFamily I c) : table c ∈ Cq (Fin 5) (Fin 5) Bool Bool := by
  classical
  let K := symFamily H
  let D := I × G
  let : Nonempty I := by
    by_contra! e
    exact H.Ene (Subsingleton.elim _ _)
  have h := mem_Cq_of_finite_basis (density K) (leftPOVM K) (rightPOVM K)
  convert h using 1
  funext i j a b
  let r := K.E.trace.re
  have hr : r ≠ 0 := ne_of_gt (support_mass K).1
  have hvalue :
      (((density K).matrix *
       tensorMatrix ((leftPOVM K i).effect a) ((rightPOVM K j).effect b)).trace).re =
      r⁻¹ * (K.E * (bin K j b * K.E * bin K i a)).trace.re := by
    change ((((r : ℂ)⁻¹ • rawDensity K) * ((bin K i a)ᵀ ⊗ₖ bin K j b)).trace).re = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,raw_weight,← Complex.ofReal_inv]
    simp [Complex.mul_re]
  rw [hvalue]
  obtain ⟨hm,hpair⟩ := symmetric_moments H
  change (∀ i, (K.P i).trace.re = c / 5 * r) at hm
  change ∀ i j, (K.P i * K.P j).trace.re = joint c i j * r at hpair
  have hsym : joint c j i = joint c i j := by simp [joint,eq_comm]
  have hEP := left_support K
  have hEP2 : K.E * (K.P j * K.P i) = K.P j * K.P i := by rw [← Matrix.mul_assoc,hEP]
  have h00 : K.E * ((1-K.P j) * K.E * (1-K.P i)) = K.E-K.P i-K.P j+K.P j*K.P i := by
    simp only [sub_mul,mul_sub, Matrix.one_mul,Matrix.mul_one,K.Eid,K.PE,hEP,hEP2]
    abel
  have h01 : K.E * (K.P j * K.E * (1-K.P i)) = K.P j - K.P j*K.P i := by
    simp only [mul_sub, Matrix.mul_one,K.PE,hEP,hEP2]
  have h10 : K.E * ((1-K.P j)* K.E * K.P i) = K.P i - K.P j*K.P i := by
    simp only [sub_mul,mul_sub,Matrix.one_mul, K.PE,hEP,hEP2]
  have h11 : K.E * (K.P j * K.E * K.P i) = K.P j*K.P i := by
    rw [K.PE,hEP2]
  cases a <;> cases b <;>
    simp only [bin,table,Bool.false_eq_true,ite_false,ite_true,h00,h01,h10,h11,
      Matrix.trace_add, Matrix.trace_sub,Complex.add_re,Complex.sub_re,hm,hpair,hsym] <;>
    change _ = r⁻¹ * _ <;>
    field_simp <;> dsimp [r] <;> ring

/-- All finite approximants lie in the literal bipartite quantum set. -/
theorem scalar_table_in_Cq (n : ℕ) : table (scalar n) ∈ Cq (Fin 5) (Fin 5) Bool Bool := by
  obtain ⟨I,f,d,⟨H⟩⟩ := finite_corners n
  let := f
  let := d
  exact table_in_Cq_of_corner H

/-- The algebraic 5-setting 2-output Bell behavior belongs to Cqa but not Cq. -/
theorem explicit_missing_point :
    table endpoint ∈ Cqa (Fin 5) (Fin 5) Bool Bool \ Cq (Fin 5) (Fin 5) Bool Bool := by
  refine ⟨?_,endpoint_not_in_Cq⟩
  apply mem_closure_of_tendsto (f := fun n => table (scalar n)) (b := Filter.atTop)
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => table_coordinate_tendsto i j a b
  · exact Filter.Eventually.of_forall scalar_table_in_Cq


/-- Exact real-quadratic coordinates (constant term and coefficient of √5). -/
def coefficients (same a b : Bool) : ℚ × ℚ :=
  match same,a,b with
  | true,true,true => (1/2,1/10)
  | true,false,false => (1/2,-1/10)
  | true,_,_ => (0,0)
  | false,true,true => (1/4,1/10)
  | false,false,false => (1/4,-1/10)
  | false,_,_ => (1/4,0)

theorem coordinates_exact (i j : Fin 5) (a b : Bool) :
    table endpoint i j a b =
      ((coefficients (decide (i=j)) a b).1 : ℝ) +
      ((coefficients (decide (i=j)) a b).2 : ℝ) * Real.sqrt 5 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  by_cases h : i=j <;> cases a <;> cases b <;>
    norm_num [table,joint,endpoint,coefficients,h] <;> nlinarith

theorem coordinates_mem_quadratic (i j : Fin 5) (a b : Bool) :
    table endpoint i j a b ∈ Subfield.closure ({Real.sqrt 5} : Set ℝ) := by
  rw [coordinates_exact]
  exact add_mem (SubfieldClass.ratCast_mem ..) (mul_mem (SubfieldClass.ratCast_mem ..)
    (Subfield.subset_closure (Set.mem_singleton _)))

end
end BellEmbeddings.FiveLimit
