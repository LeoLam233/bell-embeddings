/-
Copyright (c) 2026. Bell embeddings formalization.
Coordinate semantics for the paper's raw independent-source models.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Closure

open MeasureTheory
open scoped BigOperators ComplexOrder
open Matrix

noncomputable section
namespace BellEmbeddings

/-- A real array is a probability table if it is pointwise nonnegative
and its total mass is one. -/
def IsTable {I : Type*} [Fintype I] (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

theorem IsTable.le_one {I : Type*} [Fintype I] {p : I → ℝ} (hp : IsTable p) (i : I) :
    p i ≤ 1 := hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

/-- Tables include signalling conditional laws; no nonsignalling equations are implicit. -/
abbrev Behavior (X Y A B : Type*) := X → Y → A → B → ℝ

def IsBehavior {X Y A B : Type*} [Fintype A] [Fintype B]
    (p : Behavior X Y A B) : Prop :=
  ∀ x y, IsTable (fun ab : A × B => p x y ab.1 ab.2)

/-- A raw network can have repeated supports, containments, isolated parties,
empty supports, no parties or no sources. -/
structure Network (V S : Type*) where
  support : S → Finset V

abbrev Outcomes {V : Type*} (O : V → Type*) := (v : V) → O v

namespace Network
variable {V S : Type*} (H : Network V S)

def row [Fintype S] [DecidableEq V] (v : V) : Finset S :=
  Finset.univ.filter (fun s => v ∈ H.support s)

@[simp] theorem mem_row [Fintype S] [DecidableEq V] {v : V} {s : S} :
    s ∈ H.row v ↔ v ∈ H.support s := by simp [row]

/-- Distinct maximal nonempty supports plus a private singleton at each isolated party. -/
def reducedSupports [Fintype S] [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  let supps := Finset.univ.image H.support
  (supps.filter (fun t => t.Nonempty ∧ ∀ t' ∈ supps, t ⊆ t' → t = t')) ∪
    ((Finset.univ.filter (fun v => ∀ s, v ∉ H.support s)).image (fun v => {v}))

abbrev Incident [DecidableEq V] (v : V) := {s : S // v ∈ H.support s}

def Crossing [Fintype S] [DecidableEq V] (a b : V) : Prop :=
  (∃ s, s ∈ H.row a ∧ s ∈ H.row b) ∧ (∃ s, s ∈ H.row a ∧ s ∉ H.row b) ∧
    (∃ s, s ∉ H.row a ∧ s ∈ H.row b)

def Laminar [Fintype S] [DecidableEq V] : Prop :=
  ∀ a b : V, Disjoint (H.row a) (H.row b) ∨ H.row a ⊆ H.row b ∨ H.row b ⊆ H.row a

def SourceSeparated [DecidableEq V] (U W : Finset V) : Prop :=
  Disjoint U W ∧ ∀ s, Disjoint (H.support s) U ∨ Disjoint (H.support s) W

end Network

/-- A density matrix on a concrete orthonormal basis. -/
structure DensityMatrix (I : Type*) [Fintype I] where
  matrix : Matrix I I ℂ
  positive : matrix.PosSemidef
  trace_one : matrix.trace = 1

/-- Effects of a single complete measurement on a concrete orthonormal basis. -/
structure POVM (I O : Type*) [Fintype I] [DecidableEq I] [Fintype O] where
  effect : O → Matrix I I ℂ
  positive : ∀ o, (effect o).PosSemidef
  complete : ∑ o, effect o = 1

/-- Explicit bipartite tensor product in product basis; the chosen order is
Alice then Bob. -/
def tensorMatrix {I J : Type*} (M : Matrix I I ℂ) (N : Matrix J J ℂ) :
    Matrix (I × J) (I × J) ℂ := fun i j => M i.1 j.1 * N i.2 j.2

abbrev SourceBasis {V S : Type*} (dim : S → V → ℕ) (s : S) :=
  ∀ v, Fin (dim s v)

abbrev PartyBasis {V S : Type*} (dim : S → V → ℕ) (v : V) :=
  ∀ s, Fin (dim s v)

abbrev GlobalBasis {V S : Type*} (dim : S → V → ℕ) :=
  ∀ s, SourceBasis dim s

/-- A finite family of PSD kernels stays PSD under entrywise product, including the
empty family (whose kernel is constantly one, not the identity matrix). -/
theorem posSemidef_entryProd {I T : Type*} (ts : Finset T) (K : T → Matrix I I ℂ)
    (hK : ∀ t, (K t).PosSemidef) :
    Matrix.PosSemidef (Matrix.of (fun i j => ∏ t ∈ ts, K t i j)) := by
  classical
  induction ts using Finset.induction_on with
  | empty =>
      have h : (1 : Matrix Unit Unit ℂ).PosSemidef := .one
      simpa [Matrix.submatrix] using h.submatrix (fun _ : I => ())
  | insert t ts ht hts =>
      simpa [Finset.prod_insert ht, Matrix.hadamard] using (hK t).hadamard hts

open scoped MatrixOrder in
/-- The actual expectation of a PSD effect in a PSD state is real
and nonnegative, regardless of commutativity. -/
theorem trace_mul_psd_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {M N : Matrix I I ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    0 ≤ (M * N).trace := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.trace_mul_cycle X N X.conjTranspose]
  exact (hN.mul_mul_conjTranspose_same X).trace_nonneg

section Quantum
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- The joint premeasurement state is a product over independent sources.
The local premeasurement share for an absent incidence has dimension one. -/
structure QuantumModel (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)] where
  dim : S → V → ℕ
  dim_pos : ∀ s v, 0 < dim s v
  dim_absent : ∀ s v, v ∉ H.support s → dim s v = 1
  state : ∀ s, DensityMatrix (SourceBasis dim s)
  measure : ∀ v, POVM (PartyBasis dim v) (O v)

namespace QuantumModel
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]
    (q : QuantumModel H O)

/-- Tensor product of all source density matrices, in source-major order. -/
def stateMatrix : Matrix (GlobalBasis q.dim) (GlobalBasis q.dim) ℂ :=
  fun i j => ∏ s, (q.state s).matrix (i s) (j s)

/-- Tensor product of party effects in the *same* basis, not in unpermuted
party-major order. -/
def effectMatrix (o : Outcomes O) : Matrix (GlobalBasis q.dim) (GlobalBasis q.dim) ℂ :=
  fun i j => ∏ v, (q.measure v).effect (o v) (fun s => i s v) (fun s => j s v)

/-- Equation (1.1) of the paper. The real part is harmless for Hermitian
positive matrix factors, and types every entry in the actual real table space. -/
def law (o : Outcomes O) : ℝ := (Matrix.trace (q.stateMatrix * q.effectMatrix o)).re

theorem law_entries (o : Outcomes O) : q.law o =
    (∑ i : GlobalBasis q.dim, ∑ j : GlobalBasis q.dim,
      (∏ s, (q.state s).matrix (i s) (j s)) *
      ∏ v, (q.measure v).effect (o v) (fun s => j s v) (fun s => i s v)).re := by
  rfl

theorem stateMatrix_positive : q.stateMatrix.PosSemidef :=
  posSemidef_entryProd Finset.univ (fun s => (q.state s).matrix.submatrix
    (fun i : GlobalBasis q.dim => i s) (fun i : GlobalBasis q.dim => i s))
    (fun s => (q.state s).positive.submatrix (fun i : GlobalBasis q.dim => i s))

theorem effectMatrix_positive (o : Outcomes O) : (q.effectMatrix o).PosSemidef :=
  posSemidef_entryProd Finset.univ (fun v => ((q.measure v).effect (o v)).submatrix
      (fun (i : GlobalBasis q.dim) s => i s v) (fun (i : GlobalBasis q.dim) s => i s v))
    (fun v => ((q.measure v).positive (o v)).submatrix (fun (i : GlobalBasis q.dim) s => i s v))

theorem trace_stateMatrix : q.stateMatrix.trace = 1 := by
  change (∑ i : GlobalBasis q.dim, ∏ s, (q.state s).matrix (i s) (i s)) = 1
  rw [← Fintype.prod_sum (fun s (x : SourceBasis q.dim s) => (q.state s).matrix x x)]
  change (∏ s, (q.state s).matrix.trace) = 1
  simp [fun s => (q.state s).trace_one]

theorem sum_effectMatrix : ∑ o : Outcomes O, q.effectMatrix o = 1 := by
  classical
  ext i j
  rw [Matrix.sum_apply]
  change (∑ o : Outcomes O, ∏ v, (q.measure v).effect (o v)
    (fun s => i s v) (fun s => j s v)) = _
  rw [← Fintype.prod_sum (fun v (a : O v) => (q.measure v).effect a (fun s => i s v) (fun s => j s v))]
  have h (v : V) : ∑ a : O v, (q.measure v).effect a (fun s => i s v) (fun s => j s v) =
      (1 : Matrix (PartyBasis q.dim v) (PartyBasis q.dim v) ℂ)
       (fun s => i s v) (fun s => j s v) := by
    simpa only [Matrix.sum_apply] using congrArg
      (fun K : Matrix (PartyBasis q.dim v) (PartyBasis q.dim v) ℂ =>
        K (fun s => i s v) (fun s => j s v)) (q.measure v).complete
  simp_rw [h, Matrix.one_apply]
  by_cases e : i = j
  · subst j; simp
  · have hv : ∃ v : V, (fun s => i s v) ≠ (fun s => j s v) := by
      by_contra! hn
      apply e
      funext s v
      exact congrFun (hn v) s
    obtain ⟨v, hv⟩ := hv
    rw [ite_eq_right e]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

theorem law_isTable : IsTable q.law := by
  constructor
  · intro o
    exact (Complex.le_def.mp (trace_mul_psd_nonneg q.stateMatrix_positive (q.effectMatrix_positive o))).1
  · change (∑ o : Outcomes O, (Matrix.trace (q.stateMatrix * q.effectMatrix o)).re) = 1
    change (∑ o : Outcomes O, Complex.reAddGroupHom ((q.stateMatrix * q.effectMatrix o).trace)) = 1
    rw [← map_sum, ← Matrix.trace_sum, ← Finset.mul_sum, q.sum_effectMatrix, mul_one, q.trace_stateMatrix]
    rfl

end QuantumModel

def QH (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)] :
    Set (Outcomes O → ℝ) := {p | ∃ q : QuantumModel H O, q.law = p}

end Quantum

section Classical
universe w
variable {V S : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]

/-- A hidden variable of any measurable type per source. Kernels at v depend
only on the incident source variables. The product integral, not a finite
sum, defines the external semantics. -/
structure ClassicalModel (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)]
    (Ω : S → Type w) [∀ s, MeasurableSpace (Ω s)] where
  sourceLaw : ∀ s, Measure (Ω s)
  sourceLaw_probability : ∀ s, IsProbabilityMeasure (sourceLaw s)
  response : ∀ v, (∀ s : H.Incident v, Ω s.1) → O v → ℝ
  response_measurable : ∀ v o, Measurable (fun x => response v x o)
  response_table : ∀ v x, IsTable (response v x)

namespace ClassicalModel
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]
  {Ω : S → Type w} [∀ s, MeasurableSpace (Ω s)] (C : ClassicalModel H O Ω)

def law (o : Outcomes O) : ℝ :=
  ∫ x : (∀ s : S, Ω s), ∏ v, C.response v (fun s => x s.1) (o v)
    ∂(Measure.pi C.sourceLaw)
/-- Conditioned on the entire hidden tuple, outputs are drawn independently
with the original stochastic responses; their product is a normalized law. -/
def conditionalLaw (x : ∀ s, Ω s) (o : Outcomes O) : ℝ :=
  ∏ v, C.response v (fun s => x s.1) (o v)

omit [Fintype S] [DecidableEq S] in
theorem conditionalLaw_isTable (x : ∀ s, Ω s) : IsTable (C.conditionalLaw x) := by
  constructor
  · intro o; exact Finset.prod_nonneg fun v _ => (C.response_table v _).1 (o v)
  · unfold conditionalLaw
    rw [← Fintype.prod_sum (fun v (a : O v) => C.response v (fun s => x s.1) a)]
    simp [(fun v => (C.response_table v (fun s => x s.1)).2)]

omit [Fintype S] [DecidableEq S] in
theorem conditionalLaw_measurable (o : Outcomes O) :
    Measurable (fun x => C.conditionalLaw x o) := by
  unfold conditionalLaw
  exact Finset.univ.measurable_fun_prod fun v _ =>
    (C.response_measurable v (o v)).comp (measurable_pi_iff.mpr fun s => measurable_pi_apply s.1)

theorem conditionalLaw_integrable (o : Outcomes O) :
    Integrable (fun x => C.conditionalLaw x o) (Measure.pi C.sourceLaw) := by
  let : ∀ s, IsProbabilityMeasure (C.sourceLaw s) := C.sourceLaw_probability
  apply (integrable_const (1 : ℝ)).mono' (C.conditionalLaw_measurable o).aestronglyMeasurable
  apply ae_of_all
  intro x
  simpa only [Real.norm_eq_abs, abs_of_nonneg ((C.conditionalLaw_isTable x).1 o)] using
    (C.conditionalLaw_isTable x).le_one o

theorem law_isTable : IsTable C.law := by
  let : ∀ s, IsProbabilityMeasure (C.sourceLaw s) := C.sourceLaw_probability
  constructor
  · intro o
    exact integral_nonneg fun x => (C.conditionalLaw_isTable x).1 o
  · change (∑ o : Outcomes O, ∫ x, C.conditionalLaw x o ∂Measure.pi C.sourceLaw) = 1
    rw [← integral_finsetSum Finset.univ (fun o _ => C.conditionalLaw_integrable o)]
    simp [(fun x => (C.conditionalLaw_isTable x).2)]
end ClassicalModel

/-- All independent-source classical laws. The hidden-variable universe is
polymorphic, independent of all four public alphabet universes. -/
def CH (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)] :
    Set (Outcomes O → ℝ) :=
  {p | ∃ Ω : S → Type w, ∃ m : ∀ s, MeasurableSpace (Ω s),
    letI := m
    ∃ C : ClassicalModel H O Ω, C.law = p}

/-- The finite classical subclass used for the explicit forest realization. -/
structure FiniteClassicalModel (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)] where
  card : S → ℕ
  card_pos : ∀ s, 0 < card s
  weights : ∀ s, Fin (card s) → ℝ
  weights_table : ∀ s, IsTable (weights s)
  response : ∀ v, (∀ s : H.Incident v, Fin (card s.1)) → O v → ℝ
  response_table : ∀ v x, IsTable (response v x)

namespace FiniteClassicalModel
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]
  (C : FiniteClassicalModel H O)

def law (o : Outcomes O) : ℝ :=
  ∑ x : (∀ s, Fin (C.card s)),
    (∏ s, C.weights s (x s)) * ∏ v, C.response v (fun s => x s.1) (o v)
end FiniteClassicalModel
end Classical

/-- Ordinary Bell behavior: a single fixed finite bipartite density matrix and
arbitrary local POVM at each setting, without shared external measurements. -/
structure BellQuantumModel (X Y A B : Type*) [Fintype A] [Fintype B] where
  dimA : ℕ
  dimB : ℕ
  dimA_pos : 0 < dimA
  dimB_pos : 0 < dimB
  state : DensityMatrix (Fin dimA × Fin dimB)
  alice : X → POVM (Fin dimA) A
  bob : Y → POVM (Fin dimB) B

namespace BellQuantumModel
variable {X Y A B : Type*} [Fintype A] [Fintype B]
    (q : BellQuantumModel X Y A B)
def law : Behavior X Y A B := fun x y a b =>
  (Matrix.trace (q.state.matrix * tensorMatrix ((q.alice x).effect a) ((q.bob y).effect b))).re
end BellQuantumModel

def Cq (X Y A B : Type*) [Fintype A] [Fintype B] : Set (Behavior X Y A B) :=
  {p | ∃ q : BellQuantumModel X Y A B, q.law = p}

def Cqa (X Y A B : Type*) [Fintype A] [Fintype B] : Set (Behavior X Y A B) :=
  closure (Cq X Y A B)

/-- Convex hull of all deterministic pairs, directly as a finite probability
mixture over the strategy functions; not a nonsignalling relaxation. -/
def Cloc (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    Set (Behavior X Y A B) := by
  classical
  exact {p | ∃ w : ((X → A) × (Y → B)) → ℝ, IsTable w ∧
    ∀ x y a b, p x y a b =
      ∑ f : (X → A) × (Y → B), if f.1 x = a ∧ f.2 y = b then w f else 0}

/-- Encode a discrete classical law as a diagonal density matrix. -/
def diagonalDensity {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : IsTable p) : DensityMatrix I where
  matrix := Matrix.diagonal (fun i => (p i : ℂ))
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun i => Complex.le_def.mpr ⟨hp.1 i, rfl⟩)
  trace_one := by rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one]

/-- A stochastic kernel depending on the basis value is a diagonal POVM. -/
def diagonalPOVM {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    (k : I → O → ℝ) (hk : ∀ i, IsTable (k i)) : POVM I O where
  effect o := Matrix.diagonal (fun i => (k i o : ℂ))
  positive o := Matrix.posSemidef_diagonal_iff.mpr (fun i => Complex.le_def.mpr ⟨(hk i).1 o, rfl⟩)
  complete := by
    ext i j
    by_cases e : i = j
    · subst j
      simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        ← Complex.ofReal_sum, (hk i).2, Complex.ofReal_one]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e]

/-- Finite pushforward written as a sum; no injectivity assumption. -/
def finitePush {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (w : A → ℝ) (b : B) : ℝ :=
  ∑ a, if f a = b then w a else 0

theorem finitePush_isTable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (w : A → ℝ) (hw : IsTable w) : IsTable (finitePush f w) := by
  classical
  constructor
  · intro b
    exact Finset.sum_nonneg (fun a _ => by split_ifs <;> first | exact hw.1 a | rfl)
  · unfold finitePush
    rw [Finset.sum_comm]
    simpa using hw.2

/-- The distribution of independent source symbols remains a product after
coordinatewise reporting. This identity also handles sources with no recipients. -/
theorem sum_finitePush_prod {T : Type*} [Fintype T] [DecidableEq T]
    {A B : T → Type*} [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]
    (f : ∀ t, A t → B t) (w : ∀ t, A t → ℝ) (g : ((t : T) → B t) → ℝ) :
    (∑ y : ∀ t, B t, (∏ t, finitePush (f t) (w t) (y t)) * g y) =
    ∑ x : ∀ t, A t, (∏ t, w t (x t)) * g (fun t => f t (x t)) := by
  classical
  simp only [finitePush, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single (fun t => f t (x t))]
  · simp
  · intro y hne
    obtain ⟨t, ht⟩ : ∃ t, f t (x t) ≠ y t := by
      by_contra! h
      exact hne (funext (fun t => (h t).symm))
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht), zero_mul]

namespace FiniteClassicalModel
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
  {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)] (C : FiniteClassicalModel H O)

/-- Copy only to the actual recipients of a source. -/
def copyDim (s : S) (v : V) : ℕ := if v ∈ H.support s then C.card s else 1

def writeShare (s : S) (a : Fin (C.card s)) (v : V) : Fin (C.copyDim s v) :=
  if h : v ∈ H.support s then a.cast (by simp [copyDim, h]) else
    ⟨0, by simp [copyDim, h]⟩

def readShare (v : V) (x : PartyBasis C.copyDim v) (s : H.Incident v) : Fin (C.card s.1) :=
  (x s.1).cast (by simp [copyDim, s.2])

@[simp] theorem readShare_writeShare (v : V) (a : ∀ s, Fin (C.card s)) (s : H.Incident v) :
    C.readShare v (fun t => C.writeShare t (a t) v) s = a s.1 := by
  apply Fin.ext
  simp [readShare, writeShare, s.2]

abbrev asQuantum : QuantumModel H O where
  dim := C.copyDim
  dim_pos s v := by by_cases h : v ∈ H.support s <;> simp [copyDim,h,C.card_pos s]
  dim_absent s v h := by simp [copyDim,h]
  state s := diagonalDensity (finitePush (C.writeShare s) (C.weights s))
    (finitePush_isTable (C.writeShare s) (C.weights s) (C.weights_table s))
  measure v := diagonalPOVM (fun i => C.response v (C.readShare v i))
    (fun i => C.response_table v _)


/-- The matrix of all independently diagonal source copies is diagonal even
when the network contains duplicate/empty sources. -/
theorem stateMatrix_asQuantum :
    C.asQuantum.stateMatrix = Matrix.diagonal (fun i : GlobalBasis C.copyDim =>
      ((∏ s, finitePush (C.writeShare s) (C.weights s) (i s) : ℝ) : ℂ)) := by
  classical
  ext i j
  change (∏ s, Matrix.diagonal (fun z : SourceBasis C.copyDim s =>
    (finitePush (C.writeShare s) (C.weights s) z : ℂ)) (i s) (j s)) = _
  by_cases h : i = j
  · subst j; simp [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨t, ht⟩ : ∃ s, i s ≠ j s := by
      by_contra! he
      exact h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    exact Matrix.diagonal_apply_ne _ ht

theorem effectMatrix_asQuantum_diag (o : Outcomes O) (i : GlobalBasis C.copyDim) :
    C.asQuantum.effectMatrix o i i =
      ((∏ v, C.response v (C.readShare v (fun s => i s v)) (o v) : ℝ) : ℂ) := by
  change (∏ v, Matrix.diagonal (fun z : PartyBasis C.copyDim v =>
    (C.response v (C.readShare v z) (o v) : ℂ)) _ _) = _
  simp

/-- The diagonal encoding realizes the same full output table, not just its
marginals. This is an actual state-and-POVM construction in the raw network. -/
theorem asQuantum_law (o : Outcomes O) : C.asQuantum.law o = C.law o := by
  classical
  unfold QuantumModel.law
  rw [C.stateMatrix_asQuantum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, C.effectMatrix_asQuantum_diag,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [sum_finitePush_prod (fun s => C.writeShare s) C.weights
    (fun i : GlobalBasis C.copyDim => ∏ v, C.response v (C.readShare v (fun s => i s v)) (o v))]
  unfold law
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  congr 1
  funext s
  exact C.readShare_writeShare v x s

theorem law_mem_QH : C.law ∈ QH H O := ⟨C.asQuantum, funext C.asQuantum_law⟩


universe w

/-- Heterogeneous finite source weights as genuine probability measures.
The harmless universe lift permits embedding a finite model in the classical
class at any hidden-space universe, not just the smallest universe. -/
def sourcePMF (s : S) : PMF (ULift.{w} (Fin (C.card s))) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (C.weights s x.down)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (C.weights_table s).1 x.down)]
    rw [show (∑ x : ULift.{w} (Fin (C.card s)), C.weights s x.down) =
      ∑ a : Fin (C.card s), C.weights s a from Equiv.ulift.sum_comp (C.weights s)]
    simp [(C.weights_table s).2])

abbrev asClassical : ClassicalModel H O (fun s => ULift.{w} (Fin (C.card s))) where
  sourceLaw s := (C.sourcePMF s).toMeasure
  sourceLaw_probability s := inferInstance
  response v x := C.response v (fun s => (x s).down)
  response_measurable v o := measurable_of_finite _
  response_table v x := C.response_table v _

@[simp] theorem asClassical_law (o : Outcomes O) : C.asClassical.{w}.law o = C.law o := by
  classical
  let : ∀ s, IsProbabilityMeasure (C.asClassical.{w}.sourceLaw s) :=
    C.asClassical.sourceLaw_probability
  change (∫ x, C.asClassical.{w}.conditionalLaw x o ∂Measure.pi C.asClassical.sourceLaw) = _
  rw [integral_fintype (C.asClassical.conditionalLaw_integrable o)]
  unfold law
  let e : ((s : S) → ULift.{w} (Fin (C.card s))) ≃ ((s : S) → Fin (C.card s)) :=
    Equiv.piCongrRight (fun _ => Equiv.ulift)
  apply Fintype.sum_equiv e
  intro x
  rw [MeasureTheory.measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have h (s : S) : (C.asClassical.sourceLaw s) {x s} = ENNReal.ofReal (C.weights s (x s).down) :=
    (C.sourcePMF s).toMeasure_apply_singleton _ (.singleton _)
  simp only [h, ENNReal.toReal_ofReal ((C.weights_table _).1 _), smul_eq_mul]
  rfl

theorem law_mem_CH : C.law ∈ CH.{w} H O := by
  exact ⟨fun s => ULift.{w} (Fin (C.card s)), inferInstance,
    C.asClassical, funext C.asClassical_law⟩
end FiniteClassicalModel


theorem POVM.sum_tensor_effect {I J A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [Fintype B] (M : POVM I A) (N : POVM J B) :
    ∑ ab : A × B, tensorMatrix (M.effect ab.1) (N.effect ab.2) = 1 := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  change (∑ a, ∑ b, M.effect a i j * N.effect b k l) = _
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hm := congrArg (fun K : Matrix I I ℂ => K i j) M.complete
  have hn := congrArg (fun K : Matrix J J ℂ => K k l) N.complete
  simp only [Matrix.sum_apply] at hm hn
  rw [hm,hn]
  exact congrArg (fun K : Matrix (I × J) (I × J) ℂ => K (i,k) (j,l)) Matrix.one_kronecker_one

/-- A mixed-state bipartite quantum realization defines a genuine conditional
probability table at every pair of inputs. -/
theorem BellQuantumModel.law_isBehavior {X Y A B : Type*} [Fintype A] [Fintype B]
    (q : BellQuantumModel X Y A B) : IsBehavior q.law := by
  intro x y
  constructor
  · intro ab
    exact (Complex.le_def.mp (trace_mul_psd_nonneg q.state.positive
      (((q.alice x).positive ab.1).kronecker ((q.bob y).positive ab.2)))).1
  · change (∑ ab : A × B, Complex.reAddGroupHom ((q.state.matrix *
        tensorMatrix ((q.alice x).effect ab.1) ((q.bob y).effect ab.2)).trace)) = 1
    rw [← map_sum, ← Matrix.trace_sum, ← Finset.mul_sum, POVM.sum_tensor_effect,
      mul_one, q.state.trace_one]
    rfl

/-- A convex mixture of deterministic local strategies defines a probability
table, by taking the actual pushforward of the strategy weights at each setting. -/
theorem cloc_isBehavior {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {p : Behavior X Y A B} (hp : p ∈ Cloc X Y A B) : IsBehavior p := by
  classical
  rcases hp with ⟨w,hw,he⟩
  intro x y
  have h : (fun ab : A × B => p x y ab.1 ab.2) =
      finitePush (fun f : (X → A) × (Y → B) => (f.1 x, f.2 y)) w := by
    funext ⟨a,b⟩
    simp only [he, finitePush, Prod.mk.injEq]
  rw [h]
  exact finitePush_isTable _ _ hw


namespace Routing
variable {S T : Type*}
abbrev Fiber (f : S → T) (t : T) := {s : S // f s = t}

/-- Flatten a family of independent coordinates indexed by the fibers. -/
def flatten (f : S → T) (F : S → Type*) :
    (∀ t, (i : Fiber f t) → F i.1) ≃ (∀ s, F s) where
  toFun x s := x (f s) ⟨s,rfl⟩
  invFun y _ i := y i.1
  left_inv x := by
    funext t ⟨i,h⟩
    subst t
    rfl
  right_inv _ := rfl

/-- Regrouping finite scalar factors according to an arbitrary routing map. -/
theorem prod_fibers [Fintype S] [Fintype T] [DecidableEq T]
    {M : Type*} [CommMonoid M] (f : S → T) (g : S → M) :
    (∏ t, ∏ i : Fiber f t, g i.1) = ∏ s, g s := by
  rw [← Fintype.prod_sigma' (fun t (s : Fiber f t) => g s.1)]
  exact (Equiv.sigmaFiberEquiv f).prod_comp g

/-- Pull a POVM through a finite basis permutation. -/
def reindexPOVM {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype A] (m : POVM I A) (e : J ≃ I) : POVM J A where
  effect a := (m.effect a).submatrix e e
  positive a := (m.positive a).submatrix _
  complete := by
    ext i j
    rw [Matrix.sum_apply]
    change (∑ a, m.effect a (e i) (e j)) = _
    have h := congrArg (fun M : Matrix I I ℂ => M (e i) (e j)) m.complete
    simp only [Matrix.sum_apply] at h
    rw [h]
    simp only [Matrix.one_apply, e.injective.eq_iff]

end Routing

namespace QuantumModel
variable {V S T : Type*} [Fintype V] [Fintype S] [Fintype T]
  [DecidableEq V] [DecidableEq S] [DecidableEq T]
  {H : Network V S} {K : Network V T} {O : V → Type*} [∀ v, Fintype (O v)]
  (q : QuantumModel H O) (f : S → T)
open Routing

abbrev routedDim (t : T) (v : V) := Fintype.card ((i : Fiber f t) → Fin (q.dim i.1 v))

abbrev unpackShare (t : T) (v : V) :
    Fin (q.routedDim f t v) ≃ ((i : Fiber f t) → Fin (q.dim i.1 v)) :=
  (Fintype.equivFin _).symm

abbrev unpackSource (t : T) : SourceBasis (q.routedDim f) t ≃
    ((i : Fiber f t) → SourceBasis q.dim i.1) :=
  (Equiv.piCongrRight (fun v => q.unpackShare f t v)).trans
    (Equiv.piComm (fun (v : V) (i : Fiber f t) => Fin (q.dim i.1 v)))

abbrev unpackParty (v : V) : PartyBasis (q.routedDim f) v ≃ PartyBasis q.dim v :=
  (Equiv.piCongrRight (fun t => q.unpackShare f t v)).trans
    (flatten f (fun s => Fin (q.dim s v)))

abbrev unpackAll : GlobalBasis (q.routedDim f) ≃ GlobalBasis q.dim :=
  (Equiv.piCongrRight (q.unpackSource f)).trans (flatten f (SourceBasis q.dim))

abbrev routedState (t : T) : DensityMatrix (SourceBasis (q.routedDim f) t) where
  matrix := Matrix.of (fun i j => ∏ a : Fiber f t,
    (q.state a.1).matrix ((q.unpackSource f t i) a) ((q.unpackSource f t j) a))
  positive := posSemidef_entryProd Finset.univ
    (fun a : Fiber f t => (q.state a.1).matrix.submatrix
      (fun i => (q.unpackSource f t i) a) (fun i => (q.unpackSource f t i) a))
    (fun a => (q.state a.1).positive.submatrix (fun i => (q.unpackSource f t i) a))
  trace_one := by
    change (∑ i : SourceBasis (q.routedDim f) t, ∏ a : Fiber f t,
      (q.state a.1).matrix (q.unpackSource f t i a) (q.unpackSource f t i a)) = 1
    rw [(q.unpackSource f t).sum_comp
      (fun y => ∏ a : Fiber f t, (q.state a.1).matrix (y a) (y a))]
    rw [← Fintype.prod_sum (fun (a : Fiber f t) (z : SourceBasis q.dim a.1) =>
      (q.state a.1).matrix z z)]
    change (∏ a : Fiber f t, (q.state a.1).matrix.trace) = 1
    simp [fun (a : Fiber f t) => (q.state a.1).trace_one]

/-- Absorb old sources into containing target supports. A target receiving
several old sources carries their tensor product; unused targets get only
one-dimensional systems. No extra recipients gain nontrivial systems. -/
abbrev route (h : ∀ s, H.support s ⊆ K.support (f s)) : QuantumModel K O where
  dim := q.routedDim f
  dim_pos t v := by
    rw [routedDim, Fintype.card_pi]
    exact Finset.prod_pos fun a _ => by simpa using q.dim_pos a.1 v
  dim_absent t v hv := by
    rw [routedDim, Fintype.card_pi]
    apply Finset.prod_eq_one
    intro a _
    rw [Fintype.card_fin]
    apply q.dim_absent
    intro hvs
    exact hv (a.2 ▸ h a.1 hvs)
  state := q.routedState f
  measure v := reindexPOVM (q.measure v) (q.unpackParty f v)

theorem route_state_entries (h : ∀ s, H.support s ⊆ K.support (f s))
    (i j : GlobalBasis (q.routedDim f)) :
    (q.route f h).stateMatrix i j = q.stateMatrix (q.unpackAll f i) (q.unpackAll f j) := by
  change (∏ t, ∏ a : Fiber f t, (q.state a.1).matrix
    (q.unpackSource f t (i t) a) (q.unpackSource f t (j t) a)) = _
  have he (t : T) (a : Fiber f t) (z : GlobalBasis (q.routedDim f)) :
      q.unpackSource f t (z t) a = q.unpackAll f z a.1 := by
    rcases a with ⟨a,rfl⟩
    rfl
  simp_rw [he]
  exact prod_fibers f (fun s : S => (q.state s).matrix (q.unpackAll f i s) (q.unpackAll f j s))

theorem route_effect_entries (h : ∀ s, H.support s ⊆ K.support (f s))
    (o : Outcomes O) (i j : GlobalBasis (q.routedDim f)) :
    (q.route f h).effectMatrix o i j = q.effectMatrix o (q.unpackAll f i) (q.unpackAll f j) := rfl

/-- Born probabilities are invariant under absorbing any collection of
independent sources into their containing supports. -/
theorem route_law (h : ∀ s, H.support s ⊆ K.support (f s)) (o : Outcomes O) :
    (q.route f h).law o = q.law o := by
  unfold law Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, q.route_state_entries, q.route_effect_entries]
  congr 1
  apply Fintype.sum_equiv (q.unpackAll f)
  intro i
  apply Fintype.sum_equiv (q.unpackAll f)
  intro j
  rfl

end QuantumModel


namespace Routing
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]

/-- Regrouping arbitrary hidden spaces is a measurable isomorphism. No
countability, regular conditional probabilities or standard-Borel assumptions
are required. -/
def flattenMeasurable (f : S → T) (Ω : S → Type*) [∀ s, MeasurableSpace (Ω s)] :
    (∀ t, (a : Fiber f t) → Ω a.1) ≃ᵐ (∀ s, Ω s) where
  toEquiv := flatten f Ω
  measurable_toFun := measurable_pi_iff.mpr fun s =>
    (measurable_pi_apply (⟨s,rfl⟩ : Fiber f (f s))).comp (measurable_pi_apply (f s))
  measurable_invFun := measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun a =>
    measurable_pi_apply a.1

theorem measurePreserving_flatten (f : S → T) (Ω : S → Type*) [∀ s, MeasurableSpace (Ω s)]
    (μ : ∀ s, Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)] :
    MeasurePreserving (flattenMeasurable f Ω)
      (Measure.pi (fun t => Measure.pi (fun a : Fiber f t => μ a.1))) (Measure.pi μ) where
  measurable := (flattenMeasurable f Ω).measurable
  map_eq := by
    refine (Measure.pi_eq (fun sets hs => ?_)).symm
    have h : (flattenMeasurable f Ω) ⁻¹' Set.pi Set.univ sets =
        Set.pi Set.univ (fun t => Set.pi Set.univ (fun a : Fiber f t => sets a.1)) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h t a
        rcases a with ⟨s,rfl⟩
        exact h s
      · intro h s
        exact h (f s) ⟨s,rfl⟩
    rw [MeasurableEquiv.map_apply, h, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact prod_fibers f (fun s => μ s (sets s))

end Routing

namespace ClassicalModel
variable {V S T : Type*} [Fintype V] [Fintype S] [Fintype T]
  [DecidableEq V] [DecidableEq S] [DecidableEq T]
  {H : Network V S} {K : Network V T} {O : V → Type*} [∀ v, Fintype (O v)]
  {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)] (C : ClassicalModel H O Ω) (f : S → T)
open Routing

abbrev route (h : ∀ s, H.support s ⊆ K.support (f s)) :
    ClassicalModel K O (fun t => (a : Fiber f t) → Ω a.1) where
  sourceLaw t := Measure.pi (fun a : Fiber f t => C.sourceLaw a.1)
  sourceLaw_probability t := by
    let : ∀ s, IsProbabilityMeasure (C.sourceLaw s) := C.sourceLaw_probability
    infer_instance
  response v x := C.response v (fun a => x ⟨f a.1,h a.1 a.2⟩ ⟨a.1,rfl⟩)
  response_table v x := C.response_table v _
  response_measurable v o := (C.response_measurable v o).comp
    (measurable_pi_iff.mpr fun a : H.Incident v =>
      (measurable_pi_apply (⟨a.1,rfl⟩ : Fiber f (f a.1))).comp
       (measurable_pi_apply (⟨f a.1,h a.1 a.2⟩ : K.Incident v)))

theorem route_law (h : ∀ s, H.support s ⊆ K.support (f s)) (o : Outcomes O) :
    (C.route f h).law o = C.law o := by
  let : ∀ s, IsProbabilityMeasure (C.sourceLaw s) := C.sourceLaw_probability
  exact (measurePreserving_flatten f Ω C.sourceLaw).integral_comp'
    (fun x => C.conditionalLaw x o)

end ClassicalModel


namespace Network
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] (H : Network V S)

abbrev ReducedSource := {t : Finset V // t ∈ H.reducedSupports}

def reduced : Network V H.ReducedSource where
  support t := t.1

theorem mem_reducedSupports_iff (t : Finset V) : t ∈ H.reducedSupports ↔
    ((∃ s, H.support s = t) ∧ t.Nonempty ∧ ∀ s, t ⊆ H.support s → t = H.support s) ∨
      ∃ v, (∀ s, v ∉ H.support s) ∧ {v} = t := by
  classical
  simp [reducedSupports, and_assoc]

theorem exists_reduced_above {s : S} (hs : (H.support s).Nonempty) :
    ∃ t : H.ReducedSource, H.support s ⊆ t.1 := by
  classical
  let candidates := Finset.univ.filter (fun a : S => H.support s ⊆ H.support a)
  obtain ⟨a, ha, hm⟩ := candidates.exists_max_image (fun a => (H.support a).card)
    (show candidates.Nonempty from ⟨s, by simp [candidates]⟩)
  have has : H.support s ⊆ H.support a := (Finset.mem_filter.mp ha).2
  refine ⟨⟨H.support a, (H.mem_reducedSupports_iff _).mpr
    (Or.inl ⟨⟨a,rfl⟩, hs.mono has, fun b hab => ?_⟩)⟩, has⟩
  exact Finset.eq_of_subset_of_card_le hab (hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, has.trans hab⟩))

theorem reduced_covers (v : V) : ∃ t : H.ReducedSource, v ∈ t.1 := by
  classical
  by_cases hv : ∃ s, v ∈ H.support s
  · obtain ⟨s, hs⟩ := hv
    obtain ⟨t, ht⟩ := H.exists_reduced_above (show (H.support s).Nonempty from ⟨v, hs⟩)
    exact ⟨t, ht hs⟩
  · exact ⟨⟨{v}, (H.mem_reducedSupports_iff _).mpr
      (.inr ⟨v,fun s h => hv ⟨s,h⟩,rfl⟩)⟩, by simp⟩

theorem reduced_nonempty [Nonempty V] : Nonempty H.ReducedSource := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (H.reduced_covers v).elim fun t _ => ⟨t⟩

theorem exists_route_to_reduced [Nonempty V] :
    ∃ f : S → H.ReducedSource, ∀ s, H.support s ⊆ H.reduced.support (f s) := by
  classical
  apply Classical.axiomOfChoice (r := fun (s : S) (t : H.ReducedSource) => H.support s ⊆ H.reduced.support t)
  intro s
  by_cases hs : (H.support s).Nonempty
  · exact H.exists_reduced_above hs
  · obtain ⟨t⟩ := H.reduced_nonempty
    exact ⟨t, fun v hv => False.elim (hs ⟨v,hv⟩)⟩

theorem exists_route_from_reduced (hcov : ∀ v, ∃ s, v ∈ H.support s) :
    ∃ f : H.ReducedSource → S, ∀ t, H.reduced.support t ⊆ H.support (f t) := by
  classical
  apply Classical.axiomOfChoice (r := fun (t : H.ReducedSource) (s : S) => H.reduced.support t ⊆ H.support s)
  intro t
  rcases (H.mem_reducedSupports_iff t.1).mp t.2 with ⟨⟨s,hs⟩,_,_⟩ | ⟨v,hv,_⟩
  · exact ⟨s, hs.symm.subset⟩
  · obtain ⟨s,hs⟩ := hcov v
    exact False.elim (hv s hs)

theorem sourceSeparated_reduced_iff (U W : Finset V) :
    H.reduced.SourceSeparated U W ↔ H.SourceSeparated U W := by
  classical
  constructor
  · rintro ⟨hUW,h⟩
    refine ⟨hUW, fun s => ?_⟩
    by_cases hs : (H.support s).Nonempty
    · obtain ⟨t,ht⟩ := H.exists_reduced_above hs
      exact (h t).imp (fun d => d.mono_left ht) (fun d => d.mono_left ht)
    · left
      simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  · rintro ⟨hUW,h⟩
    refine ⟨hUW, fun t => ?_⟩
    rcases (H.mem_reducedSupports_iff t.1).mp t.2 with ⟨⟨s,hs⟩,_,_⟩ | ⟨v,_,hv⟩
    · change Disjoint t.1 U ∨ Disjoint t.1 W
      rw [← hs]
      exact h s
    · change Disjoint t.1 U ∨ Disjoint t.1 W
      rw [← hv]
      by_cases hu : v ∈ U
      · right
        simpa using (Finset.disjoint_left.mp hUW hu : v ∉ W)
      · left; simpa using hu
end Network

section ModelRouting
variable {V S T : Type*} [Fintype V] [Fintype S] [Fintype T] [DecidableEq V]
    [DecidableEq S] [DecidableEq T] {H : Network V S} {K : Network V T}
    {O : V → Type*} [∀ v, Fintype (O v)]

theorem QH_subset_of_route (f : S → T) (h : ∀ s, H.support s ⊆ K.support (f s)) :
    QH H O ⊆ QH K O := by
  rintro p ⟨q,rfl⟩
  exact ⟨q.route f h, funext (q.route_law f h)⟩

theorem QH_subset_reduced [Nonempty V] : QH H O ⊆ QH H.reduced O := by
  obtain ⟨f,hf⟩ := H.exists_route_to_reduced
  exact QH_subset_of_route f hf

theorem QH_reduced_eq_of_covered [Nonempty V] (hv : ∀ v, ∃ s, v ∈ H.support s) :
    QH H.reduced O = QH H O := by
  obtain ⟨f,hf⟩ := H.exists_route_from_reduced hv
  exact Set.Subset.antisymm (QH_subset_of_route f hf) QH_subset_reduced
end ModelRouting

section ClassicalSetRouting
universe w
variable {V : Type*} {S T : Type} [Fintype V] [Fintype S] [Fintype T] [DecidableEq V]
    [DecidableEq S] [DecidableEq T] {H : Network V S} {K : Network V T}
    {O : V → Type*} [∀ v, Fintype (O v)]

theorem CH_subset_of_route (f : S → T) (h : ∀ s, H.support s ⊆ K.support (f s)) :
    CH.{w} H O ⊆ CH.{w} K O := by
  rintro p ⟨Ω,m,C,rfl⟩
  letI := m
  exact ⟨fun t => (a : Routing.Fiber f t) → Ω a.1, inferInstance, C.route f h, funext (C.route_law f h)⟩

end ClassicalSetRouting

section EmptyVertex
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S] [IsEmpty V]
variable (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)]

def emptyFiniteModel : FiniteClassicalModel H O where
  card _ := 1
  card_pos _ := Nat.zero_lt_one
  weights _ _ := 1
  weights_table _ := ⟨fun _ => zero_le_one, by simp⟩
  response v := isEmptyElim v
  response_table v := isEmptyElim v

theorem empty_table_eq_one {p : Outcomes O → ℝ} (hp : IsTable p) : p = fun _ => 1 := by
  funext o
  simpa [Subsingleton.elim (default : Outcomes O) o] using hp.2

theorem QH_eq_empty_vertex : QH H O = {fun _ => 1} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact empty_table_eq_one O q.law_isTable
  · intro h
    have C := emptyFiniteModel H O
    have e := empty_table_eq_one O C.asQuantum.law_isTable
    exact ⟨C.asQuantum, e.trans (Set.mem_singleton_iff.mp h).symm⟩

theorem CH_eq_empty_vertex.{w} : CH.{w} H O = {fun _ => 1} := by
  ext p
  constructor
  · rintro ⟨Ω,m,q,rfl⟩
    letI := m
    exact empty_table_eq_one O q.law_isTable
  · intro h
    have C := emptyFiniteModel H O
    have e := empty_table_eq_one O C.asQuantum.law_isTable
    have e' : C.law = p := ((funext C.asQuantum_law).symm.trans e).trans (Set.mem_singleton_iff.mp h).symm
    exact e' ▸ C.law_mem_CH
end EmptyVertex

section TotalReduction
variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
  (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)]

theorem QH_subset_reduced_all : QH H O ⊆ QH H.reduced O := by
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let : IsEmpty V := hv
    rw [QH_eq_empty_vertex, QH_eq_empty_vertex]
  | inr hv =>
    let : Nonempty V := hv
    exact QH_subset_reduced

theorem CH_subset_reduced_all.{w} : CH.{w} H O ⊆ CH.{w} H.reduced O := by
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let : IsEmpty V := hv
    rw [CH_eq_empty_vertex, CH_eq_empty_vertex]
  | inr hv =>
    let : Nonempty V := hv
    obtain ⟨f,h⟩ := H.exists_route_to_reduced
    exact CH_subset_of_route f h

theorem CH_reduced_eq_of_covered.{w} (hc : ∀ v, ∃ s, v ∈ H.support s) :
    CH.{w} H.reduced O = CH.{w} H O := by
  obtain ⟨f,hf⟩ := H.exists_route_from_reduced hc
  exact Set.Subset.antisymm (CH_subset_of_route f hf) (CH_subset_reduced_all H O)

end TotalReduction

end BellEmbeddings
