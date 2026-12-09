import I3322.MainTheorems
import BellEmbeddings.Dilation
import I3322.QuantumSupremum
import BellEmbeddings.Model
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-! Realize every pure-projective I3322 strategy by an actual finite mixed-POVM
Bell model, transfer its score exactly, and attain the supremum on its closure. -/
noncomputable section
namespace BellEmbeddings.I3322Bridge
open Matrix
open scoped BigOperators ComplexOrder

private def effect {n : ℕ} (M : I3322.OrthogonalProjection n) (b : Bool) :
    Matrix (Fin n) (Fin n) ℂ := if b then M.matrix else 1 - M.matrix

private theorem effect_positive {n : ℕ} (M : I3322.OrthogonalProjection n) (b : Bool) :
    (effect M b).PosSemidef := by
  have herm : (effect M b).conjTranspose = effect M b := by
    cases b <;> simp [effect, Matrix.conjTranspose_sub, M.hermitian]
  have idem : effect M b * effect M b = effect M b := by
    cases b <;> simp [effect, sub_mul, mul_sub, M.idempotent]
  have h := Matrix.posSemidef_conjTranspose_mul_self (effect M b)
  rwa [herm,idem] at h

private def projectionPOVM {n : ℕ} (M : I3322.OrthogonalProjection n) :
    POVM (Fin n) Bool := ⟨effect M,effect_positive M, by simp [Fintype.sum_bool,effect]⟩

private def coefs (S : I3322.QuantumStrategy) (z : Fin S.dimA × Fin S.dimB) : ℂ :=
  S.state z.1 z.2

private def rawDensity (S : I3322.QuantumStrategy) :=
  Matrix.vecMulVec (coefs S) (star (coefs S))

private theorem raw_trace (S : I3322.QuantumStrategy) :
    (rawDensity S).trace = (S.stateNormSq : ℂ) := by
  simp only [rawDensity, Matrix.trace_vecMulVec, dotProduct, coefs, Pi.star_apply,
    Fintype.sum_prod_type, I3322.QuantumStrategy.stateNormSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Complex.mul_conj _

private def density (S : I3322.QuantumStrategy) :
    DensityMatrix (Fin S.dimA × Fin S.dimB) where
  matrix := ((S.stateNormSq : ℂ)⁻¹) • rawDensity S
  positive := (Matrix.posSemidef_vecMulVec_self_star _).smul
    (by exact inv_nonneg.mpr (by exact_mod_cast S.stateNormSq_pos'.le))
  trace_one := by
    rw [Matrix.trace_smul, smul_eq_mul,raw_trace,inv_mul_cancel₀]
    exact_mod_cast S.stateNormSq_ne_zero

/-- The constructed law uses the same two dimensions and measurements, with
normalization moved to the rank-one density operator. -/
def toModel (S : I3322.QuantumStrategy) : BellQuantumModel (Fin 3) (Fin 3) Bool Bool where
  dimA := S.dimA
  dimB := S.dimB
  dimA_pos := S.dimA_pos
  dimB_pos := S.dimB_pos
  state := density S
  alice x := projectionPOVM (S.alice x)
  bob y := projectionPOVM (S.bob y)

private theorem raw_numerator (S : I3322.QuantumStrategy)
    (M : Matrix (Fin S.dimA) (Fin S.dimA) ℂ)
    (N : Matrix (Fin S.dimB) (Fin S.dimB) ℂ) :
    (rawDensity S * tensorMatrix M N).trace = S.bornNumerator M N := by
  rw [Matrix.trace_mul_comm,rawDensity,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec]
  simp only [dotProduct,Matrix.mulVec,coefs,Pi.star_apply,tensorMatrix,
    Fintype.sum_prod_type,I3322.QuantumStrategy.bornNumerator,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem toModel_entry (S : I3322.QuantumStrategy) (x y : Fin 3) (a b : Bool) :
    (toModel S).law x y a b = S.expectation (effect (S.alice x) a) (effect (S.bob y) b) := by
  change ((((S.stateNormSq : ℂ)⁻¹ • rawDensity S) *
    tensorMatrix (effect (S.alice x) a) (effect (S.bob y) b)).trace).re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,raw_numerator, ← Complex.ofReal_inv]
  simp only [I3322.QuantumStrategy.expectation,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_inv_mul]

/-- The continuous I3322 linear functional, with outcome-1 interpreted as true.
Marginals use a fixed unused input; no non-signalling premise occurs here. -/
def score (p : Behavior (Fin 3) (Fin 3) Bool Bool) : ℝ :=
  -(p 1 0 true true + p 1 0 true false) -
   (p 0 0 true true + p 0 0 false true) -
   2 * (p 0 1 true true + p 0 1 false true) +
   p 0 0 true true + p 0 1 true true + p 1 0 true true + p 1 1 true true -
   p 0 2 true true + p 1 2 true true - p 2 0 true true + p 2 1 true true

theorem continuous_score : Continuous score := by unfold score; fun_prop

private theorem true_true (S : I3322.QuantumStrategy) (x y : Fin 3) :
    (toModel S).law x y true true = S.joint x y := toModel_entry _ _ _ _ _

private theorem alice_marginal (S : I3322.QuantumStrategy) (x y : Fin 3) :
    (toModel S).law x y true true + (toModel S).law x y true false = S.aliceMarginal x := by
  simp only [toModel_entry, effect, Bool.false_eq_true, ite_false, ite_true,
    I3322.QuantumSupremumAux.expectation_sub_right, I3322.QuantumStrategy.aliceMarginal]
  abel

private theorem bob_marginal (S : I3322.QuantumStrategy) (x y : Fin 3) :
    (toModel S).law x y true true + (toModel S).law x y false true = S.bobMarginal y := by
  simp only [toModel_entry, effect, Bool.false_eq_true, ite_false, ite_true,
    I3322.QuantumSupremumAux.expectation_sub_left, I3322.QuantumStrategy.bobMarginal]
  abel

/-- The functional agrees with the exact original normalization on every strategy. -/
theorem score_eq_value (S : I3322.QuantumStrategy) : score (toModel S).law = S.value := by
  rw [score, alice_marginal, bob_marginal, bob_marginal]
  simp only [true_true, I3322.QuantumStrategy.value]

/-- Maximizing over the compact closure of *actual pure-projective behaviors*
produces a witness in the closure of our full finite, mixed, arbitrary-POVM model. -/
theorem exists_maximizer_in_Cqa :
    ∃ p ∈ Cqa (Fin 3) (Fin 3) Bool Bool, score p = I3322.quantumSupremum := by
  let R := Set.range (fun S : I3322.QuantumStrategy => (toModel S).law)
  have hcube : R ⊆ Set.Icc 0 1 := by
    rintro _ ⟨S, rfl⟩
    have hb := (toModel S).law_isBehavior
    exact ⟨fun x y a b => (hb x y).1 (a,b), fun x y a b => (hb x y).le_one (a,b)⟩
  have hcompact : IsCompact (closure R) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hcube isClosed_Icc)
  have hne : (closure R).Nonempty :=
    ⟨_,subset_closure (Set.mem_range_self I3322.QuantumStrategy.trivial)⟩
  obtain ⟨p,hp,hm⟩ := hcompact.exists_isMaxOn hne continuous_score.continuousOn
  have hbound : R ⊆ {z | score z ≤ I3322.quantumSupremum} := by
    rintro _ ⟨S,rfl⟩
    rw [Set.mem_setOf_eq,score_eq_value]
    exact le_csSup I3322.quantumValues_bddAbove (Set.mem_range_self S)
  have hUpper := closure_minimal hbound (isClosed_le continuous_score continuous_const) hp
  have hLower : I3322.quantumSupremum ≤ score p := by
    apply csSup_le I3322.quantumValues_nonempty
    rintro _ ⟨S,rfl⟩
    rw [← score_eq_value]
    exact isMaxOn_iff.mp hm _ (subset_closure (Set.mem_range_self S))
  refine ⟨p, ?_, le_antisymm hUpper hLower⟩
  apply closure_mono (s := R) _ hp
  rintro _ ⟨S,rfl⟩
  exact ⟨toModel S,rfl⟩

/-- Convert a normalized finite pure strategy with projective effects to
Pauwels' concrete coefficient-matrix strategy, without assuming real entries. -/
private def asI3322 {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (p : Dilation.BinaryProjective (Fin 3) (Fin 3) (Fin n) (Fin m)) : I3322.QuantumStrategy where
  dimA := n
  dimB := m
  dimA_pos := hn
  dimB_pos := hm
  state := p.coeff
  stateNormSq_pos := by rw [p.normalized]; exact zero_lt_one
  alice x := ⟨p.alice x,p.alice_hermitian x,p.alice_idempotent x⟩
  bob y := ⟨p.bob y,p.bob_hermitian y,p.bob_idempotent y⟩

/-- All entries, including both complements, are preserved under the translation. -/
private theorem asI3322_law {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (p : Dilation.BinaryProjective (Fin 3) (Fin 3) (Fin n) (Fin m)) :
    (toModel (asI3322 hn hm p)).law = p.law := by
  funext x y a b
  rw [toModel_entry]
  have hnorm : (asI3322 hn hm p).stateNormSq = 1 := p.normalized
  rw [I3322.QuantumStrategy.expectation,hnorm,div_one]
  change (∑ i,∑ j,∑ k,∑ l, star (p.coeff i j) *
    (if a then p.alice x else 1 - p.alice x) i k *
    (if b then p.bob y else 1 - p.bob y) j l * p.coeff k l).re = _
  unfold Dilation.BinaryProjective.law
  rw [Dilation.pureBell_entries]

/-- Actual representation equivalence for every mixed finite state and binary
POVM, not just for pure input states, commuting effects, or equal dimensions. -/
theorem exists_equivalent_strategy (q : BellQuantumModel (Fin 3) (Fin 3) Bool Bool) :
    ∃ S : I3322.QuantumStrategy, (toModel S).law = q.law := by
  obtain ⟨n,m,hn,hm,p,hlaw⟩ := Dilation.exists_fin_pure_projective q
  exact ⟨asI3322 hn hm p,(asI3322_law hn hm p).trans hlaw⟩

theorem score_ne_supremum (q : BellQuantumModel (Fin 3) (Fin 3) Bool Bool) :
    score q.law ≠ I3322.quantumSupremum := by
  obtain ⟨S,hS⟩ := exists_equivalent_strategy q
  rw [← hS,score_eq_value]
  exact I3322.finiteDimensional_nonattainment S

/-- A genuine three-setting, two-answer quantum-closure behavior absent from
the literal set of all finite-dimensional mixed, arbitrary-POVM behaviors. -/
theorem missing_point : ∃ p, p ∈ Cqa (Fin 3) (Fin 3) Bool Bool \ Cq (Fin 3) (Fin 3) Bool Bool := by
  obtain ⟨p,hp,hm⟩ := exists_maximizer_in_Cqa
  refine ⟨p,hp,?_⟩
  rintro ⟨q,rfl⟩
  exact score_ne_supremum q hm

theorem not_isClosed_Cq : ¬ IsClosed (Cq (Fin 3) (Fin 3) Bool Bool) := by
  intro hc
  obtain ⟨p,hp,hq⟩ := missing_point
  change p ∈ closure (Cq (Fin 3) (Fin 3) Bool Bool) at hp
  rw [hc.closure_eq] at hp
  exact hq hp

end BellEmbeddings.I3322Bridge
