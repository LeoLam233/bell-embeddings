import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
Finite table calculations for the constructive half of Proposition 2.1.
Their inputs are joint masses, not an oracle for a conditional distribution.
-/
namespace BellEmbeddings.Forest

open scoped BigOperators

variable {B D W : Type*} [Fintype B]

/-- Marginal after forgetting the first coordinate (the new block). -/
noncomputable def rowMass (p : B → D → ℝ) (d : D) : ℝ := ∑ b, p b d

/-- The conditional row at the already generated data; an unreachable row
returns the point mass at the chosen default output. -/
noncomputable def conditionalRow (p : B → D → ℝ) (b₀ : B) (d : D) (b : B) : ℝ := by
  classical
  exact if rowMass p d = 0 then (if b = b₀ then 1 else 0) else p b d / rowMass p d

theorem rowMass_nonneg (p : B → D → ℝ) (hp : ∀ b d, 0 ≤ p b d) (d : D) :
    0 ≤ rowMass p d := Finset.sum_nonneg fun b _ => hp b d

theorem entry_le_rowMass (p : B → D → ℝ) (hp : ∀ b d, 0 ≤ p b d) (b : B) (d : D) :
    p b d ≤ rowMass p d := by
  classical
  exact Finset.single_le_sum (fun a _ => hp a d) (Finset.mem_univ b)

theorem conditionalRow_nonneg (p : B → D → ℝ) (hp : ∀ b d, 0 ≤ p b d)
    (b₀ : B) (d : D) (b : B) : 0 ≤ conditionalRow p b₀ d b := by
  classical
  by_cases h : rowMass p d = 0
  · by_cases h' : b = b₀ <;> simp [conditionalRow, h, h']
  · simpa [conditionalRow, h] using div_nonneg (hp b d) (rowMass_nonneg p hp d)

theorem conditionalRow_sum (p : B → D → ℝ) (b₀ : B) (d : D) :
    ∑ b, conditionalRow p b₀ d b = 1 := by
  classical
  by_cases h : rowMass p d = 0
  · simp [conditionalRow, h]
  · simp only [conditionalRow, h, ite_false]
    rw [← Finset.sum_div]
    exact div_self h

/-- Gluing the computed row to its data marginal recovers every original cell,
including zero-mass data; no strict positivity assumption is introduced. -/
theorem rowMass_mul_conditionalRow (p : B → D → ℝ) (hp : ∀ b d, 0 ≤ p b d)
    (b₀ : B) (d : D) (b : B) : rowMass p d * conditionalRow p b₀ d b = p b d := by
  classical
  by_cases h : rowMass p d = 0
  · have hz : p b d = 0 := le_antisymm ((entry_le_rowMass p hp b d).trans h.le) (hp b d)
    simp [h, hz]
  · simp only [conditionalRow, h, ite_false]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

/-- Local reconstruction with spectator variables independent of the entire
block and its conditioning data. This is the leaf-to-root product step. -/
theorem local_gluing_with_spectator (p : B → D → ℝ) (hp : ∀ b d, 0 ≤ p b d)
    (b₀ : B) (r : W → ℝ) (d : D) (w : W) (b : B) :
    (∑ a, p a d * r w) * conditionalRow p b₀ d b = p b d * r w := by
  classical
  rw [← Finset.sum_mul]
  change rowMass p d * r w * conditionalRow p b₀ d b = _
  calc
    _ = (rowMass p d * conditionalRow p b₀ d b) * r w := by ring
    _ = _ := by rw [rowMass_mul_conditionalRow p hp]

/-- A finite source can sample an entire table of independent conditional
responses.  Its entry at each possible input has the prescribed law. -/
noncomputable def tableSeedWeight {I : Type*} [Fintype I] {A : I → Type*}
    (k : (i : I) → A i → ℝ) (t : (i : I) → A i) : ℝ := ∏ i, k i (t i)

theorem tableSeedWeight_nonneg {I : Type*} [Fintype I] {A : I → Type*}
    (k : (i : I) → A i → ℝ) (hk : ∀ i a, 0 ≤ k i a) (t : (i : I) → A i) :
    0 ≤ tableSeedWeight k t := Finset.prod_nonneg fun i _ => hk i (t i)

theorem tableSeedWeight_sum {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)]
    (k : (i : I) → A i → ℝ) (hk : ∀ i, ∑ a, k i a = 1) :
    ∑ t, tableSeedWeight k t = 1 := by
  simp only [tableSeedWeight, ← Fintype.prod_sum, hk, Finset.prod_const_one]

/-- Exact finite product expectation identity, also on an empty family. -/
theorem tableSeedWeight_productTest {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] (k f : (i : I) → A i → ℝ) :
    (∑ t, tableSeedWeight k t * (∏ i, f i (t i))) = ∏ i, ∑ a, k i a * f i a := by
  simp only [tableSeedWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => k i a * f i a)).symm

/-- Marginal reading just one coordinate of the finite source seed.
All other rows may be different kernels and need only be normalized. -/
theorem tableSeedWeight_eval {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (k : I → A → ℝ) (hk : ∀ i, ∑ a, k i a = 1)
    (j : I) (b : A) :
    (∑ t : I → A, if t j = b then tableSeedWeight k t else 0) = k j b := by
  classical
  let mask : I → A → ℝ := fun i a => if i = j then (if a = b then 1 else 0) else 1
  have hmask (t : I → A) : (∏ i, mask i (t i)) = (if t j = b then 1 else 0) := by
    exact Fintype.prod_ite_eq' j (fun i => if t i = b then 1 else 0)
  have hrow (i : I) : (∑ a, k i a * mask i a) = (if i = j then k i b else 1) := by
    by_cases hi : i = j
    · subst i
      simp [mask, mul_ite]
    · simp [mask, hi, hk]
  calc
    _ = (∑ t, tableSeedWeight k t * (∏ i, mask i (t i))) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hmask]
      by_cases heq : t j = b <;> simp [heq]
    _ = ∏ i, ∑ a, k i a * mask i a := tableSeedWeight_productTest k mask
    _ = k j b := by simp only [hrow, Fintype.prod_ite_eq']

/-- Give each independent source a complete bundle of independent finite
seeds. Each party seed may be assigned to any one source, with no injectivity
constraint: reading only its assigned coordinate gives precisely the desired
product distribution. The unused coordinates are normalized out. -/
theorem assigned_source_seed_test {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] {T : V → Type*} [∀ v, Fintype (T v)]
    (k f : ∀ v, T v → ℝ) (hk : ∀ v, ∑ t, k v t = 1) (owner : V → S) :
    (∑ z : S → ((v : V) → T v),
      (∏ s, tableSeedWeight k (z s)) * ∏ v, f v (z (owner v) v)) =
      ∏ v, ∑ t, k v t * f v t := by
  classical
  let test (s : S) (v : V) (t : T v) : ℝ := if s = owner v then f v t else 1
  have regroup (z : S → ((v : V) → T v)) :
      (∏ s, ∏ v, test s v (z s v)) = ∏ v, f v (z (owner v) v) := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro v _
    exact Fintype.prod_ite_eq' (owner v) _
  have onetest (s : S) (v : V) : (∑ t, k v t * test s v t) =
      (if s = owner v then ∑ t, k v t * f v t else 1) := by
    by_cases h : s = owner v <;> simp [test, h, hk]
  calc
    _ = ∏ s, ∑ u, tableSeedWeight k u * (∏ v, test s v (u v)) := by
      simp_rw [← regroup]
      exact tableSeedWeight_productTest (fun _ => tableSeedWeight k)
        (fun s u => ∏ v, test s v (u v))
    _ = ∏ s, ∏ v, ∑ t, k v t * test s v t := by
      apply Finset.prod_congr rfl
      intro s _
      exact tableSeedWeight_productTest k (test s)
    _ = _ := by
      rw [Finset.prod_comm]
      simp only [onetest, Fintype.prod_ite_eq']

end BellEmbeddings.Forest
