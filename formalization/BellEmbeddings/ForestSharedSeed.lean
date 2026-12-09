import BellEmbeddings.Foundations
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-! Ancillary quantitative statement in the proof of Proposition 2.1.
A deterministic response for each input can share ONE seed with at most
1+n(b-1) atoms, not the b^n atoms of the independent product. The proof
uses the exact dimension of independent marginal coordinates. No assumption
of strictly positive probabilities or of a nonempty input type is needed. -/
noncomputable section
open scoped BigOperators
namespace BellEmbeddings.Forest
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

/-- A nonempty normalized finite seed and one deterministic readout per input.
The distinguished b₀ merely names the omitted coordinate in the argument. -/
theorem common_seed_card_bound (b₀ : B) (k : D → B → ℝ)
    (hpos : ∀ d b, 0 ≤ k d b) (hmass : ∀ d, ∑ b, k d b = 1) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1 + Fintype.card D * (Fintype.card B - 1) ∧
      ∃ (w : Fin n → ℝ) (f : Fin n → D → B), (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧
        ∀ d b, (∑ i, if f i d = b then w i else 0) = k d b := by
  classical
  let J := D × {b : B // b ≠ b₀}
  let v (t : D → B) (j : J) : ℝ := if t j.1 = j.2.1 then 1 else 0
  let target (j : J) : ℝ := k j.1 j.2.1
  have hk : (∑ t, tableSeedWeight k t • v t) = target := by
    funext j
    simpa [v, target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
      using tableSeedWeight_eval k hmass j.1 j.2.1
  have hmem : target ∈ convexHull ℝ (Set.range v) := by
    rw [← hk]
    exact (convex_convexHull ℝ (Set.range v)).sum_mem
      (fun t _ => tableSeedWeight_nonneg k hpos t) (tableSeedWeight_sum k hmass)
      (fun t _ => subset_convexHull ℝ _ ⟨t, rfl⟩)
  obtain ⟨I, fi, z, w, hz, hi, hw, hs, hbar⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  letI := fi
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (r := fun i (t : D → B) => v t = z i)
    (fun i => hz ⟨i, rfl⟩)
  have hvec : (∑ i, w i • v (f i)) = target := by simpa only [hf] using hbar
  let q (d : D) (b : B) : ℝ := ∑ i, if f i d = b then w i else 0
  have off (d : D) (b : B) (hb : b ≠ b₀) : q d b = k d b := by
    simpa [q, v, target, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
      using congrFun hvec ((d, ⟨b,hb⟩) : J)
  have rows (d : D) : ∑ b, q d b = 1 := by
    unfold q; rw [Finset.sum_comm]; simpa using hs
  have allCells (d : D) (b : B) : q d b = k d b := by
    by_cases hh : b = b₀
    · subst b
      have hq := rows d
      have hreal := hmass d
      rw [Fintype.sum_eq_add_sum_subtype_ne _ b₀] at hq
      rw [Fintype.sum_eq_add_sum_subtype_ne _ b₀] at hreal
      have hcoeff : (∑ x : {b : B // b ≠ b₀}, q d x.1) =
          ∑ x : {b : B // b ≠ b₀}, k d x.1 :=
        Finset.sum_congr rfl (fun x _ => off d x.1 x.2)
      linarith
    · exact off d b hh
  have hdim : Module.finrank ℝ (J → ℝ) = Fintype.card D * (Fintype.card B - 1) := by
    simp [J, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have bound : Fintype.card I ≤ Module.finrank ℝ (J → ℝ) + 1 :=
    hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hin : Nonempty I := by
    by_contra hh
    letI : IsEmpty I := not_nonempty_iff.mp hh
    simpa using hs
  let e := Fintype.equivFin I
  refine ⟨_, Fintype.card_pos_iff.mpr hin, by simpa [hdim, Nat.add_comm] using bound,
    fun i => w (e.symm i), fun i => f (e.symm i), fun i => hw (e.symm i),
    (e.symm.sum_comp w).trans hs, ?_⟩
  intro d b
  exact (e.symm.sum_comp (fun i => if f i d = b then w i else 0)).trans (allCells d b)

/-- Apply the small seed to the actual child data and conditional joint law.
Zero-mass inputs take the same arbitrary fallback as the uncompressed proof. -/
theorem conditional_common_seed_card_bound (p : B → D → ℝ) (b₀ : B) (hp : ∀ b d, 0 ≤ p b d) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 1 + Fintype.card D * (Fintype.card B - 1) ∧
      ∃ (w : Fin n → ℝ) (f : Fin n → D → B), (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∀ d b,
          rowMass p d * (∑ i, if f i d = b then w i else 0) = p b d := by
  obtain ⟨n, hn, hbound, w, f, hw, hs, hk⟩ := common_seed_card_bound b₀ (conditionalRow p b₀)
    (fun d b => conditionalRow_nonneg p hp b₀ d b) (conditionalRow_sum p b₀)
  exact ⟨n, hn, hbound, w, f, hw, hs, fun d b => by
    rw [hk]; exact rowMass_mul_conditionalRow p hp b₀ d b⟩
end BellEmbeddings.Forest
