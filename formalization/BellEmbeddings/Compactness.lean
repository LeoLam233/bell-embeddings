import BellEmbeddings.Model
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
/-! Fixed-dimension compactness for genuine independent-source models and the
dimension divergence at every missing limit point. -/
namespace BellEmbeddings.QuantumCompactness

open scoped Matrix MatrixOrder ComplexOrder BigOperators Topology
open Matrix Filter Set
noncomputable section

private def cube (I : Type*) : Set (Matrix I I ℂ) :=
  {M | ∀ i j, M i j ∈ Metric.closedBall 0 1}

private theorem compact_cube (I : Type*) : IsCompact (cube I) :=
  isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _

private def gramCube (I : Type*) [Fintype I] : Set (Matrix I I ℂ) :=
  (fun M : Matrix I I ℂ => Mᴴ*M) '' cube I

private theorem compact_gramCube (I : Type*) [Fintype I] : IsCompact (gramCube I) :=
  (compact_cube I).image (by fun_prop)

private theorem mem_gramCube_of_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hp : M.PosSemidef) (hdiag : ∀ i, (M i i).re ≤ 1) :
    M ∈ gramCube I := by
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  refine ⟨r, ?_, hr.symm⟩
  intro i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcol : ∑ k, ‖r k j‖ ^ 2 = (M j j).re := by
    rw [hr]
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hle := Finset.single_le_sum (f := fun k => ‖r k j‖^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hcol] at hle
  nlinarith [hdiag j,norm_nonneg (r i j)]

/-- Density matrices form a compact set in the actual entrywise matrix topology.
This includes singular density matrices; no full-rank restriction. -/
theorem compact_states (I : Type*) [Fintype I] [DecidableEq I] :
    IsCompact {M : Matrix I I ℂ | M.PosSemidef ∧ M.trace = 1} := by
  apply (compact_gramCube I).of_isClosed_subset
  · exact (Matrix.posSemidef_is_closed (n := I) (𝕜 := ℂ)).inter
      (isClosed_eq (continuous_id.matrix_trace : Continuous (fun M : Matrix I I ℂ => M.trace)) continuous_const)
  · rintro M ⟨hp,ht⟩
    apply mem_gramCube_of_diagonal hp
    intro i
    have h := Finset.single_le_sum (f := fun j => (M j j).re)
      (fun j _ => (RCLike.nonneg_iff.mp (hp.diag_nonneg (i := j))).1) (Finset.mem_univ i)
    have ht' : (∑ j, (M j j).re) = 1 := by
      simpa [Matrix.trace,Matrix.diag,Complex.re_sum] using congrArg Complex.re ht
    exact h.trans_eq ht'

/-- All POVM arrays on a fixed finite-dimensional basis and a fixed finite alphabet
form a compact set, not just the extreme-point/projective measurements. -/
theorem compact_measurements (I O : Type*) [Fintype I] [DecidableEq I] [Fintype O] :
    IsCompact {M : O → Matrix I I ℂ | (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1} := by
  have hdom := isCompact_pi_infinite (fun _ : O => compact_gramCube I)
  apply hdom.of_isClosed_subset
  · simp only [Set.ofPred_and,Set.ofPred_forall]
    apply IsClosed.inter
    · apply isClosed_iInter
      intro o
      change IsClosed ((fun x : O → Matrix I I ℂ => x o) ⁻¹' {Z : Matrix I I ℂ | Z.PosSemidef})
      exact (Matrix.posSemidef_is_closed (n := I) (𝕜 := ℂ)).preimage (continuous_apply o)
    · exact isClosed_eq (show Continuous (fun M : O → Matrix I I ℂ => ∑ o, M o) by fun_prop) continuous_const
  · rintro M ⟨hp,ht⟩ o
    apply mem_gramCube_of_diagonal (hp o)
    intro i
    have h := Finset.single_le_sum (f := fun j => ((M j) i i).re)
      (fun j _ => (RCLike.nonneg_iff.mp ((hp j).diag_nonneg (i := i))).1) (Finset.mem_univ o)
    have ht' : (∑ j, (M j i i).re) = 1 := by
      simpa [Matrix.sum_apply,Matrix.one_apply,Complex.re_sum] using
        congrArg (fun m : Matrix I I ℂ => (m i i).re) ht
    exact h.trans_eq ht'


section Profile
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)]

/-- The exact-dimension stratum of the unrestricted quantum model. -/
def atProfile (d : S → V → ℕ) : Set (Outcomes O → ℝ) :=
  {p | ∃ q : QuantumModel H O, q.dim = d ∧ q.law = p}

/-- All laws admitting at least one realization respecting a common share-dimension cap. -/
def withinBound (K : ℕ) : Set (Outcomes O → ℝ) :=
  {p | ∃ q : QuantumModel H O, (∀ s v, q.dim s v ≤ K) ∧ q.law = p}

private abbrev St (d : S → V → ℕ) := ∀ s, Matrix (SourceBasis d s) (SourceBasis d s) ℂ
private abbrev Me (d : S → V → ℕ) := ∀ v, O v → Matrix (PartyBasis d v) (PartyBasis d v) ℂ

private def profileLaw (d : S → V → ℕ) (x : St d × Me O d) : Outcomes O → ℝ :=
  fun o => (∑ i : GlobalBasis d, ∑ j : GlobalBasis d,
    (∏ s, x.1 s (i s) (j s)) *
    ∏ v, x.2 v (o v) (fun s => j s v) (fun s => i s v)).re

omit [∀ v, Fintype (O v)] in
private theorem continuous_profileLaw (d : S → V → ℕ) : Continuous (profileLaw O d) := by
  unfold profileLaw
  fun_prop

theorem compact_atProfile (d : S → V → ℕ) : IsCompact (atProfile H O d) := by
  classical
  let A : Set (St d) := {x | ∀ s, (x s).PosSemidef ∧ (x s).trace = 1}
  let B : Set (Me O d) := {y | ∀ v, (∀ o, (y v o).PosSemidef) ∧ ∑ o, y v o = 1}
  have hA : IsCompact A := isCompact_pi_infinite fun s => compact_states (SourceBasis d s)
  have hB : IsCompact B := isCompact_pi_infinite fun v => compact_measurements (PartyBasis d v) (O v)
  by_cases hd : ((∀ s v, 0 < d s v) ∧ (∀ s v, v ∉ H.support s → d s v = 1))
  · have heq : atProfile H O d = profileLaw O d '' (A ×ˢ B) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        cases q with
        | mk e ep ea st me =>
          cases hq
          exact ⟨⟨fun s => (st s).matrix, fun v => (me v).effect⟩,
            ⟨fun s => ⟨(st s).positive,(st s).trace_one⟩,
             fun v => ⟨(me v).positive,(me v).complete⟩⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        let q : QuantumModel H O :=
          ⟨d,hd.1,hd.2,fun s => ⟨x s,(hx s).1,(hx s).2⟩,
            fun v => ⟨y v,(hy v).1,(hy v).2⟩⟩
        exact ⟨q,rfl,rfl⟩
    rw [heq]
    exact (hA.prod hB).image (continuous_profileLaw O d)
  · have heq : atProfile H O d = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨q,h,rfl⟩
      exact hd (h ▸ ⟨q.dim_pos, q.dim_absent⟩)
    rw [heq]
    exact isCompact_empty

/-- Finite union over actual dimension profiles; no uniform padding assumption. -/
theorem compact_withinBound (K : ℕ) : IsCompact (withinBound H O K) := by
  classical
  have heq : withinBound H O K =
      ⋃ e : S → V → Fin (K+1), atProfile H O (fun s v => (e s v).val) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact Set.mem_iUnion.mpr ⟨fun s v => ⟨q.dim s v,Nat.lt_succ_of_le (hq s v)⟩,q,rfl,rfl⟩
    · intro hp
      obtain ⟨e,q,hq,he⟩ := Set.mem_iUnion.mp hp
      exact ⟨q,fun s v => by rw [hq]; exact Nat.le_of_lt_succ (e s v).isLt,he⟩
  rw [heq]
  exact isCompact_iUnion (fun e => compact_atProfile H O _)

/-- Genuine divergence, not just unboundedness: every fixed cap is eventually violated
on every sequence of finite-dimensional realizations tending to a missing limit law. -/
theorem dimension_diverges (q : ℕ → QuantumModel H O) (p : Outcomes O → ℝ)
    (hmissing : p ∉ QH H O) (hconv : Tendsto (fun n => (q n).law) atTop (𝓝 p)) (K : ℕ) :
    ∀ᶠ n in atTop, ∃ s v, K < (q n).dim s v := by
  classical
  have hn : p ∉ withinBound H O K := fun ⟨qq,_,h⟩ => hmissing ⟨qq,h⟩
  have hc := (compact_withinBound H O K).isClosed.isOpen_compl.mem_nhds hn
  filter_upwards [hconv hc] with n h
  by_contra! hle
  exact h ⟨q n, hle, rfl⟩

/-- The dimension of the largest *present* share. A maximum over an empty incidence set is 0. -/
def largestShare (q : QuantumModel H O) : ℕ :=
  Finset.univ.sup (fun sv : S × V => if sv.2 ∈ H.support sv.1 then q.dim sv.1 sv.2 else 0)

theorem largestShare_tendsto_atTop (q : ℕ → QuantumModel H O) (p : Outcomes O → ℝ)
    (hmissing : p ∉ QH H O) (hconv : Tendsto (fun n => (q n).law) atTop (𝓝 p)) :
    Tendsto (fun n => largestShare H O (q n)) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [dimension_diverges H O q p hmissing hconv (K+1)] with n hn
  obtain ⟨s,v,hbig⟩ := hn
  have hmem : v ∈ H.support s := by
    by_contra ha
    rw [(q n).dim_absent s v ha] at hbig
    omega
  have hle := Finset.le_sup (f := fun sv : S × V =>
    if sv.2 ∈ H.support sv.1 then (q n).dim sv.1 sv.2 else 0) (Finset.mem_univ (s,v))
  simp [hmem] at hle
  exact (show K ≤ (q n).dim s v by omega).trans hle

end Profile


section Bell
variable (X Y A B : Type*) [Fintype A] [Fintype B]

/-- The literal bipartite quantum stratum, with arbitrary mixed states and POVMs. -/
def bellAt (a b : ℕ) : Set (Behavior X Y A B) :=
  {p | ∃ q : BellQuantumModel X Y A B, q.dimA = a ∧ q.dimB = b ∧ q.law = p}

/-- Both parties' dimensions are at most K. -/
def bellWithin (K : ℕ) : Set (Behavior X Y A B) :=
  {p | ∃ q : BellQuantumModel X Y A B, q.dimA ≤ K ∧ q.dimB ≤ K ∧ q.law = p}

theorem compact_bellAt (a b : ℕ) : IsCompact (bellAt X Y A B a b) := by
  classical
  let St := Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ
  let Al := X → A → Matrix (Fin a) (Fin a) ℂ
  let Bo := Y → B → Matrix (Fin b) (Fin b) ℂ
  let Kst : Set St := {R | R.PosSemidef ∧ R.trace = 1}
  let Kal : Set Al := {M | ∀ x, (∀ o, (M x o).PosSemidef) ∧ ∑ o, M x o = 1}
  let Kbo : Set Bo := {N | ∀ y, (∀ o, (N y o).PosSemidef) ∧ ∑ o, N y o = 1}
  let law : St × Al × Bo → Behavior X Y A B := fun z x y s t =>
     (z.1 * tensorMatrix (z.2.1 x s) (z.2.2 y t)).trace.re
  have hst : IsCompact Kst := compact_states _
  have hal : IsCompact Kal := isCompact_pi_infinite fun _ : X => compact_measurements _ _
  have hbo : IsCompact Kbo := isCompact_pi_infinite fun _ : Y => compact_measurements _ _
  have hcont : Continuous law := by
    unfold law tensorMatrix
    fun_prop
  by_cases hd : 0 < a ∧ 0 < b
  · have heq : bellAt X Y A B a b = law '' (Kst ×ˢ (Kal ×ˢ Kbo)) := by
      ext p
      constructor
      · rintro ⟨⟨d,e,ha,hb,ρ,M,N⟩,rfl,rfl,rfl⟩
        exact ⟨⟨ρ.matrix,fun x => (M x).effect, fun y => (N y).effect⟩,
          ⟨⟨ρ.positive,ρ.trace_one⟩,fun x => ⟨(M x).positive,(M x).complete⟩,
            fun y => ⟨(N y).positive,(N y).complete⟩⟩,rfl⟩
      · rintro ⟨⟨ρ,M,N⟩,⟨⟨ρp,ρt⟩,hM,hN⟩,rfl⟩
        exact ⟨⟨a,b,hd.1,hd.2,⟨ρ,ρp,ρt⟩,fun x => ⟨M x,(hM x).1,(hM x).2⟩,
          fun y => ⟨N y,(hN y).1,(hN y).2⟩⟩,rfl,rfl,rfl⟩
    rw [heq]
    exact (hst.prod (hal.prod hbo)).image hcont
  · have heq : bellAt X Y A B a b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨q,rfl,rfl,_⟩
      exact hd ⟨q.dimA_pos,q.dimB_pos⟩
    rw [heq]
    exact isCompact_empty

theorem compact_bellWithin (K : ℕ) : IsCompact (bellWithin X Y A B K) := by
  classical
  have heq : bellWithin X Y A B K =
      ⋃ d : Fin (K+1) × Fin (K+1), bellAt X Y A B d.1.val d.2.val := by
    ext p
    constructor
    · rintro ⟨q,ha,hb,rfl⟩
      exact Set.mem_iUnion.mpr ⟨(⟨_,Nat.lt_succ_of_le ha⟩,⟨_,Nat.lt_succ_of_le hb⟩),q,rfl,rfl,rfl⟩
    · intro hp
      obtain ⟨d,q,h1,h2,he⟩ := Set.mem_iUnion.mp hp
      exact ⟨q,h1 ▸ Nat.le_of_lt_succ d.1.isLt,h2 ▸ Nat.le_of_lt_succ d.2.isLt,he⟩
  rw [heq]
  exact isCompact_iUnion (fun d => compact_bellAt X Y A B _ _)

theorem bellDimension_tendsto_atTop (q : ℕ → BellQuantumModel X Y A B) (p : Behavior X Y A B)
    (hmissing : p ∉ Cq X Y A B) (hconv : Tendsto (fun n => (q n).law) atTop (𝓝 p)) :
    Tendsto (fun n => max (q n).dimA (q n).dimB) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro K
  have hn : p ∉ bellWithin X Y A B K := fun ⟨qq,_,_,h⟩ => hmissing ⟨qq,h⟩
  filter_upwards [hconv ((compact_bellWithin X Y A B K).isClosed.isOpen_compl.mem_nhds hn)] with n he
  by_contra! h
  have := he (show (q n).law ∈ bellWithin X Y A B K from
    ⟨q n,(lt_of_le_of_lt (le_max_left ..) h).le,(lt_of_le_of_lt (le_max_right ..) h).le,rfl⟩)
  exact this

/-- All quantum conditional tables belong to the compact probability cube, with no
no-signalling or finite-dimensional closure assumption. -/
theorem compact_Cqa : IsCompact (Cqa X Y A B) := by
  let cub : Set (Behavior X Y A B) := {p | ∀ x y a b, p x y a b ∈ Set.Icc 0 1}
  have hcube : IsCompact cub := isCompact_pi_infinite fun _ : X =>
    isCompact_pi_infinite fun _ : Y => isCompact_pi_infinite fun _ : A =>
      isCompact_pi_infinite fun _ : B => isCompact_Icc
  apply hcube.closure_of_subset
  rintro p ⟨q,rfl⟩ x y a b
  have ht := q.law_isBehavior x y
  refine ⟨ht.1 (a,b), ?_⟩
  exact (Finset.single_le_sum (f := fun ab : A × B => q.law x y ab.1 ab.2)
    (fun i _ => ht.1 i) (Finset.mem_univ (a,b))).trans_eq ht.2

/-- Transfer for a continuous witness functional on the conditional table: a value
approached by finite strategies but never attained by any finite POVM/density realization
yields an actual missing Bell table, not merely a missing score. -/
theorem missing_of_score_limit (f : Behavior X Y A B → ℝ) (hf : Continuous f) (t : ℝ)
    (happ : t ∈ closure (f '' Cq X Y A B))
    (hnot : ∀ q : BellQuantumModel X Y A B, f q.law ≠ t) :
    ∃ p ∈ Cqa X Y A B \ Cq X Y A B, f p = t := by
  rw [← image_closure_of_isCompact (compact_Cqa X Y A B) hf.continuousOn] at happ
  obtain ⟨p,hp,ht⟩ := happ
  refine ⟨p,⟨hp,?_⟩,ht⟩
  rintro ⟨q,rfl⟩
  exact hnot q ht

/-- Supremum version useful when the primary result specifies a subclass of genuine
finite strategies approaching the optimum, rather than an explicit sequence. -/
theorem missing_of_score_lub (f : Behavior X Y A B → ℝ) (hf : Continuous f) (t : ℝ)
    (V : Set ℝ) (hV : V.Nonempty) (hin : V ⊆ f '' Cq X Y A B)
    (hsup : IsLUB V t) (hnot : ∀ q : BellQuantumModel X Y A B, f q.law ≠ t) :
    ∃ p ∈ Cqa X Y A B \ Cq X Y A B, f p = t :=
  missing_of_score_limit X Y A B f hf t (closure_mono hin (hsup.mem_closure hV)) hnot

end Bell

end
end BellEmbeddings.QuantumCompactness
