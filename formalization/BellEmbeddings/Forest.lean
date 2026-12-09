import BellEmbeddings.Reduction
import BellEmbeddings.Foundations
import Mathlib.Tactic
import BellEmbeddings.Model
import Mathlib.Probability.Independence.Integration
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-! The finite inclusion forest and the concrete source-separation tests of
Proposition 2.1. Distinct rows are finite sets; equal rows label a single node. -/

namespace BellEmbeddings.Forest

open scoped BigOperators

section Incidence
variable {S : Type*} [DecidableEq S]

/-- Laminarity of distinct rows, not source supports. -/
def RowLaminar (R : Finset (Finset S)) : Prop :=
  ∀ i ∈ R, ∀ j ∈ R, Disjoint i j ∨ i ⊆ j ∨ j ⊆ i

/-- Maximal nodes in a finite family of rows. -/
def rootRows (R : Finset (Finset S)) : Finset (Finset S) :=
  R.filter fun i => ∀ j ∈ R, i ⊆ j → j = i

/-- The family strictly below a row. -/
def strictRows (R : Finset (Finset S)) (j : Finset S) : Finset (Finset S) :=
  R.filter fun i => i ⊆ j ∧ i ≠ j

def childRows (R : Finset (Finset S)) (j : Finset S) : Finset (Finset S) :=
  rootRows (strictRows R j)

theorem mem_rootRows {R : Finset (Finset S)} {i : Finset S} :
    i ∈ rootRows R ↔ i ∈ R ∧ ∀ j ∈ R, i ⊆ j → j = i := by simp [rootRows]

theorem mem_strictRows {R : Finset (Finset S)} {j i : Finset S} :
    i ∈ strictRows R j ↔ i ∈ R ∧ i ⊆ j ∧ i ≠ j := by simp [strictRows]

theorem RowLaminar.mono {R T : Finset (Finset S)} (h : RowLaminar R) (ht : T ⊆ R) :
    RowLaminar T := fun i hi j hj => h i (ht hi) j (ht hj)

theorem roots_disjoint {R : Finset (Finset S)} (h : RowLaminar R)
    {i j : Finset S} (hi : i ∈ rootRows R) (hj : j ∈ rootRows R) (hne : i ≠ j) :
    Disjoint i j := by
  obtain ⟨hiR, hiMax⟩ := mem_rootRows.mp hi
  obtain ⟨hjR, hjMax⟩ := mem_rootRows.mp hj
  rcases h i hiR j hjR with hd | hij | hji
  · exact hd
  · exact False.elim (hne (hiMax j hjR hij).symm)
  · exact False.elim (hne (hjMax i hiR hji))

theorem children_disjoint {R : Finset (Finset S)} (h : RowLaminar R) (j : Finset S)
    {a b : Finset S} (ha : a ∈ childRows R j) (hb : b ∈ childRows R j) (hab : a ≠ b) :
    Disjoint a b :=
  roots_disjoint (h.mono (Finset.filter_subset _ _)) ha hb hab

theorem exists_containing_root {R : Finset (Finset S)} {i : Finset S} (hi : i ∈ R) :
    ∃ r ∈ rootRows R, i ⊆ r := by
  classical
  let above := R.filter (i ⊆ ·)
  have hia : i ∈ above := Finset.mem_filter.mpr ⟨hi, Finset.Subset.rfl⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image above Finset.card ⟨i, hia⟩
  obtain ⟨hrR, hir⟩ := Finset.mem_filter.mp hr
  refine ⟨r, mem_rootRows.mpr ⟨hrR, ?_⟩, hir⟩
  intro j hj hrj
  have hja : j ∈ above := Finset.mem_filter.mpr ⟨hj, hir.trans hrj⟩
  exact (Finset.eq_of_subset_of_card_le hrj (hmax j hja)).symm

theorem unique_containing_root {R : Finset (Finset S)} (h : RowLaminar R)
    {i r s : Finset S} (hne : i.Nonempty) (hr : r ∈ rootRows R) (hs : s ∈ rootRows R)
    (hir : i ⊆ r) (his : i ⊆ s) : r = s := by
  by_contra hne'
  obtain ⟨j, hj⟩ := hne
  exact Finset.disjoint_left.mp (roots_disjoint h hr hs hne') (hir hj) (his hj)

theorem strictRow_partition {R : Finset (Finset S)} (h : RowLaminar R)
    {j i : Finset S} (hi : i ∈ strictRows R j) (hne : i.Nonempty) :
    ∃! c, c ∈ childRows R j ∧ i ⊆ c := by
  obtain ⟨c, hc, hic⟩ := exists_containing_root hi
  refine ⟨c, ⟨hc, hic⟩, ?_⟩
  rintro y ⟨hy, hiy⟩
  exact unique_containing_root (h.mono (Finset.filter_subset _ _)) hne hy hc hiy hic

/-- In an ordering of increasing row sizes, all earlier rows which the current
party cannot see are disjoint from this row, hence also from all its subrows. -/
theorem earlier_row_disjoint {R : Finset (Finset S)} (h : RowLaminar R)
    {i j : Finset S} (hi : i ∈ R) (hj : j ∈ R) (hsize : i.card ≤ j.card)
    (hmiss : ¬ i ⊆ j) : Disjoint i j := by
  rcases h i hi j hj with hd | hij | hji
  · exact hd
  · exact (hmiss hij).elim
  · have heq := Finset.eq_of_subset_of_card_le hji hsize
    exact (hmiss heq.ge).elim

end Incidence

section Tables
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {O : V → Type*} [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]

/-- Restriction to a set of parties, tested on full assignments. -/
def agrees (A : Finset V) (x y : ∀ v, O v) : Prop := ∀ v ∈ A, x v = y v

instance decAgrees (A : Finset V) (x y : ∀ v, O v) : Decidable (agrees A x y) :=
  inferInstanceAs (Decidable (∀ v ∈ A, x v = y v))

/-- Cylinder probability computed only by summing the actual table. -/
def cylinderMass {K : Type*} [AddCommMonoid K] (p : (∀ v, O v) → K)
    (A : Finset V) (x : ∀ v, O v) : K :=
  ∑ y, if agrees A y x then p y else 0

theorem agrees_refl (A : Finset V) (x : ∀ v, O v) : agrees A x x := fun _ _ => rfl

theorem agrees_iff_of_agrees {A : Finset V} {x y : ∀ v, O v} (h : agrees A x y)
    (z : ∀ v, O v) : agrees A z x ↔ agrees A z y := by
  constructor
  · intro hx i hi
    exact (hx i hi).trans (h i hi)
  · intro hy i hi
    exact (hy i hi).trans (h i hi).symm

theorem cylinderMass_congr {K : Type*} [AddCommMonoid K] (p : (∀ v, O v) → K)
    {A : Finset V} {x y : ∀ v, O v} (h : agrees A x y) :
    cylinderMass p A x = cylinderMass p A y := by
  unfold cylinderMass
  apply Finset.sum_congr rfl
  intro z _
  simp only [agrees_iff_of_agrees h z]

@[simp] theorem cylinderMass_empty {K : Type*} [AddCommMonoid K]
    (p : (∀ v, O v) → K) (x : ∀ v, O v) : cylinderMass p ∅ x = ∑ y, p y := by
  simp [cylinderMass, agrees]

@[simp] theorem cylinderMass_univ {K : Type*} [AddCommMonoid K]
    (p : (∀ v, O v) → K) (x : ∀ v, O v) : cylinderMass p Finset.univ x = p x := by
  have h (y : ∀ v, O v) : agrees Finset.univ y x ↔ y = x := by simpa [agrees] using (funext_iff (f := y) (g := x)).symm
  simp [cylinderMass, h]

theorem cylinderMass_nonneg (p : (∀ v, O v) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (A : Finset V) (x : ∀ v, O v) : 0 ≤ cylinderMass p A x := by
  unfold cylinderMass
  apply Finset.sum_nonneg
  intro y _
  split
  · exact hp y
  · exact le_rfl

theorem agrees_update_insert {v : V} {A : Finset V} (hv : v ∉ A)
    (x y : ∀ v, O v) (b : O v) :
    agrees (insert v A) y (Function.update x v b) ↔ y v = b ∧ agrees A y x := by
  constructor
  · intro h
    refine ⟨by simpa using h v (Finset.mem_insert_self _ _), ?_⟩
    intro i hi
    have hne : i ≠ v := fun e => hv (e ▸ hi)
    simpa [Function.update_of_ne hne] using h i (Finset.mem_insert_of_mem hi)
  · rintro ⟨hb, hx⟩ i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      simpa using hb
    · have hne : i ≠ v := fun e => hv (e ▸ hi)
      simpa [Function.update_of_ne hne] using hx i hi

/-- Decomposition of a cylinder into its finite disjoint output extensions. -/
theorem cylinderMass_sum_insert {K : Type*} [AddCommMonoid K]
    (p : (∀ v, O v) → K) (v : V) (A : Finset V) (hv : v ∉ A) (x : ∀ v, O v) :
    (∑ b : O v, cylinderMass p (insert v A) (Function.update x v b)) =
      cylinderMass p A x := by
  classical
  simp only [cylinderMass, agrees_update_insert hv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases ha : agrees A y x <;> simp [ha]

/-- Conditional at a single party with exactly the specified observation set. -/
noncomputable def localRow (p : (∀ v, O v) → ℝ) (fallback : ∀ v, O v)
    (v : V) (A : Finset V) (x : ∀ v, O v) (b : O v) : ℝ :=
  conditionalRow (fun b w => cylinderMass p (insert v A) (Function.update w v b))
    (fallback v) x b

theorem localRow_nonneg (p : (∀ v, O v) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (fallback : ∀ v, O v) (v : V) (A : Finset V) (x : ∀ v, O v) (b : O v) :
    0 ≤ localRow p fallback v A x b :=
  conditionalRow_nonneg _ (fun _ _ => cylinderMass_nonneg p hp _ _) _ _ _

theorem localRow_sum (p : (∀ v, O v) → ℝ) (fallback : ∀ v, O v)
    (v : V) (A : Finset V) (x : ∀ v, O v) :
    (∑ b, localRow p fallback v A x b) = 1 := conditionalRow_sum _ _ _

theorem cylinderMass_mul_localRow (p : (∀ v, O v) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (fallback : ∀ v, O v) (v : V) (A : Finset V) (hv : v ∉ A) (x : ∀ v, O v) :
    cylinderMass p A x * localRow p fallback v A x (x v) = cylinderMass p (insert v A) x := by
  have h := rowMass_mul_conditionalRow
    (fun b w => cylinderMass p (insert v A) (Function.update w v b))
    (fun _ _ => cylinderMass_nonneg p hp _ _) (fallback v) x (x v)
  simpa [rowMass, cylinderMass_sum_insert p v A hv, localRow] using h

theorem continuous_cylinderMass (A : Finset V) (x : ∀ v, O v) :
    Continuous (fun p : (∀ v, O v) → ℝ => cylinderMass p A x) := by
  apply continuous_finsetSum
  intro y _
  by_cases he : agrees A y x
  · simpa [he] using (continuous_apply y : Continuous (fun p : (∀ v, O v) → ℝ => p y))
  · simpa [he] using (continuous_const : Continuous (fun _ : (∀ v, O v) → ℝ => (0 : ℝ)))

def sourceSeparated {S : Type*} [DecidableEq S] (row : V → Finset S) (A W : Finset V) : Prop :=
  Disjoint A W ∧ ∀ i ∈ A, ∀ j ∈ W, Disjoint (row i) (row j)

/-- The actual finite cylinder polynomial constraints from the equivalent
formulation in Proposition 2.1. -/
def separationEquations {S K : Type*} [DecidableEq S] [Semiring K] (row : V → Finset S)
    (p : (∀ v, O v) → K) : Prop :=
  ∀ A W : Finset V, sourceSeparated row A W → ∀ x,
    cylinderMass p (A ∪ W) x = cylinderMass p A x * cylinderMass p W x

instance decSeparationEquations {S K : Type*} [DecidableEq S] [Semiring K] [DecidableEq K]
    (row : V → Finset S) (p : (∀ v, O v) → K) : Decidable (separationEquations row p) := by
  unfold separationEquations sourceSeparated
  infer_instance

theorem isClosed_separationEquations {S : Type*} [DecidableEq S] (row : V → Finset S) :
    IsClosed {p : (∀ v, O v) → ℝ | separationEquations row p} := by
  unfold separationEquations
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun A => isClosed_iInter fun W => isClosed_iInter fun _ =>
    isClosed_iInter fun x => isClosed_eq (continuous_cylinderMass _ _)
      ((continuous_cylinderMass _ _).mul (continuous_cylinderMass _ _))

/-- The incoming reported assignment is only read on A. -/
theorem localRow_congr (p : (∀ v, O v) → ℝ) (fallback : ∀ v, O v)
    (v : V) (A : Finset V) {x y : ∀ v, O v} (h : agrees A x y) (b : O v) :
    localRow p fallback v A x b = localRow p fallback v A y b := by
  classical
  have he (c : O v) :
      cylinderMass p (insert v A) (Function.update x v c) =
      cylinderMass p (insert v A) (Function.update y v c) := by
    apply cylinderMass_congr
    intro i hi
    by_cases h' : i = v
    · subst i; simp
    · have hi' : i ∈ A := (Finset.mem_insert.mp hi).resolve_left h'
      simpa [Function.update_of_ne h'] using h i hi'
  simp only [localRow, conditionalRow, rowMass, he]

/-- Rows smaller in lexicographic priority come first; the tie breaker is the
index of the party in a fixed enumeration. Equal incidence rows are allowed. -/
noncomputable def priority {S : Type*} (row : V → Finset S) (v : V) : ℕ :=
  (row v).card * Fintype.card V + ((Fintype.equivFin V) v).val

theorem priority_inj {S : Type*} (row : V → Finset S) : Function.Injective (priority row) := by
  classical
  intro i j he
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  have hr := congrArg (· % Fintype.card V) he
  simpa [priority, Nat.add_mod, Nat.mod_eq_of_lt ((Fintype.equivFin V) i).isLt,
    Nat.mod_eq_of_lt ((Fintype.equivFin V) j).isLt] using hr

theorem card_le_of_priority_lt {S : Type*} (row : V → Finset S) {i j : V}
    (h : priority row i < priority row j) : (row i).card ≤ (row j).card := by
  classical
  by_contra! hji
  have h1 : (row j).card * Fintype.card V + ((Fintype.equivFin V) j).val <
      (row j).card * Fintype.card V + Fintype.card V  := Nat.add_lt_add_left ((Fintype.equivFin V) j).isLt _
  have h2 : ((row j).card + 1) * Fintype.card V ≤ (row i).card * Fintype.card V :=
    Nat.mul_le_mul_right _ hji
  rw [Nat.add_mul, Nat.one_mul] at h2
  unfold priority at h
  omega

def before (r : V → ℕ) (n : ℕ) : Finset V := Finset.univ.filter (fun v => r v < n)

def seen {S : Type*} [DecidableEq S] (row : V → Finset S) (r : V → ℕ) (v : V) : Finset V :=
  (before r (r v)).filter (fun w => row w ⊆ row v)

@[simp] theorem mem_before {r : V → ℕ} {n : ℕ} {v : V} : v ∈ before r n ↔ r v < n := by simp [before]
@[simp] theorem mem_seen {S : Type*} [DecidableEq S] {row : V → Finset S} {r : V → ℕ} {v w : V} :
    w ∈ seen row r v ↔ r w < r v ∧ row w ⊆ row v := by simp [seen]

/-- A finite ordered multiplicative chain, including the empty-parties case. -/
theorem ordered_product {K : Type*} [CommMonoid K] (r : V → ℕ) (hr : Function.Injective r)
    (m : Finset V → K) (f : V → K) (h0 : m ∅ = 1)
    (hstep : ∀ v, m (insert v (before r (r v))) = m (before r (r v)) * f v) :
    m Finset.univ = ∏ v, f v := by
  classical
  have hin (n : ℕ) : m (before r n) = ∏ v ∈ before r n, f v := by
    induction n with
    | zero => simpa [before] using h0
    | succ n ih =>
      by_cases hall : ∃ v, r v = n
      · obtain ⟨v, hv⟩ := hall
        have hset : before r (n+1) = insert v (before r n) := by
          ext w
          simp only [mem_before, Finset.mem_insert]
          constructor
          · intro hw
            by_cases h : r w = n
            · exact Or.inl (hr (h.trans hv.symm))
            · exact Or.inr (by omega)
          · rintro (rfl | h) <;> omega
        have hnot : v ∉ before r n := by simp [hv]
        have h := hstep v
        rw [hv] at h
        rw [hset, h, Finset.prod_insert hnot, ih, mul_comm]
      · have hset : before r (n+1) = before r n := by
          ext w
          have h : r w ≠ n := fun e => hall ⟨w,e⟩
          simp only [mem_before]
          constructor
          · intro hw; exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hw) h
          · intro hw; exact Nat.lt.step hw
        rwa [hset]
  let t := (∑ v, r v) + 1
  have ht : before r t = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    have h : r v ≤ ∑ w, r w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    exact mem_before.mpr (by dsimp [t]; omega)
  simpa [ht] using hin t

/-- These spectators are independent of the current party *jointly* with all
its already generated subrows, not just pairwise independent of that party. -/
theorem unseen_separated {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hl : ∀ u v, Disjoint (row u) (row v) ∨ row u ⊆ row v ∨ row v ⊆ row u) (v : V) :
    let r := priority row
    let A := seen row r v
    let W := before r (r v) \ A
    sourceSeparated row (insert v A) W := by
  classical
  dsimp only
  let r := priority row
  let A := seen row r v
  let W := before r (r v) \ A
  change sourceSeparated row (insert v A) W
  have disj (w : V) (hw : w ∈ W) : Disjoint (row v) (row w) := by
    obtain ⟨hbefore, hnseen⟩ := Finset.mem_sdiff.mp hw
    have hlt := mem_before.mp hbefore
    have hn : ¬ row w ⊆ row v := fun hh => hnseen (mem_seen.mpr ⟨hlt,hh⟩)
    rcases hl w v with hd | hs | ht
    · exact hd.symm
    · exact (hn hs).elim
    · have he := Finset.eq_of_subset_of_card_le ht (card_le_of_priority_lt row hlt)
      exact (hn he.ge).elim
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hW
    obtain ⟨hpre, hns⟩ := Finset.mem_sdiff.mp hW
    rcases Finset.mem_insert.mp hi with rfl | hs
    · exact (Nat.lt_irrefl _) (mem_before.mp hpre)
    · exact hns hs
  · intro i hi w hw
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact disj _ hw
    · exact Finset.disjoint_of_subset_left (mem_seen.mp hi).2 (disj _ hw)

/-- For normalized laminar incidence rows, the separated-group identities
imply the actual network-domain factorization into one locally conditioned
row per party. No positive denominator or oracle for any conditional is used. -/
theorem separated_causal_factorization {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hl : ∀ u v, Disjoint (row u) (row v) ∨ row u ⊆ row v ∨ row v ⊆ row u)
    (p : (∀ v, O v) → ℝ) (hp : IsTable p) (hs : separationEquations row p)
    (fallback x : ∀ v, O v) :
    p x = ∏ v, localRow p fallback v (seen row (priority row) v) x (x v) := by
  classical
  let r := priority row
  have ans := ordered_product r (priority_inj row) (fun A => cylinderMass p A x)
    (fun v => localRow p fallback v (seen row r v) x (x v))
    (by simpa using hp.2)
  rw [cylinderMass_univ] at ans
  apply ans
  intro v
  let A := seen row r v
  let W := before r (r v) \ A
  have hsub : A ⊆ before r (r v) := Finset.filter_subset _ _
  have hunion : A ∪ W = before r (r v) := Finset.union_sdiff_of_subset hsub
  have hunion' : insert v A ∪ W = insert v (before r (r v)) := by
    rw [Finset.insert_union, hunion]
  have hsep : sourceSeparated row (insert v A) W := unseen_separated row hl v
  have hsep' : sourceSeparated row A W := ⟨Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hsep.1,
    fun _ hi => hsep.2 _ (Finset.mem_insert_of_mem hi)⟩
  have h1 := hs (insert v A) W hsep x
  have h2 := hs A W hsep' x
  rw [hunion'] at h1
  rw [hunion] at h2
  have hnot : v ∉ A := by simp [A]
  have h3 := cylinderMass_mul_localRow p hp.1 fallback v A hnot x
  change cylinderMass p (insert v (before r (r v))) x =
    cylinderMass p (before r (r v)) x * localRow p fallback v A x (x v)
  rw [h1, h2, ← h3]
  ring

/-- Input fed to a response table: non-available coordinates are filled
by a fixed output independently of the queried table entry. -/
def observed {S : Type*} [DecidableEq S] (row : V → Finset S) (r : V → ℕ)
    (fallback x : ∀ v, O v) (v : V) : (w : V) → O w :=
  fun w => if r w < r v ∧ row w ⊆ row v then x w else fallback w

/-- A single global evaluation for analysis. Later we show this function can
be evaluated locally from exactly the incident source seeds. -/
def resolve {S : Type*} [DecidableEq S] (row : V → Finset S) (r : V → ℕ)
    (fallback : ∀ v, O v) (t : (v : V) → ((w : V) → O w) → O v) (v : V) : O v :=
  t v (fun w => if h : r w < r v ∧ row w ⊆ row v then resolve row r fallback t w else fallback w)
termination_by r v
decreasing_by exact h.1

theorem resolve_at {S : Type*} [DecidableEq S] (row : V → Finset S) (r : V → ℕ)
    (fallback : ∀ v, O v) (t : (v : V) → ((w : V) → O w) → O v) (v : V) :
    resolve row r fallback t v = t v (observed row r fallback (resolve row r fallback t) v) := by
  rw [resolve]
  congr 1

/-- The global evaluation at a party is unaffected by any table whose source
row is not contained in that party's row. -/
theorem resolve_local {S : Type*} [DecidableEq S] (row : V → Finset S) (r : V → ℕ)
    (fallback : ∀ v, O v) (t u : (v : V) → ((w : V) → O w) → O v) (v : V)
    (he : ∀ w, row w ⊆ row v → t w = u w) :
    resolve row r fallback t v = resolve row r fallback u v := by
  rw [resolve_at row r fallback t v, resolve_at row r fallback u v, he v Finset.Subset.rfl]
  congr 1
  funext w
  by_cases h : r w < r v ∧ row w ⊆ row v
  · simp only [observed, h, ite_true]
    exact resolve_local row r fallback t u w (fun a ha => he a (ha.trans h.2))
  · simp [observed,h]
termination_by r v
decreasing_by exact h.1

/-- Testing a fixed target assignment does not require evaluating the
recursive sampler. It suffices to test one prescribed entry per table. -/
theorem resolve_fixed_iff {S : Type*} [DecidableEq S] (row : V → Finset S) (r : V → ℕ)
    (fallback x : ∀ v, O v) (t : (v : V) → ((w : V) → O w) → O v) :
    (∀ v, resolve row r fallback t v = x v) ↔
      ∀ v, t v (observed row r fallback x v) = x v := by
  constructor
  · intro h v
    calc
      t v (observed row r fallback x v) =
          t v (observed row r fallback (resolve row r fallback t) v) := by rw [funext h]
      _ = _ := (resolve_at row r fallback t v).symm.trans (h v)
  · intro h
    have aux (v : V) : resolve row r fallback t v = x v := by
      induction v using (measure r).wf.induction with
      | h v ih =>
        rw [resolve_at row r fallback t v, ← h v]
        congr 1
        funext w
        by_cases hw : r w < r v ∧ row w ⊆ row v
        · simp only [observed, hw, ite_true]
          exact ih w hw.1
        · simp [observed,hw]
    exact aux

/-- The non-visible filler does not change the original conditioning data. -/
theorem agrees_observed {S : Type*} [DecidableEq S] (row : V → Finset S) (r : V → ℕ)
    (fallback x : ∀ v, O v) (v : V) :
    agrees (seen row r v) (observed row r fallback x v) x := by
  intro w hw
  simp [observed, mem_seen.mp hw]

/-- The constructive implication of the source-separation formulation of
Proposition 2.1, in the actual finite independent-source stochastic model.
Every retained party has an incident source, exactly as in the normalization
preceding Theorem 1.1. The particular owner may coincide for many parties. -/
theorem finiteModel_of_separated {S : Type*} [Fintype S] [DecidableEq S] (H : Network V S)
    (hL : H.Laminar) (hR : ∀ v, (H.row v).Nonempty) (p : Outcomes O → ℝ)
    (hp : IsTable p) (hs : separationEquations H.row p) (fallback : Outcomes O) :
    ∃ C : FiniteClassicalModel H O, C.law = p := by
  classical
  let r := priority H.row
  let T := (v : V) → Outcomes O → O v
  let blank : T := fun v _ => fallback v
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let owner : V → S := fun v => (hR v).choose
  have ho (v : V) : owner v ∈ H.row v := (hR v).choose_spec
  let k (v : V) (x : Outcomes O) (b : O v) := localRow p fallback v (seen H.row r v) x b
  have hkpos v x b : 0 ≤ k v x b := localRow_nonneg p hp.1 fallback v _ x b
  have hkrow v x : ∑ b, k v x b = 1 := localRow_sum p fallback v _ x
  let wk (v : V) (t : Outcomes O → O v) := tableSeedWeight (k v) t
  have hwpos v t : 0 ≤ wk v t := tableSeedWeight_nonneg _ (hkpos v) t
  have hwrow v : ∑ t, wk v t = 1 := tableSeedWeight_sum _ (hkrow v)
  let weight (z : T) := tableSeedWeight wk z
  have hweight : ∑ z, weight z = 1 := tableSeedWeight_sum wk hwrow
  let extend (v : V) (l : (s : H.Incident v) → Fin (Fintype.card T)) (s : S) : T :=
    if h : v ∈ H.support s then e.symm (l ⟨s,h⟩) else blank
  let localOut (v : V) (l : (s : H.Incident v) → Fin (Fintype.card T)) : O v :=
    resolve H.row r fallback (fun w => extend v l (owner w) w) v
  let C : FiniteClassicalModel H O := {
    card := fun _ => Fintype.card T
    card_pos := fun _ => Fintype.card_pos_iff.mpr ⟨blank⟩
    weights := fun _ n => weight (e.symm n)
    weights_table := fun _ => ⟨fun n => tableSeedWeight_nonneg _ hwpos _,
      (e.symm.sum_comp weight).trans hweight⟩
    response := fun v l a => if localOut v l = a then 1 else 0
    response_table := by
      intro v l
      constructor
      · intro a
        by_cases ha : localOut v l = a <;> simp [ha]
      · simp }
  refine ⟨C, funext fun x => ?_⟩
  let key (v : V) := observed H.row r fallback x v
  let test (v : V) (t : Outcomes O → O v) : ℝ := if t (key v) = x v then 1 else 0
  let packed : (S → Fin (Fintype.card T)) ≃ (S → T) := Equiv.piCongrRight fun _ => e.symm
  have hresponse (a : S → Fin (Fintype.card T)) :
      (∏ v, C.response v (fun s => a s.1) (x v)) =
        ∏ v, test v ((packed a) (owner v) v) := by
    let t : T := fun w => (packed a) (owner w) w
    have hl (v : V) : localOut v (fun s => a s.1) = resolve H.row r fallback t v := by
      apply resolve_local
      intro w hsub
      have howner := (H.mem_row).mp (hsub (ho w))
      simp [extend, howner, t, packed]
    change (∏ v, (if localOut v (fun s => a s.1) = x v then 1 else 0 : ℝ)) =
        ∏ v, (if t v (key v) = x v then 1 else 0 : ℝ)
    simp only [hl, Fintype.prod_boole]
    by_cases h : ∀ i, resolve H.row r fallback t i = x i
    · have h' := (resolve_fixed_iff H.row r fallback x t).mp h
      simp [h, key, h']
    · have h' := (resolve_fixed_iff H.row r fallback x t).not.mp h
      simp [h, key, h']
  have htest (v : V) : (∑ t, wk v t * test v t) = k v x (x v) := by
    have hf := tableSeedWeight_eval (k v) (hkrow v) (key v) (x v)
    simpa [wk, test, mul_ite, mul_one, mul_zero] using
      hf.trans (localRow_congr p fallback v _ (agrees_observed H.row r fallback x v) (x v))
  calc
    C.law x = ∑ z : S → T, (∏ s, weight (z s)) * ∏ v, test v (z (owner v) v) := by
      unfold FiniteClassicalModel.law
      apply Fintype.sum_equiv packed
      intro a
      exact congrArg (_ * ·) (hresponse a)
    _ = ∏ v, ∑ t, wk v t * test v t := assigned_source_seed_test wk test hwrow owner
    _ = p x := by
      simp only [htest]
      exact (separated_causal_factorization H.row hL p hp hs fallback x).symm

/-- Marginalizing the complements in a product of subtree tables gives the
product law on arbitrary retained coordinates. No independence assumption
on an arbitrary submarginal is smuggled into the forest equations. -/
theorem cylinder_product_project {I : Type*} [Fintype I] [DecidableEq I]
    (p : Outcomes O → ℝ) (B : Finset V) (block : I → Finset V)
    (hsub : ∀ i, block i ⊆ B) (hpart : ∀ v ∈ B, ∃! i, v ∈ block i)
    (hprod : ∀ x, cylinderMass p B x = ∏ i, cylinderMass p (block i) x)
    (A : Finset V) (hA : A ⊆ B) (x : Outcomes O) :
    cylinderMass p A x = ∏ i, cylinderMass p (A ∩ block i) x := by
  classical
  by_cases hAB : A = B
  · subst A
    have hEq (i : I) : B ∩ block i = block i := Finset.inter_eq_right.mpr (hsub i)
    simpa only [hEq] using hprod x
  · have hlt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA,hAB⟩)
    obtain ⟨v, hv, hva⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨j, hj, hu⟩ := hpart v hv
    have hsub' : insert v A ⊆ B := Finset.insert_subset hv hA
    let rest := ∏ i ∈ Finset.univ.erase j, cylinderMass p (A ∩ block i) x
    have hstep (b : O v) : cylinderMass p (insert v A) (Function.update x v b) =
        cylinderMass p (insert v (A ∩ block j)) (Function.update x v b) * rest := by
      rw [cylinder_product_project p B block hsub hpart hprod (insert v A) hsub']
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · have hh : insert v A ∩ block j = insert v (A ∩ block j) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_inter]
          grind
        rw [hh]
      · apply Finset.prod_congr rfl
        intro i hi
        have hni : i ≠ j := (Finset.mem_erase.mp hi).1
        have hn : v ∉ block i := fun hv' => hni (hu i hv')
        have hh : insert v A ∩ block i = A ∩ block i := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_inter]
          grind
        rw [hh]
        apply cylinderMass_congr
        intro w hw
        have hw' : w ≠ v := fun e => hn (e ▸ (Finset.mem_inter.mp hw).2)
        exact Function.update_of_ne hw' _ _
    have hnot : v ∉ A ∩ block j := fun hh => hva (Finset.mem_inter.mp hh).1
    calc
      cylinderMass p A x = ∑ b : O v, cylinderMass p (insert v A) (Function.update x v b) :=
        (cylinderMass_sum_insert p v A hva x).symm
      _ = cylinderMass p (A ∩ block j) x * rest := by
        simp only [hstep, ← Finset.sum_mul, cylinderMass_sum_insert p v (A ∩ block j) hnot]
      _ = _ := Finset.mul_prod_erase Finset.univ (fun i => cylinderMass p (A ∩ block i) x) (Finset.mem_univ j)
termination_by (B \ A).card
decreasing_by
  rw [Finset.sdiff_insert]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hv,hva⟩)

def nodes {S : Type*} [DecidableEq S] (row : V → Finset S) : Finset (Finset S) :=
  Finset.univ.image row

def below {S : Type*} [DecidableEq S] (row : V → Finset S) (j : Finset S) : Finset V :=
  Finset.univ.filter fun v => row v ⊆ j

def strictBelow {S : Type*} [DecidableEq S] (row : V → Finset S) (j : Finset S) : Finset V :=
  Finset.univ.filter fun v => row v ⊆ j ∧ row v ≠ j

@[simp] theorem mem_below {S : Type*} [DecidableEq S] {row : V → Finset S} {j : Finset S} {v : V} :
    v ∈ below row j ↔ row v ⊆ j := by simp [below]

@[simp] theorem mem_strictBelow {S : Type*} [DecidableEq S] {row : V → Finset S} {j : Finset S} {v : V} :
    v ∈ strictBelow row j ↔ row v ⊆ j ∧ row v ≠ j := by simp [strictBelow]

theorem row_mem_nodes {S : Type*} [DecidableEq S] (row : V → Finset S) (v : V) :
    row v ∈ nodes row := Finset.mem_image.mpr ⟨v, Finset.mem_univ _,rfl⟩

theorem laminar_nodes {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hl : ∀ u v, Disjoint (row u) (row v) ∨ row u ⊆ row v ∨ row v ⊆ row u) :
    RowLaminar (nodes row) := by
  intro a ha b hb
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hb
  exact hl v w

/-- Equation (2.1), with one cylinder equality per complete assignment.
The root product is over distinct maximal rows, the child product over
maximal proper subrows; parties with repeated rows remain distinct. -/
def forestEquations {S K : Type*} [DecidableEq S] [CommSemiring K] (row : V → Finset S)
    (p : Outcomes O → K) : Prop :=
  (∀ x, cylinderMass p Finset.univ x =
    ∏ j : rootRows (nodes row), cylinderMass p (below row j.1) x) ∧
  ∀ j ∈ nodes row, ∀ x, cylinderMass p (strictBelow row j) x =
    ∏ i : childRows (nodes row) j, cylinderMass p (below row i.1) x

private theorem subpartition_indep {I : Type*} [Fintype I] [DecidableEq I]
    (p : Outcomes O → ℝ) (B : Finset V) (block : I → Finset V)
    (hsub : ∀ i, block i ⊆ B) (hpart : ∀ v ∈ B, ∃! i, v ∈ block i)
    (hprod : ∀ x, cylinderMass p B x = ∏ i, cylinderMass p (block i) x)
    (A W : Finset V) (x : Outcomes O)
    (hind : ∀ i, cylinderMass p ((A ∪ W) ∩ block i) x =
      cylinderMass p (A ∩ block i) x * cylinderMass p (W ∩ block i) x) :
    cylinderMass p ((A ∪ W) ∩ B) x =
      cylinderMass p (A ∩ B) x * cylinderMass p (W ∩ B) x := by
  have proj (L : Finset V) : cylinderMass p (L ∩ B) x = ∏ i, cylinderMass p (L ∩ block i) x := by
    have hh (i : I) : B ∩ block i = block i := Finset.inter_eq_right.mpr (hsub i)
    simpa only [Finset.inter_assoc, hh] using
      cylinder_product_project p B block hsub hpart hprod (L ∩ B) Finset.inter_subset_right x
  rw [proj, proj, proj, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => hind i)

private theorem node_law_separated {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hl : RowLaminar (nodes row)) (hne : ∀ v, (row v).Nonempty)
    (p : Outcomes O → ℝ) (hp : IsTable p) (hf : forestEquations row p) (A W : Finset V)
    (hs : sourceSeparated row A W) (x : Outcomes O) (j : Finset S) (hj : j ∈ nodes row) :
    cylinderMass p ((A ∪ W) ∩ below row j) x =
      cylinderMass p (A ∩ below row j) x * cylinderMass p (W ∩ below row j) x := by
  classical
  by_cases hA : (A ∩ below row j).Nonempty
  swap
  · simp [Finset.union_inter_distrib_right, Finset.not_nonempty_iff_eq_empty.mp hA, hp.2]
  by_cases hW : (W ∩ below row j).Nonempty
  swap
  · simp [Finset.union_inter_distrib_right, Finset.not_nonempty_iff_eq_empty.mp hW, hp.2]
  obtain ⟨a,ha⟩ := hA
  obtain ⟨w,hw⟩ := hW
  obtain ⟨haA,haJ⟩ := Finset.mem_inter.mp ha
  obtain ⟨hwW,hwJ⟩ := Finset.mem_inter.mp hw
  have hnod (v : V) (hv : v ∈ A ∪ W) : row v ≠ j := by
    intro he
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨s,hsw⟩ := hne w
      have hsv : s ∈ row v := he ▸ mem_below.mp hwJ hsw
      exact Finset.disjoint_left.mp (hs.2 v hv w hwW) hsv hsw
    · obtain ⟨s,hsa⟩ := hne a
      have hsv : s ∈ row v := he ▸ mem_below.mp haJ hsa
      exact Finset.disjoint_left.mp (hs.2 a haA v hv) hsa hsv
  have trim (L : Finset V) (hL : L ⊆ A ∪ W) :
      L ∩ below row j = L ∩ strictBelow row j := by
    ext v
    simp only [Finset.mem_inter, mem_below, mem_strictBelow]
    constructor
    · rintro ⟨hv,h'⟩
      exact ⟨hv,h',hnod v (hL hv)⟩
    · exact fun h => ⟨h.1,h.2.1⟩
  rw [trim _ Finset.Subset.rfl, trim A Finset.subset_union_left, trim W Finset.subset_union_right]
  let B (i : childRows (nodes row) j) := below row i.1
  have kid (i : childRows (nodes row) j) :=
    (mem_strictRows.mp (mem_rootRows.mp i.2).1)
  have sub (i : childRows (nodes row) j) : B i ⊆ strictBelow row j := by
    intro v hv
    have hv' := mem_below.mp hv
    refine mem_strictBelow.mpr ⟨hv'.trans (kid i).2.1, ?_⟩
    intro he
    rw [he] at hv'
    exact (kid i).2.2 (Finset.Subset.antisymm (kid i).2.1 hv')
  have cover (v : V) (hv : v ∈ strictBelow row j) : ∃! i, v ∈ B i := by
    obtain ⟨i, ⟨hi,hv'⟩,hu⟩ := strictRow_partition hl
      (mem_strictRows.mpr ⟨row_mem_nodes row v, mem_strictBelow.mp hv⟩) (hne v)
    refine ⟨⟨i,hi⟩, mem_below.mpr hv', ?_⟩
    intro z hz
    exact Subtype.ext (hu z.1 ⟨z.2,mem_below.mp hz⟩)
  apply subpartition_indep p (strictBelow row j) B sub cover (hf.2 j hj) A W x
  intro i
  exact node_law_separated row hl hne p hp hf A W hs x i.1 (kid i).1
termination_by j.card
decreasing_by exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr (kid i).2)

/-- No additional group-independence hypothesis is needed in (2.1): the
root and sibling products alone imply the identities for every separated pair. -/
theorem separated_of_forestEquations {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hl : ∀ u v, Disjoint (row u) (row v) ∨ row u ⊆ row v ∨ row v ⊆ row u)
    (hne : ∀ v, (row v).Nonempty) (p : Outcomes O → ℝ) (hp : IsTable p)
    (hf : forestEquations row p) : separationEquations row p := by
  classical
  intro A W hsep x
  let B (i : rootRows (nodes row)) := below row i.1
  have hF := laminar_nodes row hl
  have cover (v : V) (_ : v ∈ (Finset.univ : Finset V)) : ∃! i, v ∈ B i := by
    obtain ⟨j,hj,hv⟩ := exists_containing_root (row_mem_nodes row v)
    refine ⟨⟨j,hj⟩, mem_below.mpr hv, ?_⟩
    intro i hi
    exact Subtype.ext (unique_containing_root hF (hne v) i.2 hj (mem_below.mp hi) hv)
  simpa only [Finset.inter_univ] using subpartition_indep p Finset.univ B
    (fun _ => Finset.subset_univ _) cover hf.1 A W x
    (fun i => node_law_separated row hF hne p hp hf A W hsep x i.1 (mem_rootRows.mp i.2).1)

theorem finiteModel_of_forestEquations {S : Type*} [Fintype S] [DecidableEq S] (H : Network V S)
    (hl : H.Laminar) (hne : ∀ v, (H.row v).Nonempty) (p : Outcomes O → ℝ)
    (hp : IsTable p) (hf : forestEquations H.row p) [∀ v, Nonempty (O v)] :
    ∃ C : FiniteClassicalModel H O, C.law = p :=
  finiteModel_of_separated H hl hne p hp (separated_of_forestEquations H.row hl hne p hp hf)
    (fun v => Classical.choice (inferInstance : Nonempty (O v)))

/-- Pairwise separation of whole subgroups, applied to a subgroup against
the union of all remaining subgroups, gives their joint product. -/
private theorem separated_group_product {S I : Type*} [DecidableEq S] [DecidableEq I]
    (row : V → Finset S) (p : Outcomes O → ℝ) (hp : IsTable p) (hs : separationEquations row p)
    (block : I → Finset V) (sep : ∀ i j, i ≠ j → sourceSeparated row (block i) (block j))
    (L : Finset I) (x : Outcomes O) :
    cylinderMass p (L.biUnion block) x = ∏ i ∈ L, cylinderMass p (block i) x := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [hp.2]
  | insert i L hi ih =>
    have hsep : sourceSeparated row (block i) (L.biUnion block) := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro v hv hB
        obtain ⟨j,hj,hbj⟩ := Finset.mem_biUnion.mp hB
        have hne : i ≠ j := fun e => hi (e ▸ hj)
        exact Finset.disjoint_left.mp (sep i j hne).1 hv hbj
      · intro v hv w hw
        obtain ⟨j,hj,hbj⟩ := Finset.mem_biUnion.mp hw
        have hne : i ≠ j := fun e => hi (e ▸ hj)
        exact (sep i j hne).2 v hv w hbj
    simp only [Finset.biUnion_insert, Finset.prod_insert hi]
    rw [hs (block i) (L.biUnion block) hsep x, ih]

private theorem sep_below_of_disjoint {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hne : ∀ v, (row v).Nonempty) {a b : Finset S} (hd : Disjoint a b) :
    sourceSeparated row (below row a) (below row b) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hva hvb
    obtain ⟨s,hsv⟩ := hne v
    exact Finset.disjoint_left.mp hd ((mem_below.mp hva) hsv) ((mem_below.mp hvb) hsv)
  · intro v hv w hw
    exact Finset.disjoint_of_subset_left (mem_below.mp hv)
      (Finset.disjoint_of_subset_right (mem_below.mp hw) hd)

theorem forestEquations_of_separated {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hl : ∀ u v, Disjoint (row u) (row v) ∨ row u ⊆ row v ∨ row v ⊆ row u)
    (hne : ∀ v, (row v).Nonempty) (p : Outcomes O → ℝ) (hp : IsTable p)
    (hs : separationEquations row p) : forestEquations row p := by
  classical
  let R := nodes row
  have hL := laminar_nodes row hl
  constructor
  · intro x
    let B (j : rootRows R) := below row j.1
    have hsep (i j : rootRows R) (hne' : i ≠ j) : sourceSeparated row (B i) (B j) :=
      sep_below_of_disjoint row hne (roots_disjoint hL i.2 j.2 (fun h => hne' (Subtype.ext h)))
    have he : Finset.univ.biUnion B = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      obtain ⟨j,hj,hv⟩ := exists_containing_root (row_mem_nodes row v)
      exact Finset.mem_biUnion.mpr ⟨⟨j,hj⟩, Finset.mem_univ _, mem_below.mpr hv⟩
    simpa only [he] using separated_group_product row p hp hs B hsep Finset.univ x
  · intro j hj x
    let B (i : childRows R j) := below row i.1
    have hsep (i k : childRows R j) (hne' : i ≠ k) : sourceSeparated row (B i) (B k) :=
      sep_below_of_disjoint row hne (children_disjoint hL j i.2 k.2 (fun h => hne' (Subtype.ext h)))
    have he : Finset.univ.biUnion B = strictBelow row j := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
        have hkid := (mem_strictRows.mp (mem_rootRows.mp i.2).1).2
        have hsub := mem_below.mp hi
        refine mem_strictBelow.mpr ⟨hsub.trans hkid.1, ?_⟩
        intro h
        rw [h] at hsub
        exact hkid.2 (Finset.Subset.antisymm hkid.1 hsub)
      · intro hv
        obtain ⟨i, ⟨hi,hv'⟩,_⟩ := strictRow_partition hL
          (mem_strictRows.mpr ⟨row_mem_nodes row v, mem_strictBelow.mp hv⟩) (hne v)
        exact Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,mem_below.mpr hv'⟩
    simpa only [he] using separated_group_product row p hp hs B hsep Finset.univ x

theorem forestEquations_iff_separated {S : Type*} [DecidableEq S] (row : V → Finset S)
    (hl : ∀ u v, Disjoint (row u) (row v) ∨ row u ⊆ row v ∨ row v ⊆ row u)
    (hne : ∀ v, (row v).Nonempty) (p : Outcomes O → ℝ) (hp : IsTable p) :
    forestEquations row p ↔ separationEquations row p :=
  ⟨separated_of_forestEquations row hl hne p hp, forestEquations_of_separated row hl hne p hp⟩

universe w
/-- The constructive simulator maps directly into both literal source models. -/
theorem modeled_of_forestEquations {S : Type*} [Fintype S] [DecidableEq S] (H : Network V S)
    (hl : H.Laminar) (hne : ∀ v, (H.row v).Nonempty) (p : Outcomes O → ℝ)
    (hp : IsTable p) (hf : forestEquations H.row p) [∀ v, Nonempty (O v)] :
    p ∈ CH.{w} H O ∧ p ∈ QH H O := by
  obtain ⟨C,rfl⟩ := finiteModel_of_forestEquations H hl hne p hp hf
  exact ⟨C.law_mem_CH, C.law_mem_QH⟩

open MeasureTheory ProbabilityTheory

/-- Cylinder masses in the actual arbitrary-latent classical model. Summing
unobserved stochastic rows removes them, without conditioning hidden sources
or substituting a finite latent alphabet. -/
theorem classical_cylinder {S : Type*} [Fintype S] [DecidableEq S] {H : Network V S}
    {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)] (C : ClassicalModel H O Ω)
    (A : Finset V) (x : Outcomes O) :
    cylinderMass C.law A x =
      ∫ z, ∏ v ∈ A, C.response v (fun s => z s.1) (x v) ∂Measure.pi C.sourceLaw := by
  classical
  let F (v : V) : Finset (O v) := if v ∈ A then {x v} else Finset.univ
  have he : Finset.univ.filter (fun y => agrees A y x) = Fintype.piFinset F := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hy v
      by_cases hv : v ∈ A
      · simpa [F,hv] using hy v hv
      · simp [F,hv]
    · intro hy v hv
      simpa [F,hv] using hy v
  rw [cylinderMass, ← Finset.sum_filter, he]
  change (∑ y ∈ _, ∫ z, C.conditionalLaw z y ∂Measure.pi C.sourceLaw) = _
  rw [← integral_finsetSum _ (fun y _ => C.conditionalLaw_integrable y)]
  congr 1
  funext z
  simp only [ClassicalModel.conditionalLaw]
  rw [← Finset.prod_univ_sum F (fun v b => C.response v (fun s => z s.1) b)]
  have hk (v : V) : ∑ b ∈ F v, C.response v (fun s => z s.1) b =
      (if v ∈ A then C.response v (fun s => z s.1) (x v) else 1) := by
    by_cases hv : v ∈ A <;> simp [F,hv,(C.response_table v _).2]
  simp only [hk, Fintype.prod_ite_mem]

/-- In an arbitrary classical realization the two group kernels are functions
of disjoint *tuples* of coordinates in a product of arbitrary source measures.
Their integral factorizes by genuine independence. -/
theorem classical_separation {S : Type*} [Fintype S] [DecidableEq S] {H : Network V S}
    {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)] (C : ClassicalModel H O Ω) :
    separationEquations H.row C.law := by
  classical
  intro A W hs x
  letI := C.sourceLaw_probability
  let J (D : Finset V) := D.biUnion H.row
  have hdis : Disjoint (J A) (J W) := by
    apply Finset.disjoint_left.mpr
    intro s ha hw
    obtain ⟨v,hv,hvs⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨w,hw,hws⟩ := Finset.mem_biUnion.mp hw
    exact Finset.disjoint_left.mp (hs.2 v hv w hw) hvs hws
  let inc (D : Finset V) (v : D) (s : H.Incident v.1) : ↥(J D) :=
    ⟨s.1, Finset.mem_biUnion.mpr ⟨v.1,v.2,H.mem_row.mpr s.2⟩⟩
  let g (D : Finset V) (z : (s : J D) → Ω s.1) : ℝ :=
    ∏ v : D, C.response v.1 (fun s => z (inc D v s)) (x v.1)
  have mg (D : Finset V) : Measurable (g D) :=
    Finset.univ.measurable_fun_prod fun v _ =>
      (C.response_measurable v.1 (x v.1)).comp
        (measurable_pi_iff.mpr fun s => measurable_pi_apply (inc D v s))
  let prune (D : Finset V) (z : (s : S) → Ω s) (s : J D) : Ω s.1 := z s.1
  have mprune (D : Finset V) : Measurable (prune D) :=
    measurable_pi_iff.mpr fun s => measurable_pi_apply s.1
  have allind : iIndepFun (fun (s : S) (z : (a : S) → Ω a) => z s) (Measure.pi C.sourceLaw) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hind : IndepFun (prune A) (prune W) (Measure.pi C.sourceLaw) :=
    allind.indepFun_finset (J A) (J W) hdis fun s => measurable_pi_apply s
  have hind' := hind.comp (mg A) (mg W)
  have factor := hind'.integral_fun_mul_eq_mul_integral
    ((mg A).comp (mprune A)).aestronglyMeasurable ((mg W).comp (mprune W)).aestronglyMeasurable
  have hg (D : Finset V) (z : (s : S) → Ω s) : (g D ∘ prune D) z =
      ∏ v ∈ D, C.response v (fun s => z s.1) (x v) := by
    exact Finset.prod_coe_sort D (fun v => C.response v (fun s => z s.1) (x v))
  simp only [classical_cylinder, Finset.prod_union hs.1]
  simpa only [hg] using factor

theorem classical_forest_iff {S : Type*} [Fintype S] [DecidableEq S] (H : Network V S)
    (hl : H.Laminar) (hne : ∀ v, (H.row v).Nonempty)
    (p : Outcomes O → ℝ) [∀ v, Nonempty (O v)] :
    p ∈ CH.{w} H O ↔ IsTable p ∧ forestEquations H.row p := by
  constructor
  · rintro ⟨Ω,m,C,rfl⟩
    letI := m
    exact ⟨C.law_isTable, forestEquations_of_separated H.row hl hne _ C.law_isTable
      (classical_separation C)⟩
  · rintro ⟨hp,hf⟩
    exact (modeled_of_forestEquations H hl hne p hp hf).1

section QuantumSeparation
open Matrix
open scoped Kronecker ComplexOrder
variable {S : Type*} [Fintype S] [DecidableEq S] {H : Network V S}

private noncomputable def rectEffect (q : QuantumModel H O) (A : Finset V) (x : Outcomes O) :
    Matrix (GlobalBasis q.dim) (GlobalBasis q.dim) ℂ :=
  fun i j => ∏ v, (if v ∈ A then (q.measure v).effect (x v) else 1)
    (fun s => i s v) (fun s => j s v)

private theorem cylinder_born (q : QuantumModel H O) (A : Finset V) (x : Outcomes O) :
    ((cylinderMass q.law A x : ℝ) : ℂ) = (q.stateMatrix * rectEffect q A x).trace := by
  classical
  let F (v : V) : Finset (O v) := if v ∈ A then {x v} else Finset.univ
  have he : Finset.univ.filter (fun y => agrees A y x) = Fintype.piFinset F := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hy v
      by_cases hv : v ∈ A
      · simpa [F,hv] using hy v hv
      · simp [F,hv]
    · intro hy v hv
      simpa [F,hv] using hy v
  have hsum : ∑ o ∈ Fintype.piFinset F, q.effectMatrix o = rectEffect q A x := by
    ext i j
    simp only [Matrix.sum_apply, QuantumModel.effectMatrix, rectEffect]
    rw [← Finset.prod_univ_sum F (fun v a => (q.measure v).effect a
      (fun s => i s v) (fun s => j s v))]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v ∈ A
    · simp [F,hv]
    · simp only [F,hv,ite_false]
      simpa only [Matrix.sum_apply] using congrArg
        (fun M : Matrix (PartyBasis q.dim v) (PartyBasis q.dim v) ℂ =>
          M (fun s => i s v) (fun s => j s v)) (q.measure v).complete
  have hreal o : (q.law o : ℂ) = (q.stateMatrix * q.effectMatrix o).trace := by
    apply Complex.ext
    · rfl
    · exact (Complex.le_def.mp (trace_mul_psd_nonneg q.stateMatrix_positive (q.effectMatrix_positive o))).2
  rw [cylinderMass, ← Finset.sum_filter, he, ← hsum, Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun o _ => hreal o)

private abbrev Component (q : QuantumModel H O) (J : S → Prop) :=
  (s : {s // J s}) → SourceBasis q.dim s.1
private abbrev Ports (q : QuantumModel H O) (J : S → Prop) (v : V) :=
  (s : {s // J s}) → Fin (q.dim s.1 v)

private def componentState (q : QuantumModel H O) (J : S → Prop) [DecidablePred J] :
    Matrix (Component q J) (Component q J) ℂ :=
  fun i j => ∏ s : {s // J s}, (q.state s.1).matrix (i s) (j s)

private def padded (q : QuantumModel H O) (J : S → Prop) [DecidablePred J] (v : V)
    (z : Ports q J v) : PartyBasis q.dim v :=
  fun s => if hs : J s then z ⟨s,hs⟩ else ⟨0,q.dim_pos s v⟩

private def componentEffect (q : QuantumModel H O) (J : S → Prop) [DecidablePred J]
    (A : Finset V) (x : Outcomes O) : Matrix (Component q J) (Component q J) ℂ :=
  fun i j => ∏ v, (if v ∈ A then (q.measure v).effect (x v)
    (padded q J v (fun s => i s v)) (padded q J v (fun s => j s v))
    else (1 : Matrix (Ports q J v) (Ports q J v) ℂ) (fun s => i s v) (fun s => j s v))

private theorem absent_eq (q : QuantumModel H O) (s : S) (v : V) (h : v ∉ H.support s)
    (i j : Fin (q.dim s v)) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hd := q.dim_absent s v h
  omega

private theorem pad_restrict (q : QuantumModel H O) (J : S → Prop) [DecidablePred J] (v : V)
    (h : ∀ s, ¬J s → v ∉ H.support s) (i : PartyBasis q.dim v) :
    padded q J v (fun s => i s.1) = i := by
  funext s
  by_cases hs : J s
  · simp [padded,hs]
  · exact absent_eq q s v (h s hs) _ _

private theorem identity_parts (q : QuantumModel H O) (J : S → Prop) [DecidablePred J]
    (v : V) (i j : PartyBasis q.dim v) :
    (1 : Matrix (PartyBasis q.dim v) _ ℂ) i j =
      (1 : Matrix (Ports q J v) (Ports q J v) ℂ) (fun s => i s.1) (fun s => j s.1) *
      (1 : Matrix (Ports q (fun s => ¬J s) v) (Ports q (fun s => ¬J s) v) ℂ) (fun s => i s.1) (fun s => j s.1) := by
  classical
  simp only [Matrix.one_apply]
  by_cases he : i = j
  · simp [he]
  · have h : ¬ ((fun s : {s // J s} => i s.1) = (fun s : {s // J s} => j s.1) ∧
          (fun s : {s // ¬J s} => i s.1) = (fun s : {s // ¬J s} => j s.1)) := by
      rintro ⟨ha,hb⟩
      apply he
      funext s
      by_cases hs : J s
      · exact congrFun ha ⟨s,hs⟩
      · exact congrFun hb ⟨s,hs⟩
    by_cases ha : (fun s : {s // J s} => i s.1) = (fun s : {s // J s} => j s.1)
    · have hb : ¬(fun s : {s // ¬J s} => i s.1) = (fun s : {s // ¬J s} => j s.1) := fun h' => h ⟨ha,h'⟩
      simp [he,ha,hb]
    · simp [he,ha]

/-- Split the independent source states and the actual original POVMs across
a separation cut. Either group may retain arbitrary finite-dimensional
entangled resources from its own sources. -/
private theorem quantum_rect_factor (q : QuantumModel H O) (J : S → Prop) [DecidablePred J]
    (A W : Finset V) (hdis : Disjoint A W)
    (ha : ∀ v ∈ A, ∀ s, ¬J s → v ∉ H.support s)
    (hw : ∀ v ∈ W, ∀ s, J s → v ∉ H.support s) (x : Outcomes O) :
    ((cylinderMass q.law (A ∪ W) x : ℝ) : ℂ) =
      (componentState q J * componentEffect q J A x).trace *
      (componentState q (fun s => ¬J s) * componentEffect q (fun s => ¬J s) W x).trace := by
  classical
  let e := Equiv.piEquivPiSubtypeProd J (SourceBasis q.dim)
  let L := componentState q J
  let R := componentState q (fun s => ¬J s)
  let F := componentEffect q J A x
  let G := componentEffect q (fun s => ¬J s) W x
  have hstate : q.stateMatrix = (L ⊗ₖ R).submatrix e e := by
    ext i j
    exact (Fintype.prod_subtype_mul_prod_subtype J (fun s => (q.state s).matrix (i s) (j s))).symm
  have heff : rectEffect q (A ∪ W) x = (F ⊗ₖ G).submatrix e e := by
    ext i j
    change rectEffect q (A ∪ W) x i j = F (e i).1 (e j).1 * G (e i).2 (e j).2
    simp only [rectEffect,F,G,componentEffect]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    let a : PartyBasis q.dim v := fun s => i s v
    let b : PartyBasis q.dim v := fun s => j s v
    change (if v ∈ A ∪ W then (q.measure v).effect (x v) else 1) a b =
      (if v ∈ A then (q.measure v).effect (x v) (padded q J v (fun s => a s.1))
        (padded q J v (fun s => b s.1)) else
        (1 : Matrix (Ports q J v) (Ports q J v) ℂ) (fun s => a s.1) (fun s => b s.1)) *
      (if v ∈ W then (q.measure v).effect (x v) (padded q (fun s => ¬J s) v (fun s => a s.1))
        (padded q (fun s => ¬J s) v (fun s => b s.1)) else
        (1 : Matrix (Ports q (fun s => ¬J s) v) (Ports q (fun s => ¬J s) v) ℂ) (fun s => a s.1) (fun s => b s.1))
    by_cases hva : v ∈ A
    · have hvw := Finset.disjoint_left.mp hdis hva
      have hid : (fun s : {s // ¬J s} => a s.1) = (fun s : {s // ¬J s} => b s.1) :=
        funext fun s => absent_eq q s.1 v (ha v hva s s.2) _ _
      simp [hva,hvw,pad_restrict q J v (ha v hva),Matrix.one_apply,hid]
    · by_cases hvw : v ∈ W
      · have hid : (fun s : {s // J s} => a s.1) = (fun s : {s // J s} => b s.1) :=
          funext fun s => absent_eq q s.1 v (hw v hvw s s.2) _ _
        have hn : ∀ s, ¬¬J s → v ∉ H.support s := fun s h => hw v hvw s (not_not.mp h)
        simp [hva,hvw,pad_restrict q (fun s => ¬J s) v hn,Matrix.one_apply,hid]
      · simpa only [Finset.mem_union,hva,hvw,or_self,ite_false] using identity_parts q J v a b
  rw [cylinder_born, hstate, heff, Matrix.submatrix_mul_equiv _ _ _ e _, ← Matrix.mul_kronecker_mul]
  exact (e.sum_comp (fun i => ((L * F) ⊗ₖ (R * G)) i i)).trans (Matrix.trace_kronecker _ _)

private theorem four_rect (m : Finset V → ℝ) (l r : Finset V → ℂ) (A W : Finset V)
    (h11 : ((m (A ∪ W) : ℝ) : ℂ) = l A * r W)
    (h10 : ((m (A ∪ ∅) : ℝ) : ℂ) = l A * r ∅)
    (h01 : ((m (∅ ∪ W) : ℝ) : ℂ) = l ∅ * r W)
    (h00 : ((m (∅ ∪ ∅) : ℝ) : ℂ) = l ∅ * r ∅)
    (hm : m ∅ = 1) : m (A ∪ W) = m A * m W := by
  simp only [Finset.union_empty, Finset.empty_union, hm,Complex.ofReal_one] at h10 h01 h00
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, h11,h10,h01]
  calc
    l A * r W = l A * r W * (l ∅ * r ∅) := by rw [← h00,mul_one]
    _ = _ := by ac_rfl

private theorem quantum_rect_indep (q : QuantumModel H O) (J : S → Prop) [DecidablePred J]
    (A W : Finset V) (hw : Disjoint A W)
    (ha : ∀ v ∈ A, ∀ s, ¬J s → v ∉ H.support s)
    (hb : ∀ v ∈ W, ∀ s, J s → v ∉ H.support s) (x : Outcomes O) :
    cylinderMass q.law (A ∪ W) x = cylinderMass q.law A x * cylinderMass q.law W x := by
  let l (A : Finset V) := (componentState q J * componentEffect q J A x).trace
  let r (W : Finset V) := (componentState q (fun s => ¬J s) * componentEffect q (fun s => ¬J s) W x).trace
  exact four_rect (fun B => cylinderMass q.law B x) l r A W
    (quantum_rect_factor q J A W hw ha hb x)
    (quantum_rect_factor q J A ∅ (by simp) ha (by simp) x)
    (quantum_rect_factor q J ∅ W (by simp) (by simp) hb x)
    (quantum_rect_factor q J ∅ ∅ (by simp) (by simp) (by simp) x)
    ((cylinderMass_empty q.law x).trans q.law_isTable.2)

/-- All source-separated groups in every finite-dimensional quantum network
are independent, including networks in which other incidence rows cross. -/
theorem quantum_separation (q : QuantumModel H O) : separationEquations H.row q.law := by
  classical
  intro A W hw x
  let J (s : S) : Prop := s ∈ A.biUnion H.row
  have ha (v : V) (hv : v ∈ A) (s : S) (h : ¬ J s) : v ∉ H.support s :=
    fun h' => h (Finset.mem_biUnion.mpr ⟨v,hv,H.mem_row.mpr h'⟩)
  have hb (v : V) (hv : v ∈ W) (s : S) (h : J s) : v ∉ H.support s := by
    obtain ⟨u,hu,hs⟩ := Finset.mem_biUnion.mp h
    exact fun h' => Finset.disjoint_left.mp (hw.2 u hu v hv) hs (H.mem_row.mpr h')
  exact quantum_rect_indep q J A W hw.1 ha hb x

theorem quantum_forest_iff (H : Network V S) (hl : H.Laminar) (hne : ∀ v, (H.row v).Nonempty)
    (p : Outcomes O → ℝ) [∀ v, Nonempty (O v)] :
    p ∈ QH H O ↔ IsTable p ∧ forestEquations H.row p := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.law_isTable, forestEquations_of_separated H.row hl hne _ q.law_isTable
      (quantum_separation q)⟩
  · rintro ⟨hp,hf⟩
    exact (modeled_of_forestEquations.{0} H hl hne p hp hf).2

/-- The main assertion and both equivalent descriptions in Proposition 2.1. -/
theorem forest_simulation (H : Network V S) (hl : H.Laminar) (hne : ∀ v, (H.row v).Nonempty)
    (O : V → Type*) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)] :
    QH H O = CH.{w} H O ∧
    QH H O = {p | IsTable p ∧ forestEquations H.row p} ∧
    QH H O = {p | IsTable p ∧ separationEquations H.row p} := by
  refine ⟨Set.ext (fun p => (quantum_forest_iff H hl hne p).trans (classical_forest_iff H hl hne p).symm),
    Set.ext (fun p => quantum_forest_iff H hl hne p), Set.ext (fun p => ?_)⟩
  rw [quantum_forest_iff H hl hne p]
  change (IsTable p ∧ forestEquations H.row p) ↔ IsTable p ∧ separationEquations H.row p
  exact and_congr_right fun hp => forestEquations_iff_separated H.row hl hne p hp

theorem laminar_quantum_closed (H : Network V S) (hl : H.Laminar) (hne : ∀ v, (H.row v).Nonempty)
    (O : V → Type*) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)] :
    IsClosed (QH H O) := by
  rw [(forest_simulation.{0} H hl hne O).2.2]
  have hnon : IsClosed {p : Outcomes O → ℝ | ∀ i, 0 ≤ p i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hone : IsClosed {p : Outcomes O → ℝ | ∑ i, p i = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  exact (hnon.inter hone).inter (isClosed_separationEquations H.row)

end QuantumSeparation

end Tables
end BellEmbeddings.Forest

namespace BellEmbeddings.Forest
open scoped BigOperators
section
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
theorem sourceSeparated_iff_network (H : Network V S) (A W : Finset V) :
    sourceSeparated H.row A W ↔ H.SourceSeparated A W := by
  classical
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨h, fun s => ?_⟩
    by_cases hd : Disjoint (H.support s) A
    · exact Or.inl hd
    · obtain ⟨u,hu,ha⟩ := Finset.not_disjoint_iff.mp hd
      right
      exact Finset.disjoint_left.mpr fun v hv hw =>
        Finset.disjoint_left.mp (hs u ha v hw) (H.mem_row.mpr hu) (H.mem_row.mpr hv)
  · rintro ⟨h,hs⟩
    refine ⟨h, fun i hi j hj => Finset.disjoint_left.mpr ?_⟩
    intro s hsi hsj
    rcases hs s with ha|hb
    · exact Finset.disjoint_left.mp ha (H.mem_row.mp hsi) hi
    · exact Finset.disjoint_left.mp hb (H.mem_row.mp hsj) hj

theorem separationEquations_reduced_iff {O : V → Type*} [∀ v, Fintype (O v)]
    [∀ v, DecidableEq (O v)] {K : Type*} [Semiring K] (H : Network V S)
    (p : Outcomes O → K) : separationEquations H.reduced.row p ↔ separationEquations H.row p := by
  simp only [separationEquations, sourceSeparated_iff_network, Network.sourceSeparated_reduced_iff]

theorem reduced_row_nonempty (H : Network V S) (v : V) : (H.reduced.row v).Nonempty := by
  obtain ⟨s,hs⟩ := H.reduced_covers v
  exact ⟨s, H.reduced.mem_row.mpr hs⟩
end
end BellEmbeddings.Forest

namespace BellEmbeddings.Forest
universe w
section
variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Proposition 2.1 for the original raw network. Only the stated laminarity of
the *canonical* rows is assumed; isolated parties, empty/duplicate/dominated
sources, and the empty vertex set are permitted. -/
theorem raw_forest_simulation (H : Network V S) (hl : H.reduced.Laminar)
    (O : V → Type*) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)] :
    QH H O = CH.{w} H O ∧
    QH H O = {p | IsTable p ∧ forestEquations H.reduced.row p} ∧
    QH H O = {p | IsTable p ∧ separationEquations H.row p} := by
  obtain ⟨hc,hf,hs⟩ := forest_simulation.{w} H.reduced hl (reduced_row_nonempty H) O
  rw [QH_reduced_eq H O] at hc hf hs
  rw [CH_reduced_eq H O] at hc
  exact ⟨hc,hf,hs.trans (Set.ext (fun p =>
    and_congr_right (fun _ => separationEquations_reduced_iff H p)))⟩

/-- Closure of the laws of the unmodified original raw network. -/
theorem raw_laminar_quantum_closed (H : Network V S) (hl : H.reduced.Laminar)
    (O : V → Type*) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)] :
    IsClosed (QH H O) := by
  rw [← QH_reduced_eq H O]
  exact laminar_quantum_closed H.reduced hl (reduced_row_nonempty H) O
end
end BellEmbeddings.Forest
