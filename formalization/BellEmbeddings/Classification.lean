import BellEmbeddings.NetworkLimits
import BellEmbeddings.ForwardQuantum
import BellEmbeddings.ClassicalInverse
import BellEmbeddings.Forest
import BellEmbeddings.Model
import BellEmbeddings.Crossing
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Computability.Reduce
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-output classical separation, and exact decision semantics

Independent pieces of the classification in sections 1 and 5 of the manuscript.
These declarations are not the classification theorem. In particular no
undecidable predicate or nonclosed Bell set is postulated here.
-/

namespace BellEmbeddings
namespace Classification

/-- Tables for two parties, two binary settings, and two binary answers.
The arguments in order are Alice's setting, Bob's setting, Alice's answer,
Bob's answer. -/
abbrev BinaryTable := Bool → Bool → Bool → Bool → ℝ

/-- Vertex of the Bell-local set: fixed deterministic responses to all inputs. -/
def det (a b : Bool → Bool) : BinaryTable :=
  fun x y u v => if u = a x ∧ v = b y then 1 else 0

/-- Average of the winning event under the uniform product input law.
On the first three settings the answers agree, and on the fourth they differ. -/
noncomputable def win (P : BinaryTable) : ℝ :=
  (P false false false false + P false false true true +
   P false true false false + P false true true true +
   P true false false false + P true false true true +
   P true true false true + P true true true false) / 4

/-- A deterministic local strategy wins at most three of the four games. -/
theorem det_win_le (a b : Bool → Bool) : win (det a b) ≤ (3 / 4 : ℝ) := by
  generalize ha0 : a false = a0
  generalize ha1 : a true = a1
  generalize hb0 : b false = b0
  generalize hb1 : b true = b1
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    norm_num [win, det, ha0, ha1, hb0, hb1]

theorem win_combo (a b : ℝ) (P Q : BinaryTable) :
    win (a • P + b • Q) = a * win P + b * win Q := by
  simp only [win, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Uniform CHSH local bound on the entire convex hull, not only its vertices. -/
theorem local_win_le {P : BinaryTable}
    (h : P ∈ convexHull ℝ {Q : BinaryTable | ∃ a b, Q = det a b}) :
    win P ≤ (3 / 4 : ℝ) := by
  apply (convexHull_min (t := {Q : BinaryTable | win Q ≤ (3 / 4 : ℝ)}) ?_ ?_) h
  · rintro Q ⟨a, b, rfl⟩
    exact det_win_le a b
  · intro Q hQ R hR a b ha hb hab
    change win (a • Q + b • R) ≤ 3 / 4
    change win Q ≤ 3 / 4 at hQ
    change win R ≤ 3 / 4 at hR
    rw [win_combo]
    calc
      a * win Q + b * win R ≤ a * (3 / 4) + b * (3 / 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hQ ha) (mul_le_mul_of_nonneg_left hR hb)
      _ = (a + b) * (3 / 4) := by ring
      _ = 3 / 4 := by rw [hab, one_mul]

/-- The common model uses distributions over deterministic strategy pairs.
Its event bound follows from the actual convex hull estimate. -/
theorem cloc_win_le {P : BinaryTable} (h : P ∈ Cloc Bool Bool Bool Bool) :
    win P ≤ (3 / 4 : ℝ) := by
  classical
  letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  obtain ⟨w, hw, hp⟩ := h
  apply local_win_le
  have hdec : P = ∑ f : (Bool → Bool) × (Bool → Bool), w f • det f.1 f.2 := by
    funext x y a b
    rw [hp x y a b]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, det, mul_ite, mul_one, mul_zero]
    simp only [eq_comm]
  rw [hdec]
  exact (convex_convexHull ℝ _).sum_mem (fun f _ => hw.1 f) hw.2
    (fun f _ => subset_convexHull ℝ _ ⟨f.1, f.2, rfl⟩)

/-! The explicit two-qubit CHSH strategy, including positivity, normalization,
the actual tensor-product trace, and the uniform four-setting win probability. -/
noncomputable section
namespace CHSH
open Matrix
open scoped ComplexOrder

private abbrev BitMat := Matrix (Fin 2) (Fin 2) ℂ
private def bias : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2
private theorem bias_conj : star bias = bias := by simp [bias]
private theorem bias_sq : bias ^ 2 = (1 / 2 : ℂ) := by
  have hr : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hc := congrArg (fun r : ℝ => (r:ℂ)) hr
  push_cast at hc
  unfold bias
  linear_combination (1 / 4 : ℂ) * hc
private def outcomeSign (o : Bool) : ℂ := if o then -1 else 1
private def aliceEff (x o : Bool) : BitMat :=
  let s := outcomeSign o
  if x then !![1/2, s/2; s/2, 1/2]
  else !![(1+s)/2, 0; 0, (1-s)/2]
private def bobEff (y o : Bool) : BitMat :=
  let s := outcomeSign o
  let t := outcomeSign y
  !![(1+s*bias)/2, t*s*bias/2; t*s*bias/2,(1-s*bias)/2]

private lemma psd_of_proj {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (h₁ : M.conjTranspose = M) (h₂ : M*M=M) : M.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self M
  rwa [h₁,h₂] at h

private theorem alice_positive (x o : Bool) : (aliceEff x o).PosSemidef := by
  apply psd_of_proj
  · cases x <;> cases o <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.conjTranspose_apply, aliceEff, outcomeSign]
  · cases x <;> cases o <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, aliceEff, outcomeSign]
private theorem bob_positive (y o : Bool) : (bobEff y o).PosSemidef := by
  apply psd_of_proj
  · cases y <;> cases o <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.conjTranspose_apply, bobEff, outcomeSign, bias_conj, bias]
  · cases y <;> cases o <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, bobEff, outcomeSign] <;>
      ring_nf <;> rw [bias_sq] <;> ring

private theorem alice_complete (x : Bool) : ∑ o, aliceEff x o = 1 := by
  cases x <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_bool, aliceEff, outcomeSign, Matrix.one_apply]

private theorem bob_complete (y : Bool) : ∑ o, bobEff y o = 1 := by
  cases y <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_bool, bobEff, outcomeSign, Matrix.one_apply] <;> ring

private abbrev Pair := Fin 2 × Fin 2
private def rho : Matrix Pair Pair ℂ := fun i j =>
  if i.1 = i.2 ∧ j.1 = j.2 then 1/2 else 0

private theorem rho_positive : rho.PosSemidef := by
  apply psd_of_proj
  · apply Matrix.ext; intro i j
    simp only [Matrix.conjTranspose_apply, rho]
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [hi, hj]
  · apply Matrix.ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.mul_apply, rho, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem rho_trace : rho.trace = 1 := by
  norm_num [Matrix.trace, Matrix.diag, rho, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem expectation (M N : BitMat) :
    (rho * tensorMatrix M N).trace =
    (M 0 0*N 0 0 + M 0 1*N 0 1 + M 1 0*N 1 0 + M 1 1*N 1 1) / 2 := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, rho,tensorMatrix,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

def strategy : BellQuantumModel Bool Bool Bool Bool where
  dimA := 2
  dimB := 2
  dimA_pos := by decide
  dimB_pos := by decide
  state := ⟨rho, rho_positive, rho_trace⟩
  alice x := ⟨aliceEff x, alice_positive x, alice_complete x⟩
  bob y := ⟨bobEff y, bob_positive y, bob_complete y⟩

private lemma strategy_entry (x y a b : Bool) :
    strategy.law x y a b =
    ((aliceEff x a 0 0*bobEff y b 0 0 + aliceEff x a 0 1*bobEff y b 0 1 +
     aliceEff x a 1 0*bobEff y b 1 0 + aliceEff x a 1 1*bobEff y b 1 1) / 2).re := by
  change (rho * tensorMatrix (aliceEff x a) (bobEff y b)).trace.re = _
  rw [expectation]

theorem strategy_win : win strategy.law = (2 + Real.sqrt 2) / 4 := by
  simp only [win, strategy_entry]
  norm_num [aliceEff,bobEff,outcomeSign,bias, Complex.div_re, Complex.mul_re, Complex.div_im, Complex.mul_im]
  <;> ring

theorem exists_quantum_nonlocal :
    ∃ P : BinaryTable, P ∈ Cq Bool Bool Bool Bool ∧ P ∉ Cloc Bool Bool Bool Bool := by
  refine ⟨strategy.law, ⟨strategy,rfl⟩, ?_⟩
  intro h
  have hwin := cloc_win_le h
  rw [strategy_win] at hwin
  have hs : (Real.sqrt 2)^2 = 2 := by norm_num
  have h0 := Real.sqrt_nonneg 2
  nlinarith

/-- Uniform binary input marginal. -/
def uniformBit (_ : Bool) : ℝ := 1 / 2

private def winningEvent (z : (Bool × Bool) × (Bool × Bool)) : Bool :=
  (z.2.1 ^^ z.2.2) == (z.1.1 && z.1.2)

private theorem winningEvent_mass (P : BinaryTable) :
    Crossing.push winningEvent (Crossing.bellJoint uniformBit uniformBit P) true = win P := by
  norm_num [Crossing.push, Crossing.bellJoint, Crossing.joint, Crossing.prodLaw,
    winningEvent, uniformBit, Fintype.sum_prod_type, Fintype.sum_bool, win]
  ring

private theorem uniform_total (P : BinaryTable)
    (h : ∀ x y, ∑ ab : Bool × Bool, P x y ab.1 ab.2 = 1) :
    ∑ z, Crossing.bellJoint uniformBit uniformBit P z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Crossing.bellJoint, Crossing.joint, Crossing.prodLaw, uniformBit,
    ← Finset.mul_sum, h]
  norm_num

private theorem local_row_total (Q : BinaryTable) (hQ : Q ∈ Cloc Bool Bool Bool Bool) (x y : Bool) :
    ∑ ab : Bool × Bool, Q x y ab.1 ab.2 = 1 := by
  classical
  letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  obtain ⟨w,hw,hp⟩ := hQ
  simp_rw [hp]
  rw [Finset.sum_comm]
  calc
    _ = ∑ f, w f := by
      apply Finset.sum_congr rfl
      intro f _
      cases ha : f.1 x <;> cases hb : f.2 y <;>
        simp [Fintype.sum_prod_type, Fintype.sum_bool, ha,hb]
    _ = 1 := hw.2

private theorem strategy_row_total (x y : Bool) :
    ∑ ab : Bool × Bool, strategy.law x y ab.1 ab.2 = 1 := by
  cases x <;> cases y <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,strategy_entry,aliceEff,bobEff,
      outcomeSign,bias,Complex.div_re,Complex.mul_re,Complex.div_im,Complex.mul_im] <;> ring

/-- The input-weighted TV distance of the explicit quantum CHSH table from
*every* Bell-local behavior is at least (√2−1)/4. No supremum or compactness
assumption about a set of strategies is used. -/
theorem bell_tv_gap (Q : BinaryTable) (hQ : Q ∈ Cloc Bool Bool Bool Bool) :
    (Real.sqrt 2 - 1) / 4 ≤ Crossing.dPi uniformBit uniformBit strategy.law Q := by
  have hevent := Crossing.event_le_tv winningEvent _ _
    ((uniform_total _ strategy_row_total).trans (uniform_total Q (local_row_total Q hQ)).symm)
  rw [winningEvent_mass,winningEvent_mass,strategy_win] at hevent
  exact le_trans (by linarith [cloc_win_le hQ])
    ((le_abs_self ((2+Real.sqrt 2)/4-win Q)).trans hevent)

end CHSH
end

/-- Turing-decidability on a promise of valid finite input encodings. No oracle
for an exact real, and no Lean `Decidable` instance, is accepted as a machine.
The program need halt only on valid inputs. -/
def DecidesOn {α : Type*} [Primcodable α] (valid answer : α → Prop) : Prop :=
  ∃ f : α → Part Bool, Partrec f ∧
    ∀ x, valid x → ∃ b ∈ f x, (b = true ↔ answer x)

/-- Transfer of decision algorithms through a computable reduction on valid inputs;
behaviour on inputs outside the promise is unrestricted. -/
theorem decidesOn_pullback {α β : Type*} [Primcodable α] [Primcodable β]
    {va pa : α → Prop} {vb pb : β → Prop} {f : α → β}
    (hf : Computable f) (hv : ∀ x, va x → vb (f x))
    (he : ∀ x, va x → (pa x ↔ pb (f x))) :
    DecidesOn vb pb → DecidesOn va pa := by
  rintro ⟨g, hg, h⟩
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  intro x hx
  obtain ⟨b, hb, hbiff⟩ := h (f x) (hv x hx)
  exact ⟨b, hb, hbiff.trans (he x hx).symm⟩

/-- Sequentially ask a membership program about a finite family of valid
instances. If a query is nonterminating, its result is not read as false. -/
private def foldQueries {α β : Type*} (g : β → Part Bool) (candidate : α → ℕ → β) (x : α) :
    ℕ → Part Bool
  | 0 => Part.some false
  | n+1 => (foldQueries g candidate x n).bind fun acc =>
      (g (candidate x n)).map fun b => acc || b

private theorem partrec_foldQueries {α β : Type*} [Primcodable α] [Primcodable β]
    {g : β → Part Bool} {candidate : α → ℕ → β} {count : α → ℕ}
    (hg : Partrec g) (hc : Computable₂ candidate) (hn : Computable count) :
    Partrec fun x => foldQueries g candidate x (count x) := by
  have hq : Partrec fun z : α × (ℕ × Bool) => g (candidate z.1 z.2.1) :=
    hg.comp (hc.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hor : Computable₂ fun z : α × (ℕ × Bool) => fun b : Bool => z.2.2 || b :=
    (Primrec.or.to_comp.comp ((Computable.snd.comp Computable.snd).comp Computable.fst) Computable.snd).to₂
  have h := Partrec.nat_rec (g := fun _ : α => Part.some false)
    (h := fun x (z : ℕ × Bool) => (g (candidate x z.1)).map fun b => z.2 || b)
    hn (Partrec.const' (Part.some false)) (hq.map hor).to₂
  exact h.of_eq fun x => by
    induction count x with
    | zero => rfl
    | succ n ih => simp only [foldQueries, ih]

private theorem foldQueries_correct {α β : Type*} (g : β → Part Bool) (candidate : α → ℕ → β)
    (answer : β → Prop) (x : α) (n : ℕ)
    (hs : ∀ k < n, ∃ b ∈ g (candidate x k), (b = true ↔ answer (candidate x k))) :
    ∃ acc ∈ foldQueries g candidate x n, (acc = true ↔ ∃ k < n, answer (candidate x k)) := by
  induction n with
  | zero =>
    exact ⟨false,Part.mem_some_iff.mpr rfl,by simp⟩
  | succ n ih =>
    obtain ⟨acc,ha,hacc⟩ := ih (fun k hk => hs k (by omega))
    obtain ⟨b,hb,hhb⟩ := hs n (by omega)
    refine ⟨acc || b, Part.mem_bind ha (Part.mem_map _ hb), ?_⟩
    rw [Bool.or_eq_true, hacc, hhb]
    constructor
    · rintro (⟨k,hk,ha⟩ | ha)
      · exact ⟨k,by omega,ha⟩
      · exact ⟨n,by omega,ha⟩
    · rintro ⟨k,hk,ha⟩
      by_cases hkn : k=n
      · exact Or.inr (hkn ▸ ha)
      · exact Or.inl ⟨k,by omega,ha⟩

/-- A finite uniform disjunction of computably generated promised queries is
also decidable on its promise if the target predicate is. This is the actual
Cook-reduction combinator needed by FMS Theorem 7.2, not a many-one assertion,
and not on its own a proof of FMS undecidability or the physical reduction. -/
theorem decidesOn_finite_or {α β : Type*} [Primcodable α] [Primcodable β]
    {va : α → Prop} {vb pb : β → Prop} {count : α → ℕ} {candidate : α → ℕ → β}
    (hn : Computable count) (hc : Computable₂ candidate)
    (hv : ∀ x, va x → ∀ k < count x, vb (candidate x k)) :
    DecidesOn vb pb → DecidesOn va (fun x => ∃ k < count x, pb (candidate x k)) := by
  rintro ⟨g,hg,hs⟩
  refine ⟨fun x => foldQueries g candidate x (count x),partrec_foldQueries hg hc hn,?_⟩
  intro x hx
  exact foldQueries_correct g candidate pb x (count x) (fun k hk => hs _ (hv x hx k hk))

end Classification
end BellEmbeddings
noncomputable section
namespace BellEmbeddings.Classification.CHSH
open Crossing
universe w
variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

theorem uniformBit_isTable : IsTable uniformBit :=
  ⟨fun _ => by norm_num [uniformBit], by norm_num [uniformBit,Fintype.sum_bool]⟩

def networkLaw (H : Network V S) (s t : S) (u v : V) :=
  iota (H.support s) (H.support t) u v uniformBit uniformBit strategy.law

/-- The actual CHSH behavior on the full crossing network belongs to QH, satisfies
all source separation identities, but lies the definite distance (√2−1)/(4κ)
outside CH, including arbitrary and nonatomic classical independent sources. -/
theorem network_witness (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h) :
    let O := fun w => Output (H.support s) (H.support t) u v w Bool Bool Bool Bool
    let p := networkLaw H s t u v
    let κ : ℝ := (H.support s).card + (H.support t).card + 1
    p ∈ QH H O ∧ p ∉ CH.{w} H O ∧ Forest.separationEquations H.row p ∧
    (Real.sqrt 2 - 1) / (4*κ) ≤ distanceTo tv p (CH.{w} H O) := by
  dsimp only
  have hq : networkLaw H s t u v ∈ QH H _ :=
    ForwardQuantum.iota_mem_QH_of_Cq H u v s t z hus hvt huz hvz _ _ uniformBit_isTable
      uniformBit_isTable strategy.law ⟨strategy,rfl⟩
  refine ⟨hq,?_,?_,?_⟩
  · intro h
    have hcl := (iota_mem_CH_iff H u v s t z hus hvs hvt hut huz hvz hsmax htmax
      _ _ uniformBit_isTable uniformBit_isTable (fun _ => by norm_num [uniformBit])
      (fun _ => by norm_num [uniformBit]) strategy.law strategy.law_isBehavior).mp h
    have hwin := cloc_win_le hcl
    rw [strategy_win] at hwin
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  · obtain ⟨q,hp⟩ := hq
    rw [← hp]
    exact Forest.quantum_separation q
  · unfold distanceTo
    apply le_csInf
    · obtain ⟨Q,hQ⟩ := classical_bell_nonempty (X:=Bool) (Y:=Bool) (A:=Bool) (B:=Bool)
      have henc := iota_mem_CH_of_Cloc H u v s t z hus hvt huz hvz _ _ uniformBit_isTable
        uniformBit_isTable Q hQ
      exact ⟨_,_,henc,rfl⟩
    · rintro _ ⟨R,hR,rfl⟩
      obtain ⟨Q,hQ,hi⟩ := robust_classical H u v s t z hus hvs hvt hut huz hvz hsmax htmax
        _ _ uniformBit_isTable uniformBit_isTable strategy.law strategy.law_isBehavior R hR
      have hg := (bell_tv_gap Q hQ).trans hi
      rw [tv_comm R] at hg
      apply (div_le_iff₀ (by positivity)).mpr
      change _ ≤ tv (iota (H.support s) (H.support t) u v uniformBit uniformBit strategy.law) R * _
      linarith

/-- Distinct reduced supports are an actual antichain, including singleton
sources added at isolated raw vertices. -/
theorem reduced_source_maximal (H : Network V S) (s : H.ReducedSource) :
    ∀ t ≠ s, ¬ H.reduced.support s ⊆ H.reduced.support t := by
  intro t hts hsub
  change s.val ⊆ t.val at hsub
  apply hts
  apply Subtype.ext
  have hs := (H.mem_reducedSupports_iff s.val).mp s.property
  have ht := (H.mem_reducedSupports_iff t.val).mp t.property
  have hsn : s.val.Nonempty := by
    rcases hs with ⟨_,hh,_⟩ | ⟨v,_,hv⟩
    · exact hh
    · rw [← hv]; exact Finset.singleton_nonempty _
  rcases ht with ⟨⟨i,hi⟩,_,_⟩ | ⟨v,_,hv⟩
  · rcases hs with ⟨_,_,hmax⟩ | ⟨v,hiso,hv⟩
    · rw [← hi] at hsub ⊢
      exact (hmax i hsub).symm
    · have hvs : v ∈ s.val := hv ▸ Finset.mem_singleton_self _
      exact False.elim (hiso i (hi ▸ hsub hvs))
  · rw [← hv] at hsub ⊢
    obtain ⟨a,ha⟩ := hsn
    have e : a=v := Finset.mem_singleton.mp (hsub ha)
    subst a
    exact Finset.Subset.antisymm (Finset.singleton_subset_iff.mpr ha) hsub

/-- Failure of laminarity is witnessed by all three concrete source roles. -/
theorem exists_crossing_of_not_laminar (H : Network V S) (hn : ¬ H.Laminar) :
    ∃ u v, H.Crossing u v := by
  classical
  by_contra! h
  apply hn
  intro u v
  by_contra! hx
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hx.1
  obtain ⟨s,hs,hs'⟩ := Finset.not_subset.mp hx.2.1
  obtain ⟨t,ht,ht'⟩ := Finset.not_subset.mp hx.2.2
  exact h u v ⟨⟨z,hz,hz'⟩,⟨s,hs,hs'⟩,⟨t,ht',ht⟩⟩

theorem four_outputs (C D : Finset V) (u v : V)
    (hu : u ∈ C) (hv : v ∉ C) (hv' : v ∈ D) (hu' : u ∉ D) (w : V) :
    Fintype.card (Output C D u v w Bool Bool Bool Bool) ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := NetworkLimits.bell_party_cards (X:=Bool) (Y:=Bool) (A:=Bool) (B:=Bool)
    C D u v hu hv hv' hu'
  by_cases hwu : w=u
  · subst w; norm_num [h₁]
  by_cases hwv : w=v
  · subst w; norm_num [h₂]
  simpa using NetworkLimits.other_party_card_le (X:=Bool) (Y:=Bool) (A:=Bool) (B:=Bool)
    C D u v w hwu hwv

/-- A uniform four-outcome-per-party CHSH separation on *every* raw network
whose reduced rows cross, with the explicit nonlinear-model TV distance bound. -/
theorem raw_network_witness (H : Network V S) (hn : ¬ H.reduced.Laminar) :
    ∃ (u v : V) (s t : H.ReducedSource),
    let O := fun w => Output s.val t.val u v w Bool Bool Bool Bool
    let p := networkLaw H.reduced s t u v
    let κ : ℝ := s.val.card + t.val.card + 1
    (∀ w, Fintype.card (O w) ≤ 4) ∧ p ∈ QH H O ∧ p ∉ CH.{w} H O ∧
    Forest.separationEquations H.row p ∧
      (Real.sqrt 2 - 1)/(4*κ) ≤ distanceTo tv p (CH.{w} H O) := by
  obtain ⟨u,v,⟨z,huz,hvz⟩,⟨s,hus,hvs⟩,⟨t,hut,hvt⟩⟩ := exists_crossing_of_not_laminar H.reduced hn
  simp only [Network.mem_row] at huz hvz hus hvs hut hvt
  have hh := network_witness.{w} H.reduced u v s t z hus hvs hvt hut huz hvz
    (reduced_source_maximal H s) (reduced_source_maximal H t)
  dsimp only at hh
  rw [CH_reduced_eq H, QH_reduced_eq H] at hh
  obtain ⟨hq,hnc,hsep,hgap⟩ := hh
  exact ⟨u,v,s,t,four_outputs s.val t.val u v hus hvs hvt hut,hq,hnc,
    (Forest.separationEquations_reduced_iff H _).mp hsep,hgap⟩

/-- Classification (i) iff (ii), with exact raw semantics and no promise that
the network has no isolated, dominated, or repeated source supports. -/
theorem laminar_iff_all_models_equal (H : Network V S) :
    H.reduced.Laminar ↔ (∀ (O : V → Type) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]
      [∀ v, Nonempty (O v)], QH H O = CH.{w} H O) := by
  constructor
  · intro hl O _ _ _
    exact (Forest.raw_forest_simulation H hl O).1
  · intro hall
    by_contra h
    obtain ⟨u,v,s,t,_,hq,hnc,_,_⟩ := raw_network_witness.{w} H h
    exact hnc ((hall (fun w => Output s.val t.val u v w Bool Bool Bool Bool)) ▸ hq)
/-- Fritz's source-separation criterion for every output tuple is exact
precisely in the laminar case. -/
theorem laminar_iff_classical_separation (H : Network V S) :
    H.reduced.Laminar ↔ (∀ (O : V → Type) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]
      [∀ v, Nonempty (O v)], CH.{w} H O =
        {p | IsTable p ∧ Forest.separationEquations H.row p}) := by
  constructor
  · intro hl O _ _ _
    obtain ⟨hc,_,hs⟩ := Forest.raw_forest_simulation.{w} H hl O
    exact hc.symm.trans hs
  · intro hall
    by_contra h
    obtain ⟨u,v,s,t,_,hq,hnc,hsep,_⟩ := raw_network_witness.{w} H h
    apply hnc
    rw [hall (fun w => Output s.val t.val u v w Bool Bool Bool Bool)]
    obtain ⟨q,hq⟩ := hq
    exact ⟨hq ▸ q.law_isTable,hsep⟩

end BellEmbeddings.Classification.CHSH
