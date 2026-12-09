import BellEmbeddings.Compactness
import BellEmbeddings.Crossing
import BellEmbeddings.Limit
import BellEmbeddings.ForwardQuantum
import BellEmbeddings.I3322Bridge

/-! Finite-output and arithmetic parts of §5.2. The local output type is exactly
the paper's reporting alphabet, not a padded surrogate. -/
namespace BellEmbeddings.NetworkLimits
open Crossing Filter Set
open scoped BigOperators Topology ComplexOrder
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

private theorem card_guard (p : Prop) [Decidable p] (T : Type*) [Fintype T] [Fintype (p → T)] :
    Fintype.card (p → T) = if p then Fintype.card T else 1 := by
  classical
  by_cases hp : p
  · rw [if_pos hp]
    exact Fintype.card_congr {
      toFun := fun f => f hp
      invFun := fun a _ => a
      left_inv := fun f => by funext h; rfl
      right_inv := fun _ => rfl }
  · rw [if_neg hp]
    let e : (p → T) ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ h => (hp h).elim
      left_inv := fun _ => by funext h; exact (hp h).elim
      right_inv := by rintro ⟨⟩; rfl }
    simpa using Fintype.card_congr e

/-- Exact cardinality, for arbitrary settings and answers, including an overlap
of setting sources and participants outside both sources. -/
theorem output_card (S T : Finset V) (u v w : V) :
    Fintype.card (Output S T u v w X Y A B) =
      ((if w ∈ S then Fintype.card X else 1) * (if w ∈ T then Fintype.card Y else 1)) *
      ((if w = u then Fintype.card A else 1) * (if w = v then Fintype.card B else 1)) := by
  classical
  simp only [Output, Fintype.card_prod, card_guard]

/-- At the two Bell parties the alphabet size is exactly the corresponding
number of inputs times the number of answers. -/
theorem bell_party_cards (S T : Finset V) (u v : V) (hus : u ∈ S) (hvs : v ∉ S)
    (hvt : v ∈ T) (hut : u ∉ T) :
    Fintype.card (Output S T u v u X Y A B) = Fintype.card X * Fintype.card A ∧
    Fintype.card (Output S T u v v X Y A B) = Fintype.card Y * Fintype.card B := by
  have huv : u ≠ v := fun h => hvs (h ▸ hus)
  constructor <;> rw [output_card] <;> simp [hus,hvs,hvt,hut,huv,Ne.symm huv]

/-- At other parties two settings are the most that can be reported. They need
not both be reported; in particular the outside alphabet is singleton. -/
theorem other_party_card_le (S T : Finset V) (u v w : V) [Nonempty X] [Nonempty Y]
    (hwu : w ≠ u) (hwv : w ≠ v) :
    Fintype.card (Output S T u v w X Y A B) ≤ Fintype.card X * Fintype.card Y := by
  rw [output_card]
  have hs : (if w ∈ S then Fintype.card X else 1) ≤ Fintype.card X := by
    split <;> first | exact le_rfl | exact Fintype.card_pos
  have ht : (if w ∈ T then Fintype.card Y else 1) ≤ Fintype.card Y := by
    split <;> first | exact le_rfl | exact Fintype.card_pos
  simpa [hwu,hwv] using Nat.mul_le_mul hs ht

/-- Exact 10/25 or 6/9 bounds (§5.2), with the geometry of equation (4.1)
and no restriction on the other sources incident to the same parties. -/
theorem binary_cards (n : ℕ) [NeZero n] (S T : Finset V) (u v : V)
    (hus : u ∈ S) (hvs : v ∉ S) (hvt : v ∈ T) (hut : u ∉ T) :
    Fintype.card (Output S T u v u (Fin n) (Fin n) Bool Bool) = n*2 ∧
    Fintype.card (Output S T u v v (Fin n) (Fin n) Bool Bool) = n*2 ∧
    ∀ w, w ≠ u → w ≠ v →
      Fintype.card (Output S T u v w (Fin n) (Fin n) Bool Bool) ≤ n*n := by
  obtain ⟨ha,hb⟩ := bell_party_cards (X:=Fin n) (Y:=Fin n) (A:=Bool) (B:=Bool) S T u v hus hvs hvt hut
  refine ⟨by simpa using ha,by simpa using hb,?_⟩
  intro w hwu hwv
  simpa using other_party_card_le (X:=Fin n) (Y:=Fin n) (A:=Bool) (B:=Bool) S T u v w hwu hwv

/-- When all four Bell alphabets have the common size m, even the Bell parties'
two-component alphabets have size at most m² (the fixed-size reduction in §5.3). -/
theorem square_cards (m : ℕ) [NeZero m] (S T : Finset V) (u v : V)
    (hus : u ∈ S) (hvs : v ∉ S) (hvt : v ∈ T) (hut : u ∉ T) (w : V) :
    Fintype.card (Output S T u v w (Fin m) (Fin m) (Fin m) (Fin m)) ≤ m*m := by
  obtain ⟨ha,hb⟩ := bell_party_cards (X:=Fin m) (Y:=Fin m) (A:=Fin m) (B:=Fin m) S T u v hus hvs hvt hut
  by_cases hwu : w = u
  · subst w; simpa using ha.le
  by_cases hwv : w = v
  · subst w; simpa using hb.le
  simpa using other_party_card_le (X:=Fin m) (Y:=Fin m) (A:=Fin m) (B:=Fin m) S T u v w hwu hwv

private theorem push_entry_of_leftInverse {I J : Type*} [Fintype I] [DecidableEq J]
    (e : I → J) (d : J → I) (hd : Function.LeftInverse d e) (p : I → ℝ) (j : J) :
    push e p j = if e (d j) = j then p (d j) else 0 := by
  classical
  by_cases h : e (d j) = j
  · have hi : ∀ i, e i = j ↔ i = d j := by
      intro i
      exact ⟨fun t => (hd i).symm.trans (congrArg d t), fun t => (congrArg e t).trans h⟩
    simp [push, h, hi]
  · have hi : ∀ i, e i ≠ j := by
      intro i hi
      apply h
      rw [← hi, hd i]
    simp [push, h, hi]

attribute [local instance] Classical.propDecidable
variable [Fintype V]

/-- Coordinate lookup of the literal encoder. Off-image probabilities are zero,
not just arbitrarily small. -/
theorem iota_entry (S T : Finset V) (u v : V) (hus : u ∈ S) (hvt : v ∈ T)
    (μ : X → ℝ) (ν : Y → ℝ) (P : Behavior X Y A B)
    (o : Outcomes (fun w => Output S T u v w X Y A B)) :
    let z := decodeTuple S T u v hus hvt o
    iota S T u v μ ν P o =
      if encodeTuple S T u v z = o then μ z.1.1 * ν z.1.2 * P z.1.1 z.1.2 z.2.1 z.2.2 else 0 := by
  classical
  have hh := push_entry_of_leftInverse (encodeTuple (X:=X) (Y:=Y) (A:=A) (B:=B) S T u v)
    (decodeTuple S T u v hus hvt) (decode_encode S T u v hus hvt) (bellJoint μ ν P) o
  by_cases h : encodeTuple S T u v (decodeTuple S T u v hus hvt o) = o <;>
    simpa [h,iota,bellJoint,joint,prodLaw] using hh

/-- Uniform settings on Fin n, including the exact scalar used in §5.3. -/
def uniform (n : ℕ) (_ : Fin n) : ℝ := (n : ℝ)⁻¹

theorem uniform_law (n : ℕ) [NeZero n] : IsTable (uniform n) := by
  constructor
  · intro i; exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · simp [uniform, NeZero.ne n]

theorem uniform_pos (n : ℕ) [NeZero n] (i : Fin n) : 0 < uniform n i :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))

/-- All actual encoded five-setting coordinates are in the quadratic field,
including the zero entries of inconsistent setting declarations. -/
theorem five_iota_mem_quadratic (S T : Finset V) (u v : V) (hus : u ∈ S) (hvt : v ∈ T)
    (o : Outcomes (fun w => Output S T u v w (Fin 5) (Fin 5) Bool Bool)) :
    iota S T u v (uniform 5) (uniform 5) (FiveLimit.table FiveLimit.endpoint) o ∈
        Subfield.closure ({Real.sqrt 5} : Set ℝ) := by
  rw [iota_entry S T u v hus hvt]
  split
  · let K := Subfield.closure ({Real.sqrt 5} : Set ℝ)
    have h : (5 : ℝ)⁻¹ ∈ K := K.inv_mem (natCast_mem K 5)
    let z := decodeTuple S T u v hus hvt o
    exact K.mul_mem (K.mul_mem h h) (FiveLimit.coordinates_mem_quadratic z.1.1 z.1.2 z.2.1 z.2.2)
  · exact zero_mem _

/-- Every missing network law in the actual finite-table topology admits a
sequence of actual finite realizations converging to it; every such realization
sequence, not only this chosen one, diverges in largest present share dimension. -/
theorem missing_approximants {Src : Type*} [Fintype Src] [DecidableEq Src] (H : Network V Src)
    (O : V → Type*) [∀ w, Fintype (O w)] (p : Outcomes O → ℝ)
    (hp : p ∈ closure (QH H O) \ QH H O) :
    (∃ q : ℕ → QuantumModel H O, Tendsto (fun n => (q n).law) atTop (𝓝 p)) ∧
    ∀ q : ℕ → QuantumModel H O, Tendsto (fun n => (q n).law) atTop (𝓝 p) →
      Tendsto (fun n => QuantumCompactness.largestShare H O (q n)) atTop atTop := by
  constructor
  · obtain ⟨r,hr,ht⟩ := mem_closure_iff_seq_limit.mp hp.1
    choose q hq using fun n => hr n
    refine ⟨q, ?_⟩
    rwa [show (fun n => (q n).law) = r from funext hq]
  · exact fun q => QuantumCompactness.largestShare_tendsto_atTop H O q p hp.2

section Relabel
variable {Src : Type*} [Fintype Src] [DecidableEq Src] {H : Network V Src}
  {O U : V → Type*} [∀ v, Fintype (O v)] [∀ v, Fintype (U v)]

/-- Map each party's *own* output, without comparing symbols at different parties. -/
def tupleMap (f : ∀ v, O v → U v) (o : Outcomes O) : Outcomes U := fun v => f v (o v)

def pushLocal (f : ∀ v, O v → U v) (p : Outcomes O → ℝ) : Outcomes U → ℝ := by
  classical exact push (tupleMap f) p

/-- Local postprocessing of a general positive-operator-valued measurement,
including many-to-one symbol mergers and unused output values. -/
def mapPOVM {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (M : POVM I A) (f : A → B) : POVM I B := by
  classical
  exact {
    effect := fun b => ∑ a, if f a = b then M.effect a else 0
    positive := fun b => Matrix.posSemidef_sum _ (fun a _ => by
      split
      · exact M.positive a
      · exact Matrix.PosSemidef.zero)
    complete := by rw [Finset.sum_comm]; simpa using M.complete }

abbrev relabelQuantum (f : ∀ v, O v → U v) (q : QuantumModel H O) : QuantumModel H U where
  dim := q.dim
  dim_pos := q.dim_pos
  dim_absent := q.dim_absent
  state := q.state
  measure v := mapPOVM (q.measure v) (f v)

private theorem effect_relabel (f : ∀ v, O v → U v) (q : QuantumModel H O) (b : Outcomes U) :
    (relabelQuantum f q).effectMatrix b =
      ∑ a : Outcomes O, if tupleMap f a = b then q.effectMatrix a else 0 := by
  classical
  ext i j
  simp only [QuantumModel.effectMatrix, relabelQuantum, mapPOVM, Matrix.sum_apply, Matrix.ite_apply,
    Matrix.zero_apply, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_ite_zero]
  have e : (∀ v, f v (a v) = b v) ↔ tupleMap f a = b :=
    ⟨fun h => funext h,fun h v => congrFun h v⟩
  simp only [e]

/-- Born probabilities are exactly pushed forward under coarse graining,
even when some output has empty preimage. -/
theorem relabelQuantum_law (f : ∀ v, O v → U v) (q : QuantumModel H O) :
    (relabelQuantum f q).law = pushLocal f q.law := by
  classical
  funext b
  change (q.stateMatrix * (relabelQuantum f q).effectMatrix b).trace.re = _
  rw [effect_relabel,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : tupleMap f a = b <;> simp [h,QuantumModel.law]

theorem mapsTo_QH (H : Network V Src) (f : ∀ v, O v → U v) :
    MapsTo (pushLocal f) (QH H O) (QH H U) := by
  rintro p ⟨q,rfl⟩
  exact ⟨relabelQuantum f q,relabelQuantum_law f q⟩

theorem continuous_pushLocal (f : ∀ v, O v → U v) : Continuous (pushLocal f) := by
  classical
  apply continuous_pi
  intro j
  unfold pushLocal push
  apply continuous_finsetSum
  intro i _
  by_cases h : tupleMap f i = j
  · simp only [h,ite_true]; exact continuous_apply _
  · simp only [h,ite_false]; exact continuous_const

theorem mapsTo_closure_QH (H : Network V Src) (f : ∀ v, O v → U v) :
    MapsTo (pushLocal f) (closure (QH H O)) (closure (QH H U)) :=
  (mapsTo_QH H f).closure (continuous_pushLocal f)

theorem merge_pad (e : ∀ v, O v → U v) (d : ∀ v, U v → O v)
    (h : ∀ v, Function.LeftInverse (d v) (e v)) (p : Outcomes O → ℝ) :
    pushLocal d (pushLocal e p) = p := by
  classical
  have hi : tupleMap d ∘ tupleMap e = id := funext fun a => funext fun v => h v (a v)
  unfold pushLocal
  rw [push_comp,hi,push_id]

/-- Exact and closure membership are reflected by zero padding without changing
the graph, number of sources, local dimensions or allowing signaling. -/
theorem pad_QH_iff (H : Network V Src) (e : ∀ v, O v → U v) (d : ∀ v, U v → O v)
    (h : ∀ v, Function.LeftInverse (d v) (e v)) (p : Outcomes O → ℝ) :
    (pushLocal e p ∈ QH H U ↔ p ∈ QH H O) ∧
    (pushLocal e p ∈ closure (QH H U) ↔ p ∈ closure (QH H O)) := by
  constructor
  · exact ⟨fun hp => merge_pad e d h p ▸ mapsTo_QH H d hp,fun hp => mapsTo_QH H e hp⟩
  · exact ⟨fun hp => merge_pad e d h p ▸ mapsTo_closure_QH H d hp,fun hp => mapsTo_closure_QH H e hp⟩

/-- Encoding on *any* exact coordinate representation: copy an input symbol
or output its zero. The only tests compare finite output indices, never real numbers. -/
def exactPadding {K : Type*} [Zero K] [DecidableEq (Outcomes U)]
    (e : ∀ v, O v → U v) (d : ∀ v, U v → O v) (p : Outcomes O → K) (b : Outcomes U) : K :=
  if tupleMap e (tupleMap d b) = b then p (tupleMap d b) else 0

theorem pushLocal_entry [DecidableEq (Outcomes U)]
    (e : ∀ v, O v → U v) (d : ∀ v, U v → O v)
    (h : ∀ v, Function.LeftInverse (d v) (e v)) (p : Outcomes O → ℝ) (b : Outcomes U) :
    pushLocal e p b = exactPadding e d p b := by
  classical
  have hp := push_entry_of_leftInverse (tupleMap e) (tupleMap d)
    (fun o => funext (fun v => h v (o v))) p b
  have eqdec (d₁ d₂ : DecidableEq (Outcomes U)) :
      @push _ _ _ d₁ (tupleMap e) p b = @push _ _ _ d₂ (tupleMap e) p b := by
    rw [Subsingleton.elim d₁ d₂]
  calc
    pushLocal e p b = push (tupleMap e) p b := eqdec _ _
    _ = exactPadding e d p b := by
      by_cases he : tupleMap e (tupleMap d b) = b <;> simpa [he,exactPadding] using hp

theorem exactPadding_preserves {K : Type*} [Zero K] [DecidableEq (Outcomes U)] (D : Set K)
    (hz : 0 ∈ D) (e : ∀ v, O v → U v) (d : ∀ v, U v → O v) (p : Outcomes O → K)
    (hp : ∀ a, p a ∈ D) (b : Outcomes U) : exactPadding e d p b ∈ D := by
  unfold exactPadding
  split
  · exact hp _
  · exact hz

/-- An actual uniform finite alphabet, together with explicit local right
decoders. Nonemptiness of each original alphabet is precisely the paper's
hypothesis needed to assign a fallback for formerly unused output values. -/
theorem exists_uniform_padding [∀ v, Nonempty (O v)] (H : Network V Src)
    (N : ℕ) (hk : ∀ v, Fintype.card (O v) ≤ N) :
    ∃ (e : ∀ v, O v → Fin N) (d : ∀ v, Fin N → O v),
      (∀ v, Function.LeftInverse (d v) (e v)) ∧ ∀ p : Outcomes O → ℝ,
      (pushLocal e p ∈ QH H (fun _ => Fin N) ↔ p ∈ QH H O) ∧
      (pushLocal e p ∈ closure (QH H (fun _ => Fin N)) ↔ p ∈ closure (QH H O)) := by
  classical
  let e : ∀ v, O v ↪ Fin N := fun v => Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (O v) ≤ Fintype.card (Fin N) by simpa using hk v))
  let d : ∀ v, Fin N → O v := fun v => Function.invFun (e v)
  have hd (v : V) : Function.LeftInverse (d v) (e v) := Function.leftInverse_invFun (e v).injective
  exact ⟨fun v => e v,d,hd,fun p => pad_QH_iff H _ d hd p⟩

end Relabel

section Forward
variable {Src : Type*} [Fintype Src] [DecidableEq Src]

theorem continuous_iota (S T : Finset V) (u v : V) (μ : X → ℝ) (ν : Y → ℝ) :
    Continuous (iota (A:=A) (B:=B) S T u v μ ν) := by
  classical
  apply continuous_pi
  intro o
  unfold iota push bellJoint joint prodLaw
  apply continuous_finsetSum
  intro i _
  by_cases hi : encodeTuple S T u v i = o
  · simp only [hi,ite_true]; fun_prop
  · simp only [hi,ite_false]; exact continuous_const

/-- Physical forward preservation extends to finite-table closure without using
any inverse theorem. -/
theorem iota_mem_closure_of_Cqa [Nonempty X] [Nonempty Y] (H : Network V Src)
    (u v : V) (s t z : Src) (hus : u ∈ H.support s) (hvt : v ∈ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : P ∈ Cqa X Y A B) :
    iota (H.support s) (H.support t) u v μ ν P ∈
      closure (QH H (fun w => Output (H.support s) (H.support t) u v w X Y A B)) := by
  have hm : MapsTo (iota (H.support s) (H.support t) u v μ ν)
     (Cq X Y A B) (QH H (fun w => Output (H.support s) (H.support t) u v w X Y A B)) :=
     fun P hp => ForwardQuantum.iota_mem_QH_of_Cq H u v s t z hus hvt huz hvz μ ν hμ hν P hp
  exact hm.closure (continuous_iota _ _ _ _ _ _) hP

theorem five_network_limit (H : Network V Src) (u v : V) (s t z : Src)
    (hus : u ∈ H.support s) (hvt : v ∈ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z) :
    iota (H.support s) (H.support t) u v (uniform 5) (uniform 5) (FiveLimit.table FiveLimit.endpoint) ∈
     closure (QH H (fun w => Output (H.support s) (H.support t) u v w (Fin 5) (Fin 5) Bool Bool)) :=
  iota_mem_closure_of_Cqa H u v s t z hus hvt huz hvz _ _ (uniform_law 5) (uniform_law 5) _
    FiveLimit.explicit_missing_point.1

theorem nine_network_limit (H : Network V Src) (u v : V) (s t z : Src)
    (hus : u ∈ H.support s) (hvt : v ∈ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z) :
    ∃ p ∈ Cqa (Fin 3) (Fin 3) Bool Bool \ Cq (Fin 3) (Fin 3) Bool Bool,
      iota (H.support s) (H.support t) u v (uniform 3) (uniform 3) p ∈
       closure (QH H (fun w => Output (H.support s) (H.support t) u v w (Fin 3) (Fin 3) Bool Bool)) := by
  obtain ⟨p,hp⟩ := I3322Bridge.missing_point
  exact ⟨p,hp,iota_mem_closure_of_Cqa H u v s t z hus hvt huz hvz _ _ (uniform_law 3) (uniform_law 3) _ hp.1⟩

/-- In an ordinary finite Bell scenario, even a nonrealizable closure point
satisfies every genuine conditional probability-row constraint. -/
theorem isBehavior_of_mem_Cqa (p : Behavior X Y A B) (hp : p ∈ Cqa X Y A B) : IsBehavior p := by
  intro x y
  constructor
  · intro ab
    let e : Behavior X Y A B → ℝ := fun r => r x y ab.1 ab.2
    have hc : Continuous e := by dsimp [e]; fun_prop
    exact closure_minimal
      (t := {r | 0 ≤ e r}) (s := Cq X Y A B)
      (fun _ ⟨q,h⟩ => h ▸ (q.law_isBehavior x y).1 ab) (isClosed_le continuous_const hc) hp
  · let e : Behavior X Y A B → ℝ := fun r => ∑ ab : A × B, r x y ab.1 ab.2
    have hc : Continuous e := by dsimp [e]; fun_prop
    exact closure_minimal
      (t := {r | e r = 1}) (s := Cq X Y A B)
      (fun _ ⟨q,h⟩ => h ▸ (q.law_isBehavior x y).2) (isClosed_eq hc continuous_const) hp

/-- Encoding sends every valid input to an actual probability table.  This
includes no-instances of the undecidability problem, not just realizable inputs. -/
theorem iota_isTable (S T : Finset V) (u v : V) (μ : X → ℝ) (ν : Y → ℝ)
    (hμ : IsTable μ) (hν : IsTable ν) (p : Behavior X Y A B) (hp : IsBehavior p) :
    IsTable (iota S T u v μ ν p) := by
  classical
  unfold iota
  apply finitePush_isTable
  constructor
  · intro i
    exact mul_nonneg (mul_nonneg (hμ.1 _) (hν.1 _)) ((hp i.1.1 i.1.2).1 i.2)
  · unfold bellJoint joint prodLaw
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hp _ _).2]
    simp only [mul_one,Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,hν.2,mul_one]
    exact hμ.2

/-- For the square m-setting m-answer scenario, formula (5.2) for any finite
input array, with all off-image entries exactly zero. -/
theorem uniform_iota_entry (m : ℕ) (S T : Finset V) (u v : V) (hus : u ∈ S) (hvt : v ∈ T)
    (p : Behavior (Fin m) (Fin m) A B)
    (o : Outcomes (fun w => Output S T u v w (Fin m) (Fin m) A B)) :
    let r := decodeTuple S T u v hus hvt o
    iota S T u v (uniform m) (uniform m) p o =
      if encodeTuple S T u v r = o then p r.1.1 r.1.2 r.2.1 r.2.2 / (m:ℝ)^2 else 0 := by
  rw [iota_entry S T u v hus hvt]
  by_cases ok : encodeTuple S T u v (decodeTuple S T u v hus hvt o) = o <;>
    simp [ok,uniform,pow_two,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

/-- All coefficients stay in *any* subfield of ℝ containing the original
entries, including the real algebraic subfield. -/
theorem uniform_iota_mem_subfield (K : Subfield ℝ) (m : ℕ) (S T : Finset V) (u v : V)
    (hus : u ∈ S) (hvt : v ∈ T) (p : Behavior (Fin m) (Fin m) A B)
    (hp : ∀ x y a b, p x y a b ∈ K)
    (o : Outcomes (fun w => Output S T u v w (Fin m) (Fin m) A B)) :
    iota S T u v (uniform m) (uniform m) p o ∈ K := by
  rw [uniform_iota_entry m S T u v hus hvt]
  split
  · exact K.div_mem (hp _ _ _ _) (K.pow_mem (natCast_mem K m) 2)
  · exact K.zero_mem

/-- Single common output alphabet Fin(m²), rather than only a heterogeneous
tuple bounded by m². The two local padding maps are chosen independently of
the input probabilities. -/
theorem square_uniform_padding {Src : Type*} [Fintype Src] [DecidableEq Src]
    (H : Network V Src) (m : ℕ) [NeZero m] (S T : Finset V) (u v : V)
    (hus : u ∈ S) (hvs : v ∉ S) (hvt : v ∈ T) (hut : u ∉ T) :
    let O := fun w => Output S T u v w (Fin m) (Fin m) (Fin m) (Fin m)
    ∃ (e : ∀ w, O w → Fin (m*m)) (d : ∀ w, Fin (m*m) → O w),
      (∀ w, Function.LeftInverse (d w) (e w)) ∧ ∀ p : Outcomes O → ℝ,
      (pushLocal e p ∈ QH H (fun _ => Fin (m*m)) ↔ p ∈ QH H O) ∧
      (pushLocal e p ∈ closure (QH H (fun _ => Fin (m*m))) ↔ p ∈ closure (QH H O)) := by
  exact exists_uniform_padding H (m*m) (square_cards m S T u v hus hvs hvt hut)


end Forward


end
end BellEmbeddings.NetworkLimits
