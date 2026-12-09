import BellEmbeddings.Readout

/-! # Section 3: readout with the publication's exact quantifier order
Either source model uses one fixed readout at a prescribed reporter, for every
choice of the other caller-selected source recipient and all paths between them.
Only source recipients need a common output label. -/
noncomputable section
namespace BellEmbeddings.Readout
open scoped BigOperators
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

/-- Distinct specified recipients really can appear first and last in an enumeration. -/
theorem exists_endpoint_order (T : Finset V) (u r : T) (hne : u ≠ r) :
    ∃ n : ℕ, 0 < n ∧ T.card = n+1 ∧ ∃ e : Fin (n+1) ≃ T,
      pathVertex e 0 = u.1 ∧ pathVertex e n = r.1 := by
  have h₂ : 1 < T.card := Finset.one_lt_card.mpr ⟨u,u.2,r,r.2,fun h => hne (Subtype.ext h)⟩
  let n := T.card - 1
  have hn : 0 < n := by dsimp [n]; omega
  have hk : T.card = n+1 := by dsimp [n]; omega
  let base := (Finset.equivFinOfCardEq (s:=T) hk).symm
  let i : Fin (n+1) := 0
  let j := Fin.last n
  let f := base.trans (Equiv.swap (base i) u)
  have hi : f i = u := by simp [f]
  have hij : i ≠ j := by intro h; have he := congrArg Fin.val h; simpa [i,j,Nat.ne_of_lt hn] using he
  have hfix : u ≠ f j := by intro h; exact hij (f.injective (hi.trans h))
  let e := f.trans (Equiv.swap (f j) r)
  have hi' : e i = u := by simp [e,hi,Equiv.swap_apply_of_ne_of_ne hfix hne]
  have hj' : e j = r := by simp [e]
  refine ⟨n,hn,hk,e,?_,?_⟩
  · change (e ⟨min 0 n,_⟩).1 = u.1
    simpa [i] using congrArg Subtype.val hi'
  · change (e ⟨min n n,_⟩).1 = r.1
    simpa [j,Fin.last] using congrArg Subtype.val hj'

theorem table_nonempty {I : Type*} [Fintype I] {p : I → ℝ} (hp : IsTable p) : Nonempty I := by
  by_contra hn
  haveI : IsEmpty I := not_nonempty_iff.mp hn
  simpa using hp.2

def sourceDiscord {A : Type*} (T : Finset V) (L : ∀ v : T,O v.1 → A) (o : Outcomes O) : ℝ := by
  classical
  exact if ∀ v w : T, L v (o v.1) = L w (o w.1) then 0 else 1

def supportLabels {A : Type*} {T : Finset V} {n : ℕ} (e : Fin (n+1) ≃ T)
    (L : ∀ v : T,O v.1 → A) (o : Outcomes O) (i : ℕ) : A :=
  L (e ⟨min i n,by omega⟩) (o (pathVertex e i))

theorem discord_supportLabels {A : Type*} [DecidableEq A] {T : Finset V} {n : ℕ}
    (e : Fin (n+1) ≃ T) (L : ∀ v : T,O v.1 → A) (o : Outcomes O) :
    discord (supportLabels e L o) n = sourceDiscord T L o := by
  classical
  have h : (∀ i ≤ n, supportLabels e L o i = supportLabels e L o 0) ↔
      ∀ v w : T, L v (o v.1) = L w (o w.1) := by
    constructor
    · intro h
      have he (v : T) : L v (o v.1) = supportLabels e L o 0 := by
        let j := e.symm v
        have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        have hid : (⟨min j.val n,by omega⟩ : Fin (n+1)) = j := Fin.ext (Nat.min_eq_left hj)
        have hv : e j = v := e.apply_symm_apply v
        have he' : supportLabels e L o j.val = L v (o v.1) :=
          congrArg (fun w : T => L w (o w.1)) ((congrArg e hid).trans hv)
        exact he'.symm.trans (h j.val hj)
      exact fun v w => (he v).trans (he w).symm
    · intro h i hi
      exact h (e ⟨min i n,by omega⟩) (e ⟨min 0 n,by omega⟩)
  unfold discord sourceDiscord
  split <;> split <;> first | rfl | tauto

def extendClabel {A : Type*} (T : Finset V) (L : ∀ v : T,O v.1 → A) (base : A) (w : V) (x : O w) : A :=
  if hw : w ∈ T then L ⟨w,hw⟩ x else base

theorem extendClabel_path {A : Type*} {T : Finset V} {n : ℕ} (e : Fin (n+1) ≃ T)
    (L : ∀ v : T,O v.1 → A) (a : A) (o : Outcomes O) (i : ℕ) :
    extendClabel T L a (pathVertex e i) (o (pathVertex e i)) = supportLabels e L o i := by
  simp [extendClabel,pathVertex_mem,supportLabels,pathVertex]


/-- Publication formulation: labels live *only* on the recipient support,
δ is its genuine simultaneous disagreement probability, and the coefficient
is the cardinality of that support minus one, independent of the enumeration. -/
def SupportOrderReadout {A : Type*} [DecidableEq A] {T : Finset V} {n : ℕ}
    (e : Fin (n+1) ≃ T) (L : ∀ v : T, O v.1 → A) (orig measured : Outcomes O → ℝ) : Prop :=
  (∀ b : A, average measured (fun o => if supportLabels e L o n = b then 1 else 0) =
          average orig (fun o => if supportLabels e L o n = b then 1 else 0)) ∧
  (average measured (fun o => mismatch (supportLabels e L o 0) (supportLabels e L o n)) ≤
      ∑ i ∈ Finset.range n, average orig (fun o => mismatch (supportLabels e L o i) (supportLabels e L o (i+1)))) ∧
  ((∑ i ∈ Finset.range n, average orig (fun o => mismatch (supportLabels e L o i) (supportLabels e L o (i+1)))) ≤
      ((T.card - 1 : ℕ) : ℝ) * average orig (sourceDiscord T L))

theorem classical_singleShare_onSupport {A : Type*} [Fintype A] [DecidableEq A]
    {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (C : ClassicalModel H O Ω) (s : S) (maximal : ∀ t ≠ s, ¬H.support s ⊆ H.support t)
    {n : ℕ} (hn : 0 < n) (e : Fin (n+1) ≃ H.support s) (L : ∀ v : H.support s,O v.1 → A) :
    SupportOrderReadout e L C.law (readoutClassicalModel C s (pathVertex e n) (pathVertex_mem e n)).law := by
  obtain ⟨o⟩ := table_nonempty C.law_isTable
  let b := L (e 0) (o (e 0).1)
  have hc : (H.support s).card - 1 = n := by
    have := Finset.card_eq_of_equiv_fin e.symm
    omega
  have ht := classical_singleShare_readout C s maximal hn e (extendClabel (H.support s) L b)
  dsimp only at ht
  simpa only [SupportOrderReadout,hc,extendClabel_path,discord_supportLabels] using ht

theorem quantum_singleShare_onSupport {A : Type*} [Fintype A] [DecidableEq A]
    (q : QuantumModel H O) (s : S) (maximal : ∀ t ≠ s, ¬H.support s ⊆ H.support t)
    {n : ℕ} (hn : 0 < n) (e : Fin (n+1) ≃ H.support s) (L : ∀ v : H.support s,O v.1 → A) :
    SupportOrderReadout e L q.law (readoutQuantumModel q s (pathVertex e n)).law := by
  obtain ⟨o⟩ := table_nonempty q.law_isTable
  let b := L (e 0) (o (e 0).1)
  have hc : (H.support s).card - 1 = n := by
    have := Finset.card_eq_of_equiv_fin e.symm
    omega
  have ht := quantum_singleShare_readout q s maximal hn e (extendClabel (H.support s) L b)
  dsimp only at ht
  simpa only [SupportOrderReadout,hc,extendClabel_path,discord_supportLabels] using ht



/-- The preserved marginal at the *specified* reporter (not part of the path
data), including labels of zero probability. -/
def PreservesLabelAt {A : Type*} [DecidableEq A] {T : Finset V} (r : T)
    (L : ∀ v : T,O v.1 → A) (P Q : Outcomes O → ℝ) : Prop :=
  ∀ b, average Q (fun o => if L r (o r.1) = b then 1 else 0) =
    average P (fun o => if L r (o r.1) = b then 1 else 0)

def EndpointBounds {A : Type*} [DecidableEq A] {T : Finset V} {n : ℕ} (u r : T)
    (e : Fin (n+1) ≃ T) (L : ∀ v : T,O v.1 → A) (P Q : Outcomes O → ℝ) : Prop :=
  let adj := ∑ i ∈ Finset.range n, average P (fun o => mismatch (supportLabels e L o i) (supportLabels e L o (i+1)))
  (average Q (fun o => mismatch (L u (o u.1)) (L r (o r.1))) ≤ adj) ∧
    (adj ≤ ((T.card-1 : ℕ):ℝ) * average P (sourceDiscord T L))

/-- Verbatim quantifier order of Lemma 3.1 on two *prescribed* recipients:
one reporter readout, the correct marginal, and the sharp path estimate for
every ordering from u to r. The labels are not required outside S. -/
def PaperReadoutAt {A : Type*} [DecidableEq A] {T : Finset V} (u r : T)
    (L : ∀ v : T,O v.1 → A) (P Q : Outcomes O → ℝ) : Prop :=
  PreservesLabelAt r L P Q ∧
  ∀ {n : ℕ} (e : Fin (n+1) ≃ T), pathVertex e 0 = u.1 → pathVertex e n = r.1 → EndpointBounds u r e L P Q

theorem paperReadoutAt_of_orders {A : Type*} [DecidableEq A] {T : Finset V}
    (u r : T) (hne : u ≠ r) (L : ∀ v : T,O v.1 → A) (P : Outcomes O → ℝ) (R : T → Outcomes O → ℝ)
    (ho : ∀ {n : ℕ}, 0 < n → ∀ e : Fin (n+1) ≃ T,
      SupportOrderReadout e L P (R ⟨pathVertex e n,pathVertex_mem e n⟩)) :
    PaperReadoutAt u r L P (R r) := by
  have transfer {n : ℕ} (e : Fin (n+1) ≃ T) (hu : pathVertex e 0 = u.1) (hr : pathVertex e n = r.1) :
      PreservesLabelAt r L P (R r) ∧ EndpointBounds u r e L P (R r) := by
    have hn : 0 < n := by
      by_contra! hz
      have hn0 : n = 0 := by omega
      subst n
      exact hne (Subtype.ext (hu.symm.trans hr))
    have ht := ho hn e
    have last : (⟨pathVertex e n,pathVertex_mem e n⟩ : T) = r := Subtype.ext hr
    rw [last] at ht
    obtain ⟨hm,hn,hd⟩ := ht
    have atVal (o : Outcomes O) (i : ℕ) (v : T) (eqv : pathVertex e i = v.1) :
        supportLabels e L o i = L v (o v.1) :=
      congrArg (fun w : T => L w (o w.1)) (Subtype.ext eqv)
    refine ⟨?_,?_,hd⟩
    · simpa only [PreservesLabelAt,fun o => atVal o n r hr] using hm
    · simpa only [fun o => atVal o 0 u hu,fun o => atVal o n r hr] using hn
  obtain ⟨n,_,_,e,hu,hr⟩ := exists_endpoint_order T u r hne
  exact ⟨(transfer e hu hr).1,fun e hu hr => (transfer e hu hr).2⟩

theorem classical_paper_readout {A : Type*} [Fintype A] [DecidableEq A]
    {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (C : ClassicalModel H O Ω) (s : S) (maximal : ∀ t ≠ s, ¬H.support s ⊆ H.support t)
    (u r : H.support s) (hne : u ≠ r) (L : ∀ v : H.support s,O v.1 → A) :
    PaperReadoutAt u r L C.law (readoutClassicalModel C s r.1 r.2).law :=
  paperReadoutAt_of_orders u r hne L C.law (fun v => (readoutClassicalModel C s v.1 v.2).law)
    (fun hn e => classical_singleShare_onSupport C s maximal hn e L)

theorem quantum_paper_readout {A : Type*} [Fintype A] [DecidableEq A]
    (q : QuantumModel H O) (s : S) (maximal : ∀ t ≠ s, ¬H.support s ⊆ H.support t)
    (u r : H.support s) (hne : u ≠ r) (L : ∀ v : H.support s,O v.1 → A) :
    PaperReadoutAt u r L q.law (readoutQuantumModel q s r.1).law :=
  paperReadoutAt_of_orders u r hne L q.law (fun v => (readoutQuantumModel q s v.1).law)
    (fun hn e => quantum_singleShare_onSupport q s maximal hn e L)


end BellEmbeddings.Readout
