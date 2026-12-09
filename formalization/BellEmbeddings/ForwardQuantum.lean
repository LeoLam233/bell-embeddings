import BellEmbeddings.Crossing
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Physical forward direction of (4.1): copied classical settings and one
ordinary bipartite (possibly mixed) state are actual independent raw network
sources. No physical or Bell realization is taken as an unproved hypothesis
beyond membership of the input Bell law. -/
namespace BellEmbeddings.ForwardQuantum
noncomputable section
open Matrix Crossing
open scoped BigOperators Kronecker ComplexOrder

variable {I J X Y A B V : Type*}
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A nonempty propositional slot holds precisely one symbol. -/
private def slotEquiv (p : Prop) (hp : p) (T : Type*) : (p → T) ≃ T where
  toFun f := f hp
  invFun t _ := t
  left_inv f := by funext h; rfl
  right_inv _ := rfl

/-- Turn a measurement present precisely under proposition p into a measurement of
guarded symbols. If p is false, both the basis and the only possible output are
singletons. -/
def guardedPOVM (p : Prop) [Decidable p] (M : p → POVM I A) : POVM (p → I) (p → A) := by
  classical
  by_cases hp : p
  · let r := Routing.reindexPOVM (M hp) (slotEquiv p hp I)
    exact { effect := fun a => r.effect (a hp)
            positive := fun a => r.positive (a hp)
            complete := ((slotEquiv p hp A).sum_comp r.effect).trans r.complete }
  · letI : IsEmpty p := ⟨hp⟩
    exact { effect := fun _ => 1
            positive := fun _ => Matrix.PosSemidef.one
            complete := by simp }

theorem guardedPOVM_entry (p : Prop) [Decidable p] (M : p → POVM I A)
    (a : p → A) (i j : p → I) :
    (guardedPOVM p M).effect a i j = if hp : p then (M hp).effect (a hp) (i hp) (j hp) else 1 := by
  classical
  by_cases hp : p
  · simp [guardedPOVM, hp, Routing.reindexPOVM, slotEquiv, Matrix.submatrix_apply]
  · have h : i = j := by funext t; exact (hp t).elim
    simp [guardedPOVM, hp, Matrix.one_apply, h]

/-- Independent POVMs on an actual product basis. -/
def pairPOVM (M : POVM I A) (N : POVM J B) : POVM (I × J) (A × B) where
  effect ab := (M.effect ab.1) ⊗ₖ (N.effect ab.2)
  positive ab := (M.positive ab.1).kronecker (N.positive ab.2)
  complete := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hm := congrArg (fun Z : Matrix I I ℂ => Z i k) M.complete
    have hn := congrArg (fun Z : Matrix J J ℂ => Z j l) N.complete
    simp only [Matrix.sum_apply] at hm hn
    rw [hm,hn]
    exact congrArg (fun Z : Matrix (I × J) (I × J) ℂ => Z (i,j) (k,l)) Matrix.one_kronecker_one

/-- The auxiliary source type has exactly the required three independent roles:
none is the Bell pair, some true/some false the setting sources. -/
abbrev Role := Option Bool

private def threeEquiv (F : Role → Type*) :
    ((r : Role) → F r) ≃ F none × (F (some true) × F (some false)) where
  toFun f := (f none, f (some true), f (some false))
  invFun t
    | none => t.1
    | some true => t.2.1
    | some false => t.2.2
  left_inv f := by funext r; cases r with
                   | none => rfl
                   | some b => cases b <;> rfl
  right_inv t := by rfl

private def roles [DecidableEq V] (S T : Finset V) (u v : V) : Network V Role where
  support
    | none => {u,v}
    | some true => S
    | some false => T

variable [DecidableEq V] [Fintype V]
private abbrev QSlot (d e : ℕ) (u v w : V) := (w = u → Fin d) × (w = v → Fin e)

private def dim (S T : Finset V) (u v : V) (X Y : Type*) [Fintype X] [Fintype Y]
    (d e : ℕ) (r : Role) (w : V) : ℕ :=
  match r with
  | none => Fintype.card (QSlot d e u v w)
  | some true => Fintype.card (w ∈ S → X)
  | some false => Fintype.card (w ∈ T → Y)

/-- The Bell-source's whole raw basis is *exactly* a pair of the two original
local Bell bases, with trivial shares at all other parties. -/
private def bellBasisEquiv (S T : Finset V) (u v : V) (X Y : Type*) [Fintype X] [Fintype Y] (d e : ℕ) :
    SourceBasis (dim S T u v X Y d e) none ≃ Fin d × Fin e :=
  (Equiv.piCongrRight (fun w => (Fintype.equivFin (QSlot d e u v w)).symm)).trans {
    toFun := fun f => ((f u).1 rfl,(f v).2 rfl)
    invFun := fun ij w => (fun _ => ij.1, fun _ => ij.2)
    left_inv := by
      intro f
      funext w
      apply Prod.ext <;> funext h <;> subst w <;> rfl
    right_inv := fun _ => rfl }

private def partyEquiv (S T : Finset V) (u v w : V) (X Y : Type*) [Fintype X] [Fintype Y] (d e : ℕ) :
    PartyBasis (dim S T u v X Y d e) w ≃ (QSlot d e u v w) × ((w ∈ S → X) × (w ∈ T → Y)) :=
  (threeEquiv _).trans
    (((Fintype.equivFin (QSlot d e u v w)).symm).prodCongr
      (((Fintype.equivFin (w ∈ S → X)).symm).prodCongr (Fintype.equivFin (w ∈ T → Y)).symm))

private def codeX (S T : Finset V) (u v : V) (Y : Type*) [Fintype Y] (d e : ℕ) (x : X) :
    SourceBasis (dim S T u v X Y d e) (some true) :=
  fun w => Fintype.equivFin (w ∈ S → X) (fun _ => x)

private def codeY (S T : Finset V) (u v : V) (X : Type*) [Fintype X] (d e : ℕ) (y : Y) :
    SourceBasis (dim S T u v X Y d e) (some false) :=
  fun w => Fintype.equivFin (w ∈ T → Y) (fun _ => y)

private def pullDensity {I J : Type*} [Fintype I] [Fintype J]
    (E : J ≃ I) (ρ : DensityMatrix I) : DensityMatrix J where
  matrix := ρ.matrix.submatrix E E
  positive := ρ.positive.submatrix E
  trace_one := (E.sum_comp (fun i => ρ.matrix i i)).trans ρ.trace_one

private def state (S T : Finset V) (u v : V) (μ : X → ℝ) (ν : Y → ℝ)
    (hμ : IsTable μ) (hν : IsTable ν) (q : BellQuantumModel X Y A B)
    (r : Role) : DensityMatrix (SourceBasis (dim S T u v X Y q.dimA q.dimB) r) :=
  match r with
  | none => pullDensity (bellBasisEquiv S T u v X Y q.dimA q.dimB) q.state
  | some true => copiedSource μ hμ (codeX S T u v Y q.dimA q.dimB)
  | some false => copiedSource ν hν (codeY S T u v X q.dimA q.dimB)

private def alice (S : Finset V) (u w : V) (hus : u ∈ S) (q : BellQuantumModel X Y A B)
    (j : w ∈ S → X) : w = u → POVM (Fin q.dimA) A :=
  fun h => q.alice (j (h.symm ▸ hus))

private def bob (T : Finset V) (v w : V) (hvt : v ∈ T) (q : BellQuantumModel X Y A B)
    (j : w ∈ T → Y) : w = v → POVM (Fin q.dimB) B :=
  fun h => q.bob (j (h.symm ▸ hvt))

private def measurement (S T : Finset V) (u v w : V) (hus : u ∈ S) (hvt : v ∈ T)
    (q : BellQuantumModel X Y A B) :
    POVM (PartyBasis (dim S T u v X Y q.dimA q.dimB) w) (Output S T u v w X Y A B) := by
  classical
  exact Routing.reindexPOVM (controlledAnswer fun j : (w ∈ S → X) × (w ∈ T → Y) =>
      pairPOVM (guardedPOVM (w=u) (alice S u w hus q j.1))
        (guardedPOVM (w=v) (bob T v w hvt q j.2)))
    (partyEquiv S T u v w X Y q.dimA q.dimB)

private theorem empty_guard_card (p : Prop) [Decidable p] (hp : ¬p) (I : Type*) [Fintype I] :
    Fintype.card (p → I) = 1 := by
  letI : IsEmpty p := ⟨hp⟩
  simp

/-- The auxiliary three-role experiment is already a literal finite-dimensional
quantum model with independent sources and complete POVMs at every party. -/
def realizer [Nonempty X] [Nonempty Y] (S T : Finset V) (u v : V) (hus : u ∈ S) (hvt : v ∈ T)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (q : BellQuantumModel X Y A B) :
    QuantumModel (roles S T u v) (fun w => Output S T u v w X Y A B) where
  dim := dim S T u v X Y q.dimA q.dimB
  dim_pos r w := by
    haveI : Nonempty (Fin q.dimA) := ⟨⟨0,q.dimA_pos⟩⟩
    haveI : Nonempty (Fin q.dimB) := ⟨⟨0,q.dimB_pos⟩⟩
    cases r with
    | none => exact Fintype.card_pos
    | some b => cases b <;> exact Fintype.card_pos
  dim_absent r w h := by
    cases r with
    | none =>
      have hn : w ≠ u ∧ w ≠ v := by simpa [roles] using h
      simp [dim,QSlot,Fintype.card_prod,empty_guard_card _ hn.1,empty_guard_card _ hn.2]
    | some b => cases b with
                | false => exact empty_guard_card _ h Y
                | true => exact empty_guard_card _ h X
  state := state S T u v μ ν hμ hν q
  measure w := measurement S T u v w hus hvt q


/-- Reassociate the six indices of a three-source trace so the two copied
states can be contracted independently before evaluating joint probabilities. -/
private def copyPairEquiv (Q C D : Type*) : ((Q × C × D) × (Q × C × D)) ≃
    (C × C) × (D × D) × (Q × Q) where
  toFun z := ((z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2),(z.1.1,z.2.1))
  invFun z := ((z.2.2.1,z.1.1,z.2.1.1),(z.2.2.2,z.1.2,z.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem three_contraction {Q C D : Type*} [Fintype Q] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] (R : Matrix Q Q ℂ)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν) (f : X → C) (g : Y → D)
    (F : (Q × C × D) → (Q × C × D) → ℂ) :
    (∑ i : Q × C × D, ∑ j : Q × C × D,
      (R i.1 j.1 * ((copiedSource μ hμ f).matrix i.2.1 j.2.1 *
        (copiedSource ν hν g).matrix i.2.2 j.2.2)) * F j i) =
    ∑ x, (μ x : ℂ) * ∑ y, (ν y : ℂ) * ∑ i : Q, ∑ j : Q,
      R i j * F (j, f x, g y) (i, f x, g y) := by
  let S := (copiedSource μ hμ f).matrix
  let T := (copiedSource ν hν g).matrix
  have rearr := Fintype.sum_equiv (copyPairEquiv Q C D)
    (fun z => (R z.1.1 z.2.1 * (S z.1.2.1 z.2.2.1 * T z.1.2.2 z.2.2.2)) * F z.2 z.1)
    (fun z => S z.1.1 z.1.2 * (T z.2.1.1 z.2.1.2 *
      (R z.2.2.1 z.2.2.2 * F (z.2.2.2,z.1.2,z.2.1.2) (z.2.2.1,z.1.1,z.2.1.1))))
    (fun z => by dsimp [copyPairEquiv]; ring)
  have hmid : (∑ i : Q × C × D, ∑ j : Q × C × D,
      (R i.1 j.1 * (S i.2.1 j.2.1 * T i.2.2 j.2.2)) * F j i) =
     ∑ i : C, ∑ j : C, S i j * (∑ k : D, ∑ l : D, T k l *
        (∑ b : Q, ∑ c : Q, R b c * F (c,j,l) (b,i,k))) := by
    simpa only [Fintype.sum_prod_type, Finset.mul_sum] using rearr
  rw [hmid]
  have cut := copiedSource_born μ hμ f (Matrix.of (fun (j i : C) =>
       ∑ k : D, ∑ l : D, T k l * (∑ b : Q, ∑ c : Q, R b c * F (c,j,l) (b,i,k))))
  change (∑ i : C, ∑ j : C, S i j * _) = _ at cut
  simp only [Matrix.of_apply] at cut
  rw [cut]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact copiedSource_born ν hν g (Matrix.of fun (l k : D) =>
    ∑ b : Q, ∑ c : Q, R b c * F (c,f x,l) (b,f x,k))

private theorem controlled_diagonal {L : Type*} [Fintype L] [DecidableEq L]
    (M : L → POVM I A) (o : L × A) (i j : I) (z : L) :
    (controlledAnswer M).effect o (i,z) (j,z) =
      if o.1 = z then (M z).effect o.2 i j else 0 := by
  classical
  by_cases h : o.1=z
  · simp [controlledAnswer, basisDensity, Matrix.single_apply, h]
  · simp [controlledAnswer, basisDensity, Matrix.single_apply, h, Ne.symm h]

private theorem prod_only (v : V) (K : (w : V) → w = v → ℂ) :
    (∏ w, if h : w = v then K w h else 1) = K v rfl := by
  rw [Fintype.prod_eq_single v]
  · simp
  · intro w hw
    simp [hw]

section Eval
attribute [local instance] Classical.propDecidable
variable {S T : Finset V} {u v : V} (hus : u ∈ S) (hvt : v ∈ T)
    (q : BellQuantumModel X Y A B)
private abbrev D := dim S T u v X Y q.dimA q.dimB
private abbrev QB := SourceBasis (D (S:=S) (T:=T) (u:=u) (v:=v) q) none
private abbrev CB := SourceBasis (D (S:=S) (T:=T) (u:=u) (v:=v) q) (some true)
private abbrev DB := SourceBasis (D (S:=S) (T:=T) (u:=u) (v:=v) q) (some false)
private abbrev lift3 (z : QB (S:=S) (T:=T) (u:=u) (v:=v) q)
      (k : CB (S:=S) (T:=T) (u:=u) (v:=v) q) (l : DB (S:=S) (T:=T) (u:=u) (v:=v) q) :
      GlobalBasis (D (S:=S) (T:=T) (u:=u) (v:=v) q) :=
  (threeEquiv _).symm (z,k,l)
private abbrev copyIndices (z : QB (S:=S) (T:=T) (u:=u) (v:=v) q) (x : X) (y : Y) :=
  lift3 q z (codeX S T u v Y q.dimA q.dimB x) (codeY S T u v X q.dimA q.dimB y)
private abbrev qPart (z : QB (S:=S) (T:=T) (u:=u) (v:=v) q) (w : V) : QSlot q.dimA q.dimB u v w :=
  (Fintype.equivFin (QSlot q.dimA q.dimB u v w)).symm (z w)

private theorem read_copy (z : QB (S:=S) (T:=T) (u:=u) (v:=v) q) (x : X) (y : Y) (w : V) :
    partyEquiv S T u v w X Y q.dimA q.dimB (fun r => (copyIndices q z x y) r w) =
     (qPart q z w, ((fun _ => x),(fun _ => y))) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> exact Equiv.symm_apply_apply _ _

private theorem measurement_at_copy (z z' : QB (S:=S) (T:=T) (u:=u) (v:=v) q)
    (x : X) (y : Y) (w : V) (o : Output S T u v w X Y A B) :
    (measurement S T u v w hus hvt q).effect o (fun r => copyIndices q z x y r w)
      (fun r => copyIndices q z' x y r w) =
    if o.1 = ((fun _ => x), (fun _ => y)) then
     ((if h : w=u then (q.alice x).effect (o.2.1 h) ((qPart q z w).1 h) ((qPart q z' w).1 h) else 1) *
      (if h : w=v then (q.bob y).effect (o.2.2 h) ((qPart q z w).2 h) ((qPart q z' w).2 h) else 1))
    else 0 := by
  classical
  unfold measurement Routing.reindexPOVM Matrix.submatrix
  simp only [Matrix.of_apply,read_copy,controlled_diagonal]
  split
  · simp [pairPOVM,Matrix.kronecker_apply,guardedPOVM_entry,alice,bob]
  · rfl

private theorem product_at_copy (z z' : QB (S:=S) (T:=T) (u:=u) (v:=v) q)
    (x : X) (y : Y) (o : Outcomes (fun w => Output S T u v w X Y A B)) :
    (∏ w, (measurement S T u v w hus hvt q).effect (o w) (fun r => copyIndices q z x y r w)
        (fun r => copyIndices q z' x y r w)) =
      if ∀ w, (o w).1 = ((fun _ => x),(fun _ => y)) then
        (q.alice x).effect ((o u).2.1 rfl) ((qPart q z u).1 rfl) ((qPart q z' u).1 rfl) *
        (q.bob y).effect ((o v).2.2 rfl) ((qPart q z v).2 rfl) ((qPart q z' v).2 rfl)
      else 0 := by
  classical
  simp_rw [measurement_at_copy]
  rw [Fintype.prod_ite_zero, Finset.prod_mul_distrib,prod_only,prod_only]

private theorem sourcePair (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (x : X) (y : Y) (o : Outcomes (fun w => Output S T u v w X Y A B)) :
    (∑ i : QB (S:=S) (T:=T) (u:=u) (v:=v) q, ∑ j : QB (S:=S) (T:=T) (u:=u) (v:=v) q,
      (state S T u v μ ν hμ hν q none).matrix i j *
        ∏ w, (measurement S T u v w hus hvt q).effect (o w)
          (fun r => copyIndices q j x y r w) (fun r => copyIndices q i x y r w)) =
      if ∀ w, (o w).1 = ((fun _ => x),(fun _ => y)) then
        (q.state.matrix * tensorMatrix ((q.alice x).effect ((o u).2.1 rfl))
          ((q.bob y).effect ((o v).2.2 rfl))).trace else 0 := by
  classical
  simp_rw [product_at_copy]
  by_cases ok : ∀ w, (o w).1 = ((fun _ => x),(fun _ => y))
  · simp only [ok,implies_true,ite_true]
    let E := bellBasisEquiv S T u v X Y q.dimA q.dimB
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    apply Fintype.sum_equiv E
    intro i
    apply Fintype.sum_equiv E
    intro j
    rfl
  · simp [ok]

private theorem iota_sum (μ : X → ℝ) (ν : Y → ℝ) (P : Behavior X Y A B)
    (o : Outcomes (fun w => Output S T u v w X Y A B)) :
    iota S T u v μ ν P o =
      ∑ x, μ x * ∑ y, ν y * (if ∀ w, (o w).1 = ((fun _ => x),(fun _ => y)) then
        P x y ((o u).2.1 rfl) ((o v).2.2 rfl) else 0) := by
  classical
  have enc (x : X) (y : Y) (a : A) (b : B) : encodeTuple S T u v ((x,y),(a,b)) = o ↔
      (∀ w, (o w).1 = ((fun _ => x),(fun _ => y))) ∧ a = (o u).2.1 rfl ∧ b = (o v).2.2 rfl := by
    constructor
    · rintro h; subst o
      exact ⟨fun _ => rfl,rfl,rfl⟩
    · rintro ⟨h,rfl,rfl⟩
      funext w
      apply Prod.ext
      · exact (h w).symm
      · apply Prod.ext <;> funext e <;> subst w <;> rfl
  unfold iota push bellJoint joint prodLaw
  simp only [Fintype.sum_prod_type,enc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases ok : ∀ w, (o w).1 = ((fun _ => x),(fun _ => y))
  · simp [ok,ite_and,mul_assoc]
  · simp [ok]

/-- The integral contraction of the concrete auxiliary quantum realizer is
the entire encoded array, state by state, not just its designated marginals. -/
theorem realizer_law [Nonempty X] [Nonempty Y] (μ : X → ℝ) (ν : Y → ℝ)
    (hμ : IsTable μ) (hν : IsTable ν) :
    (realizer S T u v hus hvt μ ν hμ hν q).law = iota S T u v μ ν q.law := by
  classical
  funext o
  let qq := realizer S T u v hus hvt μ ν hμ hν q
  let d := dim S T u v X Y q.dimA q.dimB
  let E := threeEquiv (SourceBasis d)
  let R := (state S T u v μ ν hμ hν q none).matrix
  let f := codeX (X:=X) S T u v Y q.dimA q.dimB
  let g := codeY (Y:=Y) S T u v X q.dimA q.dimB
  let F := fun (j i : SourceBasis d none × SourceBasis d (some true) × SourceBasis d (some false)) =>
    qq.effectMatrix o (E.symm j) (E.symm i)
  have ht : qq.law o = (∑ i : SourceBasis d none × SourceBasis d (some true) × SourceBasis d (some false),
      ∑ j : SourceBasis d none × SourceBasis d (some true) × SourceBasis d (some false),
      (R i.1 j.1 * ((copiedSource μ hμ f).matrix i.2.1 j.2.1 *
        (copiedSource ν hν g).matrix i.2.2 j.2.2)) * F j i).re := by
    unfold QuantumModel.law Matrix.trace
    congr 1
    change (∑ i : GlobalBasis d, ∑ j : GlobalBasis d, qq.stateMatrix i j * qq.effectMatrix o j i) = _
    apply Fintype.sum_equiv E
    intro i
    apply Fintype.sum_equiv E
    intro j
    dsimp only [F,Equiv.symm_apply_apply]
    simp only [QuantumModel.stateMatrix,Fintype.prod_option,Fintype.prod_bool]
    rfl
  change qq.law o = _
  rw [ht,three_contraction R μ ν hμ hν f g F,iota_sum]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  have inner := sourcePair hus hvt q μ ν hμ hν x y o
  change (∑ i,∑ j, R i j * F (j,f x,g y) (i,f x,g y)) = _ at inner
  by_cases ok : ∀ w, (o w).1 = ((fun _ => x),(fun _ => y)) <;>
    simpa [ok,Complex.re_sum,Complex.mul_re,BellQuantumModel.law] using congrArg Complex.re inner


end Eval


/-- Exact finite-dimensional quantum forward half of the crossing theorem for
the real raw network, with its original party set and **all** original sources.
The auxiliary three roles may be absorbed into any containing target supports. -/
theorem iota_mem_QH_of_Cq {Src : Type*} [Fintype Src] [DecidableEq Src]
    [Nonempty X] [Nonempty Y] (H : Network V Src) (u v : V) (s t z : Src)
    (hus : u ∈ H.support s) (hvt : v ∈ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : P ∈ Cq X Y A B) :
    iota (H.support s) (H.support t) u v μ ν P ∈
      QH H (fun w => Output (H.support s) (H.support t) u v w X Y A B) := by
  classical
  obtain ⟨q,rfl⟩ := hP
  let f : Role → Src
    | none => z
    | some true => s
    | some false => t
  have roleSub : ∀ r, (roles (H.support s) (H.support t) u v).support r ⊆ H.support (f r) := by
    intro r
    cases r with
    | none =>
      intro w hw
      rcases Finset.mem_insert.mp hw with h | h
      · simpa only [h] using huz
      · simpa only [Finset.mem_singleton.mp h] using hvz
    | some b => cases b <;> exact Finset.Subset.rfl
  let qq := realizer (H.support s) (H.support t) u v hus hvt μ ν hμ hν q
  exact ⟨qq.route f roleSub, (funext (qq.route_law f roleSub)).trans (realizer_law hus hvt q μ ν hμ hν)⟩

end
end BellEmbeddings.ForwardQuantum
