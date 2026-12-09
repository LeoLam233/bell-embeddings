import BellEmbeddings.ClassicalInverse
import BellEmbeddings.ForwardQuantum
import BellEmbeddings.ReadoutJoint
import BellEmbeddings.QuantumInverseFactor

/-! # Final coupling and relabeling for the quantum robust inverse

The estimate is made on the *observed* simultaneous experiment; no joint
measurement with the old (generally incompatible) full reporter POVM is posited.
A coarse response is the sum of its individual effects, not postselection on the outputs.
-/
namespace BellEmbeddings.Crossing
open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder
noncomputable section
variable {I J U V X Y A B : Type*}

section FiniteEffects

/-- Sum of the effects reporting a given output label. -/
def coarsePOVM [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq B]
    (P : POVM I A) (f : A → B) : POVM I B where
  effect b := ∑ i ∈ Finset.univ.filter (fun j => f j = b), P.effect i
  positive b := Matrix.posSemidef_sum _ (fun i _ => P.positive i)
  complete := by
    rw [show (∑ b, ∑ i ∈ Finset.univ.filter (fun j => f j = b), P.effect i) =
      ∑ b, ∑ i, if f i = b then P.effect i else 0 by simp only [Finset.sum_filter]]
    rw [Finset.sum_comm]
    simpa using P.complete

/-- Normalized setting distribution of an actual single-share measurement. -/
theorem readoutBorn_table [Fintype I] [DecidableEq I] [Fintype A]
    (ρ : DensityMatrix I) (D : POVM I A) :
    IsTable (fun a => (ρ.matrix * D.effect a).trace.re) := by
  constructor
  · intro a; exact (Complex.le_def.mp (trace_mul_psd_nonneg ρ.positive (D.positive a))).1
  · change (∑ a, Complex.reAddGroupHom ((ρ.matrix * D.effect a).trace)) = 1
    rw [← map_sum,← Matrix.trace_sum,← Finset.mul_sum,D.complete,mul_one,ρ.trace_one]
    rfl

/-- Rectangular finite relabeling of any complex-valued quadrilinear probe. The new
coordinate order is (reporter labels, Bell answers), whereas the physical sample is
(Bell outputs, reporter outputs). -/
theorem four_linear_push {M N D G I J R T A B X Y : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid D] [AddCommMonoid G]
    [Module ℂ M] [Module ℂ N] [Module ℂ D] [Module ℂ G]
    [Fintype I] [Fintype J] [Fintype R] [Fintype T]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (F : M →ₗ[ℂ] N →ₗ[ℂ] D →ₗ[ℂ] G →ₗ[ℂ] ℂ)
    (m : I → M) (n : J → N) (d : R → D) (g : T → G) (fa : I → A) (fb : J → B)
    (fx : R → X) (fy : T → Y) (x : X) (y : Y) (a : A) (b : B) :
    push (fun k : (I × J) × R × T => ((fx k.2.1,fy k.2.2),(fa k.1.1,fb k.1.2)))
      (fun k => (F (m k.1.1) (n k.1.2) (d k.2.1) (g k.2.2)).re) ((x,y),(a,b)) =
    (F (∑ i ∈ Finset.univ.filter (fun i => fa i = a), m i)
       (∑ j ∈ Finset.univ.filter (fun j => fb j = b), n j)
       (∑ r ∈ Finset.univ.filter (fun r => fx r = x), d r)
       (∑ t ∈ Finset.univ.filter (fun t => fy t = y), g t)).re := by
  classical
  have expand1 (n' : N) (d' : D) (g' : G) :
      F (∑ i ∈ Finset.univ.filter (fun i => fa i = a),m i) n' d' g' =
      ∑ i ∈ Finset.univ.filter (fun i => fa i = a), F (m i) n' d' g' := by
    simp only [map_sum,LinearMap.sum_apply]
  have expand2 (p' : M) (d' : D) (g' : G) :
      F p' (∑ j ∈ Finset.univ.filter (fun j => fb j = b),n j) d' g' =
      ∑ j ∈ Finset.univ.filter (fun j => fb j = b), F p' (n j) d' g' := by
    simp only [map_sum,LinearMap.sum_apply]
  have expand3 (p' : M) (q' : N) (g' : G) :
      F p' q' (∑ r ∈ Finset.univ.filter (fun r => fx r = x),d r) g' =
      ∑ r ∈ Finset.univ.filter (fun r => fx r = x), F p' q' (d r) g' := by
    simp only [map_sum,LinearMap.sum_apply]
  rw [expand1]
  simp_rw [expand2,expand3,map_sum,Complex.re_sum]
  simp only [push,Fintype.sum_prod_type,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · apply Finset.sum_congr rfl
      intro r _
      split_ifs with hr
      · apply Finset.sum_congr rfl
        intro t _
        by_cases h : fy t = y <;> simp [hi,hj,hr,h]
      · simp [hi,hj,hr]
    · simp [hi,hj]
  · simp [hi]

end FiniteEffects

section JointMarginals
variable [Fintype I] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem bellJoint_first [DecidableEq X] (μ : X → ℝ) (ν : Y → ℝ) (hn : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    push (fun k : (X×Y)×(A×B) => k.1.1) (bellJoint μ ν P) = μ := by
  classical
  change push (Prod.fst ∘ Prod.fst) _ = _
  rw [← push_comp]
  change push _ (push Prod.fst (joint (prodLaw μ ν) _)) = μ
  rw [first_joint _ _ (fun _ => (hP _ _).2)]
  exact push_fst_prod _ _ hn

theorem bellJoint_second [DecidableEq Y] (μ : X → ℝ) (ν : Y → ℝ) (hm : IsTable μ)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    push (fun k : (X×Y)×(A×B) => k.1.2) (bellJoint μ ν P) = ν := by
  classical
  change push (Prod.snd ∘ Prod.fst) _ = _
  rw [← push_comp]
  change push _ (push Prod.fst (joint (prodLaw μ ν) _)) = ν
  rw [first_joint _ _ (fun _ => (hP _ _).2)]
  exact push_snd_prod _ _ hm

theorem joint_reporter_priors [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (p : I → ℝ) (x : I → X) (y : I → Y) (a : I → A) (b : I → B)
    (μ : X → ℝ) (ν : Y → ℝ) (hm : IsTable μ) (hn : IsTable ν)
    (Q : Behavior X Y A B) (hQ : IsBehavior Q)
    (h : push (fun i => ((x i,y i),(a i,b i))) p = bellJoint μ ν Q) :
    push x p = μ ∧ push y p = ν := by
  let f (i : I) := ((x i,y i),(a i,b i))
  constructor
  · change push ((fun k : (X×Y)×(A×B) => k.1.1) ∘ f) p = μ
    rw [← push_comp,show push f p = _ from h,bellJoint_first μ ν hn Q hQ]
  · change push ((fun k : (X×Y)×(A×B) => k.1.2) ∘ f) p = ν
    rw [← push_comp,show push f p = _ from h,bellJoint_second μ ν hm Q hQ]

/-- Once the simultaneous experiment preserves the indicated pair, both the exact
reporter prior and the sharp mismatch bound follow from the *actual* single-share
experiment. Never assumes joint observability of old and new measurements at r. -/
theorem measurable_pair_noise {D Z O : Type*} [Fintype D] [Fintype Z] [Fintype O]
    [DecidableEq O] [DecidableEq X] (R R' : O → ℝ) (hR : IsTable R)
    (C : Z → O) (p : Z → ℝ) (hp : IsTable p) (L : O → ℕ → X) (n : ℕ)
    (same : ∀ z i, i ≤ n → L (C z) i = L (C z) 0)
    (w : D → ℝ) (x x' : D → X)
    (pairs : push (fun d => (x d,x' d)) w = push (fun o => (L o 0,L o n)) R')
    (hprior : ∀ a : X, Readout.average R' (fun o => if L o n = a then 1 else 0) =
      Readout.average R (fun o => if L o n = a then 1 else 0))
    (hmis : Readout.average R' (fun o => Readout.mismatch (L o 0) (L o n)) ≤
      (n:ℝ) * Readout.average R (fun o => Readout.discord (L o) n)) :
    (∑ d, if x d = x' d then 0 else w d) ≤ (n:ℝ) * tv R (push C p) ∧
    push x' w = push (fun o => L o n) R := by
  constructor
  · rw [mismatch_to_pair,pairs]
    have he := Readout.average_pushMass R' (fun o => (L o 0,L o n))
      (fun xy => Readout.mismatch xy.1 xy.2)
    exact he.ge.trans <| hmis.trans (mul_le_mul_of_nonneg_left
      (zero_encoded_discord R hR C p hp L n same) (by positivity))
  · have H := congrArg (push Prod.snd) pairs
    simp only [push_comp,Function.comp_def] at H
    apply H.trans
    funext i
    exact (average_indicator R' (fun o => L o n) i).symm.trans
      ((hprior i).trans (average_indicator R (fun o => L o n) i))

end JointMarginals

section AppliedQuantum
variable {S : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

theorem quantum_path_guarantees {O : V → Type*} [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]
    {X D Z : Type*} [Fintype X] [DecidableEq X] [Fintype D] [Fintype Z]
    {H : Network V S} (q : QuantumModel H O) (s : S)
    (maximal : ∀ t ≠ s, ¬ H.support s ⊆ H.support t) {n : ℕ} (hn : 0<n)
    (e : Fin (n+1) ≃ H.support s) (F : ∀ w, O w → X) (c : Z → Outcomes O) (p : Z → ℝ)
    (hp : IsTable p)
    (same : ∀ z i, i ≤ n → F (Readout.pathVertex e i) (c z (Readout.pathVertex e i)) =
      F (Readout.pathVertex e 0) (c z (Readout.pathVertex e 0)))
    (w : D → ℝ) (x x' : D → X)
    (hpair : push (fun d => (x d,x' d)) w =
      push (fun o : Outcomes O =>
        (F (Readout.pathVertex e 0) (o (Readout.pathVertex e 0)),
         F (Readout.pathVertex e n) (o (Readout.pathVertex e n))))
      (Readout.readoutQuantumModel q s (Readout.pathVertex e n)).law) :
    (∑ d, if x d = x' d then 0 else w d) ≤ (n:ℝ) * tv q.law (push c p) ∧
    push x' w = push (fun o : Outcomes O => F (Readout.pathVertex e n) (o (Readout.pathVertex e n))) q.law := by
  have h := Readout.quantum_singleShare_readout q s maximal hn e F
  exact measurable_pair_noise q.law (Readout.readoutQuantumModel q s (Readout.pathVertex e n)).law
    q.law_isTable c p hp (fun (o : Outcomes O) (i : ℕ) =>
      F (Readout.pathVertex e i) (o (Readout.pathVertex e i)))
    n same w x x' hpair h.1 (h.2.1.trans h.2.2)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty X] [Nonempty Y]

/-- Generic projection of an equality of raw pair marginals through arbitrary
finite readouts. The source types in the two experiments need not coincide. -/
theorem push_pair_through {I J K L A B : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (p : I → ℝ) (q : J → ℝ) (i : I→K) (j : I→L) (u : J→K) (v : J→L)
    (f : K→A) (g : L→B) (h : push (fun z => (i z,j z)) p = push (fun z => (u z,v z)) q) :
    push (fun z => (f (i z),g (j z))) p = push (fun z => (f (u z),g (v z))) q := by
  change push (Prod.map f g ∘ (fun z => (i z,j z))) p = push (Prod.map f g ∘ (fun z => (u z,v z))) q
  rw [← push_comp,← push_comp,h]

local instance outDec (St Tt : Finset V) (u v w : V) :
    DecidableEq (Output St Tt u v w X Y A B) := Classical.decEq _

set_option maxHeartbeats 2000000 in
/-- Assemble both concrete pair readouts, a concrete four-outcome joint and a
single Bell-state law into the paper's sharp estimate. All geometric and metric
work is discharged here; the physical four-law and source-factorization are
constructed separately. -/
theorem quantum_estimate_at_paths [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (H : Network V S) (u v : V) (s t : S)
    (hus : u ∈ H.support s) (hvt : v ∈ H.support t)
    (hsmax : ∀ i ≠ s, ¬ H.support s ⊆ H.support i) (htmax : ∀ i ≠ t, ¬ H.support t ⊆ H.support i)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P)
    {n m : ℕ} (pn : 0<n) (pm : 0<m) (e : Fin (n+1) ≃ H.support s) (j : Fin (m+1) ≃ H.support t)
    (su : Readout.pathVertex e 0 = u) (sv : Readout.pathVertex j 0 = v)
    (r w : V) (hr : r ∈ H.support s) (hw : w ∈ H.support t)
    (er : Readout.pathVertex e n = r) (jw : Readout.pathVertex j m = w)
    (q : QuantumModel H (fun i => Output (H.support s) (H.support t) u v i X Y A B)) :
    let O := fun i => Output (H.support s) (H.support t) u v i X Y A B
    ∀ (L : (O u × O v) × (O r × O w) → ℝ), IsTable L →
      push Prod.fst L = push (fun o : Outcomes O => (o u,o v)) q.law →
      push (fun k : (O u × O v) × (O r × O w) => (k.1.1,k.2.1)) L =
        push (fun o : Outcomes O => (o u,o r)) (Readout.readoutQuantumModel q s r).law →
      push (fun k : (O u × O v) × (O r × O w) => (k.1.2,k.2.2)) L =
        push (fun o : Outcomes O => (o v,o w)) (Readout.readoutQuantumModel q t w).law →
      ∀ (μ' : X → ℝ) (ν' : Y → ℝ), IsTable μ' → IsTable ν' →
      ∀ Q ∈ Cq X Y A B,
      push (fun k : (O u × O v) × (O r × O w) =>
        (((k.2.1).1.1 hr,(k.2.2).1.2 hw),((k.1.1).2.1 rfl,(k.1.2).2.2 rfl))) L =
        bellJoint μ' ν' Q →
        dPi μ ν P Q ≤ ((n:ℝ)+m+3) * tv q.law (iota (H.support s) (H.support t) u v μ ν P) := by
  classical
  intro O L hL AB Ar Bw μ' ν' hm hn Q hQ hnew
  let D := (O u × O v) × (O r × O w)
  let fx (i : V) (o : O i) : X := if h : i ∈ H.support s then o.1.1 h else Classical.choice inferInstance
  let gy (i : V) (o : O i) : Y := if h : i ∈ H.support t then o.1.2 h else Classical.choice inferInstance
  let x (k : D) := fx u k.1.1
  let x' (k : D) := fx r k.2.1
  let y (k : D) := gy v k.1.2
  let y' (k : D) := gy w k.2.2
  let a (k : D) := (k.1.1).2.1 rfl
  let b (k : D) := (k.1.2).2.2 rfl
  let enc := encodeTuple (X:=X) (Y:=Y) (A:=A) (B:=B) (H.support s) (H.support t) u v
  let wP := bellJoint μ ν P
  have xt := push_pair_through L (Readout.readoutQuantumModel q s r).law _ _ _ _ (fx u) (fx r) Ar
  have yt := push_pair_through L (Readout.readoutQuantumModel q t w).law _ _ _ _ (gy v) (gy w) Bw
  have xs := quantum_path_guarantees q s hsmax pn e fx enc wP (bellJoint_table μ ν hμ hν P hP)
    (fun z i _ => by simp only [enc,fx,Readout.pathVertex_mem e i,Readout.pathVertex_mem e 0,dite_true,encodeTuple])
    L x x' (by rw [su,er]; exact xt)
  have ys := quantum_path_guarantees q t htmax pm j gy enc wP (bellJoint_table μ ν hμ hν P hP)
    (fun z i _ => by simp only [enc,gy,Readout.pathVertex_mem j i,Readout.pathVertex_mem j 0,dite_true,encodeTuple])
    L y y' (by rw [sv,jw]; exact yt)
  have hN : push (fun k => ((x' k,y' k),(a k,b k))) L = bellJoint μ' ν' Q := by
    simpa only [x',y',fx,gy,hr,hw,dite_true,a,b] using hnew
  have hBeh : IsBehavior Q := by obtain ⟨q,rfl⟩ := hQ; exact q.law_isBehavior
  have hprior := joint_reporter_priors L x' y' a b μ' ν' hm hn Q hBeh hN
  have hobs : push (fun k => ((x k,y k),(a k,b k))) L =
      push (decodeTuple (H.support s) (H.support t) u v hus hvt) q.law := by
    let tag (k : O u × O v) := ((fx u k.1,gy v k.2),(k.1.2.1 rfl,k.2.2.2 rfl))
    change push (tag ∘ Prod.fst) L = _
    have hAB : push Prod.fst L = push (fun o : Outcomes O => (o u,o v)) q.law := by
      convert AB using 1 <;> apply push_irrel
    rw [← push_comp,hAB,push_comp]
    congr 1
    funext o
    simp [tag,fx,gy,hus,hvt,decodeTuple]
  apply robust_of_joint_coupling (H.support s) (H.support t) u v r w hus hvt hr hw μ μ' ν ν'
    hμ hν hm P Q hP hBeh q.law _ n m (le_refl _) L hL.1 x x' y y' (fun k => (a k,b k)) hobs hN
  · rw [← hprior.1,xs.2,er]
    congr 1
    funext o
    exact dif_pos hr
  · rw [← hprior.2,ys.2,jw]
    congr 1
    funext o
    exact dif_pos hw
  · refine xs.1.trans_eq ?_
    exact congrArg (fun Z => (n:ℝ) * tv q.law Z) (push_irrel _ _ _ _ enc wP)
  · refine ys.1.trans_eq ?_
    exact congrArg (fun Z => (m:ℝ) * tv q.law Z) (push_irrel _ _ _ _ enc wP)

end AppliedQuantum



private theorem pushMass_irrel (i i' : Fintype I) (d d' : DecidableEq J)
    (f : I → J) (p : I → ℝ) : @push I J i d f p = @Readout.pushMass I J i' d' p f := by
  cases Subsingleton.elim i i'
  cases Subsingleton.elim d d'
  rfl

section QuantumRoot
open Readout
variable {S : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Coarsen a physical four-party readout all the way to the single Bell
behavior, with the actual source-reduced reporter probabilities. -/
theorem fourLaw_new_Bell {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (q : QuantumModel H O) (u v r w : V) (s t : S) (h : FourGeometry u v r w s t)
    (hut : u ∉ H.support t) (hvs : v ∉ H.support s)
    (aa : O u → A) (bb : O v → B) (fx : O r → X) (fy : O w → Y) :
    ∃ (μ' : X → ℝ) (ν' : Y → ℝ), IsTable μ' ∧ IsTable ν' ∧ ∃ Q ∈ Cq X Y A B,
      push (fun k : (O u × O v) × O r × O w => ((fx k.2.1,fy k.2.2),(aa k.1.1,bb k.1.2)))
        (fourLaw q u v r w s t) = bellJoint μ' ν' Q := by
  let E := coarsePOVM (q.measure u) aa
  let F := coarsePOVM (q.measure v) bb
  let D := coarsePOVM (quantumReadout q s r) fx
  let G := coarsePOVM (quantumReadout q t w) fy
  obtain ⟨Q,hQ,hprob⟩ := QuantumInverseFactor.fourProbe_fixed_Bell q u v r w s t
    h.ab h.ar h.az h.br h.bz h.st hut hvs D G E F
  refine ⟨_,_,readoutBorn_table (wireMarginal r (q.state s)) D,
    readoutBorn_table (wireMarginal w (q.state t)) G,Q,hQ,?_⟩
  funext ⟨⟨x,y⟩,a,b⟩
  exact (four_linear_push (fourProbe q u v r w s t) (q.measure u).effect (q.measure v).effect
    (quantumReadout q s r).effect (quantumReadout q t w).effect aa bb fx fy x y a b).trans
      (hprob x y a b)

variable [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 2000000 in
/-- Quantum half of Theorem 4.1, without unproved physical interfaces. The raw
network witness can have any finite source dimensions and arbitrary joint local
POVMs, the two source supports may overlap, and the reporters may coincide. -/
theorem robust_quantum_model (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P)
    (q : QuantumModel H (fun i => Output (H.support s) (H.support t) u v i X Y A B)) :
    ∃ Q ∈ Cq X Y A B, dPi μ ν P Q ≤
      ((H.support s).card + (H.support t).card + 1 : ℝ) *
      tv q.law (iota (H.support s) (H.support t) u v μ ν P) := by
  classical
  let O := fun i => Output (H.support s) (H.support t) u v i X Y A B
  have hne : u ≠ v := fun e => hvs (e ▸ hus)
  have hst : s ≠ t := fun e => hut (e ▸ hus)
  have hzS : z ≠ s := fun e => hvs (e ▸ hvz)
  have hzT : z ≠ t := fun e => hut (e ▸ huz)
  obtain ⟨a₀,ha₀,ha₁⟩ := Finset.not_subset.mp (hsmax z hzS)
  obtain ⟨b₀,hb₀,hb₁⟩ := Finset.not_subset.mp (htmax z hzT)
  have ks : 2 ≤ (H.support s).card := Finset.one_lt_card.mpr ⟨a₀,ha₀,u,hus,fun h => ha₁ (h ▸ huz)⟩
  have kt : 2 ≤ (H.support t).card := Finset.one_lt_card.mpr ⟨b₀,hb₀,v,hvt,fun h => hb₁ (h ▸ hvz)⟩
  obtain ⟨n,e,en,pn,su⟩ := exists_path_at _ u hus ks
  obtain ⟨m,j,jm,pm,sv⟩ := exists_path_at _ v hvt kt
  let r := pathVertex e n
  let w := pathVertex j m
  have hr : r ∈ H.support s := pathVertex_mem e n
  have hw : w ∈ H.support t := pathVertex_mem j m
  have geom : FourGeometry u v r w s t :=
    ⟨hne,su ▸ path_ends_ne _ e pn,fun h => hut (h.symm ▸ hw),fun h => hvs (h.symm ▸ hr),
      sv ▸ path_ends_ne _ j pm,hst⟩
  obtain ⟨μ',ν',hm,hn,Q,hQ,hnew⟩ := fourLaw_new_Bell q u v r w s t geom hut hvs
    (fun a => a.2.1 rfl) (fun b => b.2.2 rfl) (fun x => x.1.1 hr) (fun y => y.1.2 hw)
  have AB := fourLaw_marginal_AB q geom
  have Ar := fourLaw_marginal_Ar q geom
  have Bw := fourLaw_marginal_Bz q geom
  have hbound := quantum_estimate_at_paths H u v s t hus hvt hsmax htmax μ ν hμ hν P hP
    pn pm e j su sv r w hr hw rfl rfl q (fourLaw q u v r w s t) (fourLaw_isTable q geom)
    (by exact (pushMass_irrel _ _ _ _ _ _).trans (AB.trans (pushMass_irrel _ _ _ _ _ _).symm))
    (by exact (pushMass_irrel _ _ _ _ _ _).trans (Ar.trans (pushMass_irrel _ _ _ _ _ _).symm))
    (by exact (pushMass_irrel _ _ _ _ _ _).trans (Bw.trans (pushMass_irrel _ _ _ _ _ _).symm)) μ' ν' hm hn Q hQ hnew
  refine ⟨Q,hQ,?_⟩
  rw [← en,← jm]
  push_cast
  linarith

/-- Exact original set-level quantum robust root. -/
theorem robust_quantum (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P)
    (R : Outcomes (fun w => Output (H.support s) (H.support t) u v w X Y A B) → ℝ)
    (hR : R ∈ QH H _) :
    ∃ Q ∈ Cq X Y A B, dPi μ ν P Q ≤
      ((H.support s).card + (H.support t).card + 1 : ℝ) *
      tv R (iota (H.support s) (H.support t) u v μ ν P) := by
  obtain ⟨q,rfl⟩ := hR
  exact robust_quantum_model H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP q

/-- Corollary 4.2, quantum exact-image equivalence. -/
theorem iota_mem_QH_iff (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν) (mfull : ∀ x, 0<μ x)
    (nfull : ∀ y, 0<ν y) (P : Behavior X Y A B) (hP : IsBehavior P) :
    iota (H.support s) (H.support t) u v μ ν P ∈ QH H _ ↔ P ∈ Cq X Y A B := by
  constructor
  · intro h
    obtain ⟨Q,hq,hb⟩ := robust_quantum H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP _ h
    have hz : dPi μ ν P Q = 0 := le_antisymm (by simpa using hb) (tv_nonneg _ _)
    exact (dPi_eq_zero_iff μ ν mfull nfull P Q).mp hz ▸ hq
  · exact ForwardQuantum.iota_mem_QH_of_Cq H u v s t z hus hvt huz hvz μ ν hμ hν P

/-- The image of closure is exactly the closure on the encoded subspace, not
the assertion that finite-dimensional Cq is closed. -/
theorem iota_mem_closure_QH_iff (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν) (mfull : ∀ x, 0<μ x)
    (nfull : ∀ y, 0<ν y) (P : Behavior X Y A B) (hP : IsBehavior P) :
    iota (H.support s) (H.support t) u v μ ν P ∈ closure (QH H _) ↔ P ∈ Cqa X Y A B := by
  exact iota_closure_of_robust _ _ _ _ hus hvt μ ν mfull nfull P (Cq X Y A B) (QH H _) _
    (fun Q hq => ForwardQuantum.iota_mem_QH_of_Cq H u v s t z hus hvt huz hvz μ ν hμ hν Q hq)
    (fun R hr => robust_quantum H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP R hr)

/-- Finite one-dimensional Bell strategies witness nonemptiness, avoiding a
nonemptiness premise in the infimum theorem. -/
theorem quantum_bell_nonempty [Nonempty A] [Nonempty B] : (Cq X Y A B).Nonempty := by
  classical
  let a : A := Classical.choice inferInstance
  let b : B := Classical.choice inferInstance
  let M : POVM (Fin 1) A := diagonalPOVM (fun _ i => if a=i then 1 else 0)
    (fun _ => ⟨fun i => by dsimp only; split <;> norm_num,by simp⟩)
  let N : POVM (Fin 1) B := diagonalPOVM (fun _ i => if b=i then 1 else 0)
    (fun _ => ⟨fun i => by dsimp only; split <;> norm_num,by simp⟩)
  let q : BellQuantumModel X Y A B := ⟨1,1,by decide,by decide,basisDensity (0,0),
    fun _=> M,fun _=> N⟩
  exact ⟨q.law,q,rfl⟩

/-- Both inequalities of the quantum infimal-distance statement, without
attainment or compactness of the unbounded-dimension set. -/
theorem quantum_distance_bounds [Nonempty A] [Nonempty B] (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    let κ : ℝ := (H.support s).card + (H.support t).card + 1
    let enc := iota (H.support s) (H.support t) u v μ ν
    κ⁻¹ * distanceTo (dPi μ ν) P (Cq X Y A B) ≤ distanceTo tv (enc P) (QH H _) ∧
      distanceTo tv (enc P) (QH H _) ≤ distanceTo (dPi μ ν) P (Cq X Y A B) := by
  dsimp only
  apply distance_sandwich _ _ (fun p q => tv_nonneg _ _) tv_nonneg _ _ _ _ _ (by positivity)
    quantum_bell_nonempty
  · intro q hq
    exact ForwardQuantum.iota_mem_QH_of_Cq H u v s t z hus hvt huz hvz μ ν hμ hν q hq
  · intro q _
    exact iota_isometry _ _ _ _ hus hvt _ _ _ _
  · intro R hr
    obtain ⟨q,hq,h⟩ := robust_quantum H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP R hr
    exact ⟨q,hq,by rwa [tv_comm] at h⟩

/-- Equation (4.2) in full, including the factor one-half and all four original
indices. Neither a no-signalling assumption nor full support is used here. -/
theorem iota_weighted_formula (S T : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ T)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (P Q : Behavior X Y A B) :
    tv (iota S T u v μ ν P) (iota S T u v μ ν Q) =
      (∑ x, ∑ y, ∑ a, ∑ b, μ x * ν y * |P x y a b - Q x y a b|) / 2 := by
  rw [iota_isometry S T u v hu hv μ ν]
  change tv (joint (prodLaw μ ν) _) (joint (prodLaw μ ν) _) = _
  rw [weighted_tv_formula (prodLaw μ ν) (fun xy => mul_nonneg (hμ xy.1) (hν xy.2))]
  simp only [Fintype.sum_prod_type,prodLaw]

universe w
/-- The full theorem simultaneously for the two specified model classes and
both the final sharp coefficient κ and the explicitly mentioned legacy K.
For arbitrary finite conditional tables; full support is not even needed for
these *inequalities*. -/
theorem robust_bell_embedding [Nonempty A] [Nonempty B] (H : Network V S)
    (u v : V) (s t z : S) (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    let κ := ((H.support s).card + (H.support t).card + 1 : ℝ)
    let K := 4 * ((H.support s).card + (H.support t).card : ℝ) - 2
    let E := iota (H.support s) (H.support t) u v μ ν P
    (∀ R ∈ QH H _, ∃ Q ∈ Cq X Y A B,
      dPi μ ν P Q ≤ κ * tv R E ∧ dPi μ ν P Q ≤ K * tv R E) ∧
    (∀ R ∈ CH.{w} H _, ∃ Q ∈ Cloc X Y A B,
      dPi μ ν P Q ≤ κ * tv R E ∧ dPi μ ν P Q ≤ K * tv R E) := by
  dsimp only
  have sp : 1 ≤ (H.support s).card := Finset.card_pos.mpr ⟨u,hus⟩
  have tp : 1 ≤ (H.support t).card := Finset.card_pos.mpr ⟨v,hvt⟩
  have sp' : (1:ℝ) ≤ (H.support s).card := by exact_mod_cast sp
  have tp' : (1:ℝ) ≤ (H.support t).card := by exact_mod_cast tp
  have hK : ((H.support s).card + (H.support t).card + 1 : ℝ) ≤
      4 * ((H.support s).card + (H.support t).card : ℝ) - 2 := by linarith
  constructor
  · intro R hr
    obtain ⟨Q,hq,h⟩ := robust_quantum H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP R hr
    exact ⟨Q,hq,h,h.trans (mul_le_mul_of_nonneg_right hK (tv_nonneg _ _))⟩
  · intro R hr
    obtain ⟨Q,hq,h⟩ := robust_classical H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP R hr
    exact ⟨Q,hq,h,h.trans (mul_le_mul_of_nonneg_right hK (tv_nonneg _ _))⟩

end QuantumRoot

end

end BellEmbeddings.Crossing
