import BellEmbeddings.Readout

/-! # Simultaneous independent one-share quantum readouts

The two reporters may be one party: the sites are distinct incidence wires of
different sources. We never combine the two original measurements at that party.
-/
noncomputable section
namespace BellEmbeddings.Readout
open Matrix
open scoped BigOperators Kronecker ComplexOrder

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

abbrev PM (q : QuantumModel H O) (a : V) := Matrix (PartyBasis q.dim a) (PartyBasis q.dim a) ℂ
abbrev WM (q : QuantumModel H O) (r : V) (s : S) := Matrix (Fin (q.dim s r)) (Fin (q.dim s r)) ℂ

/-- Put a single test on one incidence wire, not on the other inputs at that party. -/
def gridWire (q : QuantumModel H O) (r : V) (s : S) (D : WM q r s) (h : S) (w : V) : WM q w h :=
  wireAt (X := fun v => Fin (q.dim h v)) r (wireAt (X := fun t => Fin (q.dim t r)) s D h) w

@[simp] theorem gridWire_self (q : QuantumModel H O) (r : V) (s : S) (D : WM q r s) :
    gridWire q r s D s r = D := by simp [gridWire]

theorem gridWire_inactive (q : QuantumModel H O) (r : V) (s : S) (D : WM q r s) (h : S) (w : V)
    (hn : ¬(w = r ∧ h = s)) : gridWire q r s D h w = 1 := by
  by_cases hw : w = r
  · subst w
    have ht : h ≠ s := fun hs => hn ⟨rfl,hs⟩
    simp [gridWire,wireAt_other s h ht]
  · exact wireAt_other _ _ hw _

@[simp] theorem gridWire_one (q : QuantumModel H O) (r : V) (s h : S) (w : V) :
    gridWire q r s 1 h w = 1 := by simp [gridWire,wireAt_one]

def fourLocal (q : QuantumModel H O) (a b r z : V) (s t : S) (A : PM q a) (B : PM q b)
    (D : WM q r s) (G : WM q z t) (w : V) : PM q w :=
  Function.update (Function.update (fun v =>
    piTensor (fun h => gridWire q r s D h v * gridWire q z t G h v)) b B) a A w

@[simp] theorem fourLocal_a (q : QuantumModel H O) (a b r z : V) (s t : S) (A : PM q a) (B : PM q b)
    (D : WM q r s) (G : WM q z t) :
    fourLocal q a b r z s t A B D G a = A := by simp [fourLocal]

theorem fourLocal_b (q : QuantumModel H O) (a b r z : V) (s t : S) (hab : a ≠ b)
    (A : PM q a) (B : PM q b) (D : WM q r s) (G : WM q z t) :
    fourLocal q a b r z s t A B D G b = B := by simp [fourLocal,Function.update_of_ne hab.symm]

theorem fourLocal_other (q : QuantumModel H O) (a b r z w : V) (s t : S) (ha : w ≠ a) (hb : w ≠ b)
    (A : PM q a) (B : PM q b) (D : WM q r s) (G : WM q z t) :
    fourLocal q a b r z s t A B D G w = piTensor (fun h => gridWire q r s D h w * gridWire q z t G h w) := by
  simp [fourLocal,Function.update_of_ne ha,Function.update_of_ne hb]

def holesFactor (q : QuantumModel H O) (r z : V) (s t : S) (h : S) (w : V) (i j : GlobalBasis q.dim) : ℂ :=
  if (w = r ∧ h = s) ∨ (w = z ∧ h = t) then 1 else (1 : WM q w h) (j h w) (i h w)

/-- Four independent complex-linear slots. The Bell slots may themselves act
on arbitrarily entangled multi-input measurements. -/
def fourProbe (q : QuantumModel H O) (a b r z : V) (s t : S) :
    PM q a →ₗ[ℂ] PM q b →ₗ[ℂ] WM q r s →ₗ[ℂ] WM q z t →ₗ[ℂ] ℂ :=
  ∑ i : GlobalBasis q.dim, ∑ j : GlobalBasis q.dim,
    (q.stateMatrix i j * ∏ w ∈ (Finset.univ.erase a).erase b, ∏ h, holesFactor q r z s t h w i j) •
    (entryLinear (fun h => j h a) (fun h => i h a)).smulRight
      ((entryLinear (fun h => j h b) (fun h => i h b)).smulRight
        ((entryLinear (j s r) (i s r)).smulRight (entryLinear (j t z) (i t z))))

theorem gridWire_entry (q : QuantumModel H O) (r z : V) (s t : S) (hst : s ≠ t)
    (D : WM q r s) (G : WM q z t) (h : S) (w : V) (i j : GlobalBasis q.dim) :
    (gridWire q r s D h w * gridWire q z t G h w) (j h w) (i h w) =
      (if w = r ∧ h = s then D (j s r) (i s r) else 1) *
      (if w = z ∧ h = t then G (j t z) (i t z) else 1) * holesFactor q r z s t h w i j := by
  by_cases h₁ : w = r ∧ h = s
  · obtain ⟨rfl,rfl⟩ := h₁
    have h₂ : ¬(w = z ∧ h = t) := fun h => hst h.2
    simp [gridWire_inactive q z t G h w h₂, h₂, holesFactor]
  by_cases h₂ : w = z ∧ h = t
  · obtain ⟨rfl,rfl⟩ := h₂
    simp [gridWire_inactive q r s D h w h₁, h₁, holesFactor]
  simp [gridWire_inactive q r s D h w h₁,gridWire_inactive q z t G h w h₂,h₁,h₂,holesFactor]

theorem gridWire_at_party_entry (q : QuantumModel H O) (r z : V) (s t : S) (hst : s ≠ t)
    (D : WM q r s) (G : WM q z t) (w : V) (i j : GlobalBasis q.dim) :
    piTensor (fun h => gridWire q r s D h w * gridWire q z t G h w)
      (fun h => j h w) (fun h => i h w) =
      (if w = r then D (j s r) (i s r) else 1) *
      (if w = z then G (j t z) (i t z) else 1) * ∏ h, holesFactor q r z s t h w i j := by
  simp only [piTensor,gridWire_entry q r z s t hst,Finset.prod_mul_distrib]
  have gated (p : Prop) [Decidable p] (k : S) (x : ℂ) :
      (∏ h : S, if p ∧ h = k then x else 1) = if p then x else 1 := by
    by_cases hp : p <;> simp [hp]
  rw [gated,gated]

theorem fourProbe_trace (q : QuantumModel H O) (a b r z : V) (s t : S)
    (hab : a ≠ b) (har : a ≠ r) (haz : a ≠ z) (hbr : b ≠ r) (hbz : b ≠ z) (hst : s ≠ t)
    (A : PM q a) (B : PM q b) (D : WM q r s) (G : WM q z t) :
    fourProbe q a b r z s t A B D G =
      (q.stateMatrix * incidEffect q.dim (fourLocal q a b r z s t A B D G)).trace := by
  simp only [fourProbe, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,incidEffect]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [pairProduct a b hab (fun w => (fourLocal q a b r z s t A B D G w) (fun h => j h w) (fun h => i h w)),
    fourLocal_a, fourLocal_b _ _ _ _ _ _ _ hab]
  let W := (Finset.univ.erase a).erase b
  have hr : r ∈ W := by simp [W,har.symm,hbr.symm]
  have hz : z ∈ W := by simp [W,haz.symm,hbz.symm]
  have he : (∏ w ∈ W,(fourLocal q a b r z s t A B D G w) (fun h => j h w) (fun h => i h w)) =
      D (j s r) (i s r) * G (j t z) (i t z) * ∏ w ∈ W, ∏ h, holesFactor q r z s t h w i j := by
    have each (w : V) (hw : w ∈ W) :
        (fourLocal q a b r z s t A B D G w) (fun h => j h w) (fun h => i h w) =
        (if w = r then D (j s r) (i s r) else 1) * (if w = z then G (j t z) (i t z) else 1) *
          ∏ h, holesFactor q r z s t h w i j := by
      rw [fourLocal_other _ _ _ _ _ _ _ _ (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1]
      exact gridWire_at_party_entry q r z s t hst D G w i j
    rw [Finset.prod_congr rfl each, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq',hr,hz]
  rw [he]
  change (_ * _) * (A _ _ * (B _ _ * (D _ _ * G _ _))) = _ * (A _ _ * B _ _ * (D _ _ * G _ _ * _))
  ring

/-- Tensor product test expansion per independent source. In particular it
remains valid when the two reporters are the same party. -/
theorem fourProbe_product_test (q : QuantumModel H O) (a b r z : V) (s t : S)
    (hab : a ≠ b) (har : a ≠ r) (haz : a ≠ z) (hbr : b ≠ r) (hbz : b ≠ z) (hst : s ≠ t)
    (U : ∀ h, WM q a h) (V' : ∀ h, WM q b h) (D : WM q r s) (G : WM q z t) :
    fourProbe q a b r z s t (piTensor U) (piTensor V') D G =
      ∏ h, ((q.state h).matrix * piTensor (fun w =>
        (wireAt (X := fun v => Fin (q.dim h v)) a (U h) w * wireAt (X := fun v => Fin (q.dim h v)) b (V' h) w) *
        (gridWire q r s D h w * gridWire q z t G h w))).trace := by
  rw [fourProbe_trace _ _ _ _ _ _ _ hab har haz hbr hbz hst, ← network_product_test q]
  have he (w : V) : fourLocal q a b r z s t (piTensor U) (piTensor V') D G w =
      piTensor (fun h => (wireAt (X := fun v => Fin (q.dim h v)) a (U h) w * wireAt (X := fun v => Fin (q.dim h v)) b (V' h) w) *
        (gridWire q r s D h w * gridWire q z t G h w)) := by
    by_cases ha : w = a
    · subst w
      simp [wireAt_other b a hab,gridWire_inactive q r s D _ a (fun e => har e.1),
        gridWire_inactive q z t G _ a (fun e => haz e.1)]
    by_cases hb : w = b
    · subst w
      simp [fourLocal_b _ _ _ _ _ _ _ hab, wireAt_other a b hab.symm,
        gridWire_inactive q r s D _ b (fun e => hbr e.1),
        gridWire_inactive q z t G _ b (fun e => hbz e.1)]
    simp [fourLocal_other _ _ _ _ _ _ _ _ ha hb,wireAt_other a w ha,wireAt_other b w hb]
  rw [funext he]

/-- No assumption separates the reporters r,z. Their sources, not necessarily their parties, differ. -/
structure FourGeometry (a b r z : V) (s t : S) : Prop where
  ab : a ≠ b
  ar : a ≠ r
  az : a ≠ z
  br : b ≠ r
  bz : b ≠ z
  st : s ≠ t

theorem piTensor_positive {W : Type*} [Fintype W] {X : W → Type*}
    (F : ∀ w, Matrix (X w) (X w) ℂ) (hF : ∀ w, (F w).PosSemidef) : (piTensor F).PosSemidef :=
  posSemidef_entryProd Finset.univ (fun w => (F w).submatrix (fun i : ∀ w,X w => i w) (fun i : ∀ w,X w => i w))
    (fun w => (hF w).submatrix _)

theorem gridWire_positive (q : QuantumModel H O) (r : V) (s : S) (D : WM q r s)
    (hD : D.PosSemidef) (h : S) (w : V) : (gridWire q r s D h w).PosSemidef := by
  by_cases h' : w = r ∧ h = s
  · obtain ⟨rfl,rfl⟩ := h'; simpa using hD
  · rw [gridWire_inactive _ _ _ _ _ _ h']; exact .one

theorem fourProbe_nonneg (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t)
    (A : PM q a) (B : PM q b) (D : WM q r s) (G : WM q z t)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hD : D.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ (fourProbe q a b r z s t A B D G).re := by
  rw [fourProbe_trace _ _ _ _ _ _ _ h.ab h.ar h.az h.br h.bz h.st]
  have hloc (w : V) : (fourLocal q a b r z s t A B D G w).PosSemidef := by
    by_cases ha : w = a
    · subst w; simpa using hA
    by_cases hb : w = b
    · subst w; simpa [fourLocal_b _ _ _ _ _ _ _ h.ab] using hB
    rw [fourLocal_other _ _ _ _ _ _ _ _ ha hb]
    apply piTensor_positive
    intro k
    by_cases hs : k = s
    · subst k
      rw [gridWire_inactive q z t G s w (fun e => h.st e.2),mul_one]
      exact gridWire_positive _ _ _ _ hD _ _
    · rw [gridWire_inactive q r s D k w (fun e => hs e.2),one_mul]
      exact gridWire_positive _ _ _ _ hG _ _
  apply (Complex.le_def.mp (trace_mul_psd_nonneg q.stateMatrix_positive ?_)).1
  exact posSemidef_entryProd Finset.univ (fun w => (fourLocal q a b r z s t A B D G w).submatrix
    (fun i : GlobalBasis q.dim => fun k => i k w) (fun i : GlobalBasis q.dim => fun k => i k w))
    (fun w => (hloc w).submatrix _)

theorem fourProbe_AB (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t)
    (A : PM q a) (B : PM q b) :
    fourProbe q a b r z s t A B 1 1 = pairBorn q a b A B := by
  rw [fourProbe_trace _ _ _ _ _ _ _ h.ab h.ar h.az h.br h.bz h.st,pairBorn_trace q a b h.ab]
  have he (w : V) : fourLocal q a b r z s t A B 1 1 w = wireAt a A w * wireAt b B w := by
    by_cases ha : w = a
    · subst w; simp [wireAt_other b a h.ab]
    by_cases hb : w = b
    · subst w; simp [fourLocal_b _ _ _ _ _ _ _ h.ab, wireAt_other a b h.ab.symm]
    simp [fourLocal_other _ _ _ _ _ _ _ _ ha hb,wireAt_other a w ha,wireAt_other b w hb,piTensor_one]
  rw [funext he]

theorem fourProbe_Ar (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t)
    (A : PM q a) (D : WM q r s) :
    fourProbe q a b r z s t A 1 D 1 = pairBorn q a r A (piTensor (wireAt s D)) := by
  rw [fourProbe_trace _ _ _ _ _ _ _ h.ab h.ar h.az h.br h.bz h.st,pairBorn_trace q a r h.ar]
  have he (w : V) : fourLocal q a b r z s t A 1 D 1 w = wireAt a A w * wireAt r (piTensor (wireAt s D)) w := by
    by_cases ha : w = a
    · subst w; simp [wireAt_other r a h.ar]
    by_cases hb : w = b
    · subst w; simp [fourLocal_b _ _ _ _ _ _ _ h.ab, wireAt_other a b h.ab.symm,wireAt_other r b h.br]
    simp only [fourLocal_other _ _ _ _ _ _ _ _ ha hb,gridWire_one, mul_one,wireAt_other a w ha,one_mul]
    exact wireAt_piTensor_site q r _ w
  rw [funext he]

theorem fourProbe_Bz (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t)
    (B : PM q b) (G : WM q z t) :
    fourProbe q a b r z s t 1 B 1 G = pairBorn q b z B (piTensor (wireAt t G)) := by
  rw [fourProbe_trace _ _ _ _ _ _ _ h.ab h.ar h.az h.br h.bz h.st,pairBorn_trace q b z h.bz]
  have he (w : V) : fourLocal q a b r z s t 1 B 1 G w = wireAt b B w * wireAt z (piTensor (wireAt t G)) w := by
    by_cases ha : w = a
    · subst w; simp [wireAt_other b a h.ab,wireAt_other z a h.az]
    by_cases hb : w = b
    · subst w; simp [fourLocal_b _ _ _ _ _ _ _ h.ab,wireAt_other z b h.bz]
    simp only [fourLocal_other _ _ _ _ _ _ _ _ ha hb,gridWire_one, one_mul,wireAt_other b w hb]
    exact wireAt_piTensor_site q z _ w
  rw [funext he]

theorem incidEffect_one (dim : S → V → ℕ) : incidEffect dim (fun w => 1) = 1 := by
  ext i j
  simp only [incidEffect,Matrix.one_apply,Fintype.prod_boole,funext_iff]
  congr 1
  exact propext forall_comm

theorem pairBorn_one (q : QuantumModel H O) {a b : V} (h : a ≠ b) : pairBorn q a b 1 1 = 1 := by
  rw [pairBorn_trace q a b h]
  simp only [wireAt_one,one_mul,incidEffect_one,mul_one,q.trace_stateMatrix]

/-- Raw outcome table, including *two* independent single-share readings if r=z. -/
def fourLaw (q : QuantumModel H O) (a b r z : V) (s t : S) : (O a × O b) × (O r × O z) → ℝ :=
  fun p => (fourProbe q a b r z s t ((q.measure a).effect p.1.1) ((q.measure b).effect p.1.2)
    ((quantumReadout q s r).effect p.2.1) ((quantumReadout q t z).effect p.2.2)).re

theorem fourLaw_sum_AB (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t)
    (i : O a) (j : O b) :
    (∑ x : O r, ∑ y : O z, fourLaw q a b r z s t ((i,j),(x,y))) =
      (pairBorn q a b ((q.measure a).effect i) ((q.measure b).effect j)).re := by
  rw [← fourProbe_AB q h, ← (quantumReadout q s r).complete, ← (quantumReadout q t z).complete]
  simp only [fourLaw,map_sum,LinearMap.sum_apply,Complex.re_sum]
  first | rfl | exact Finset.sum_comm

theorem fourLaw_sum_Ar (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t)
    (i : O a) (x : O r) :
    (∑ j : O b, ∑ y : O z, fourLaw q a b r z s t ((i,j),(x,y))) =
      (pairBorn q a r ((q.measure a).effect i) (piTensor (wireAt s ((quantumReadout q s r).effect x)))).re := by
  rw [← fourProbe_Ar q h, ← (q.measure b).complete, ← (quantumReadout q t z).complete]
  simp only [fourLaw,map_sum,LinearMap.sum_apply,Complex.re_sum]
  first | rfl | exact Finset.sum_comm

theorem fourLaw_sum_Bz (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t)
    (j : O b) (y : O z) :
    (∑ i : O a, ∑ x : O r, fourLaw q a b r z s t ((i,j),(x,y))) =
      (pairBorn q b z ((q.measure b).effect j) (piTensor (wireAt t ((quantumReadout q t z).effect y)))).re := by
  rw [← fourProbe_Bz q h, ← (q.measure a).complete, ← (quantumReadout q s r).complete]
  simp only [fourLaw,map_sum,LinearMap.sum_apply,Complex.re_sum]
  first | rfl | exact Finset.sum_comm

theorem fourLaw_isTable (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t) :
    IsTable (fourLaw q a b r z s t) := by
  constructor
  · rintro ⟨⟨i,j⟩,⟨x,y⟩⟩
    exact fourProbe_nonneg q h _ _ _ _ ((q.measure a).positive i) ((q.measure b).positive j)
      ((quantumReadout q s r).positive x) ((quantumReadout q t z).positive y)
  · simp only [Fintype.sum_prod_type,fourLaw_sum_AB q h]
    have he := congrArg Complex.re (pairBorn_one q h.ab)
    rw [← (q.measure a).complete, ← (q.measure b).complete] at he
    rw [Finset.sum_comm]
    simpa only [map_sum,LinearMap.sum_apply,Complex.re_sum,Complex.one_re] using he


section MarginalIdentification
variable [∀ v, DecidableEq (O v)]

/-- Pointwise identification of the true raw two-coordinate marginal. No
assumption that the two raw output types are equal is made. -/
theorem pairBorn_pushMass (q : QuantumModel H O) (u r : V) (hne : u ≠ r) (a : O u) (b : O r) :
    pushMass q.law (fun o => (o u,o r)) (a,b) =
      (pairBorn q u r ((q.measure u).effect a) ((q.measure r).effect b)).re := by
  classical
  let F : ∀ v, Finset (O v) :=
    Function.update (Function.update (fun v => (Finset.univ : Finset (O v))) r {b}) u {a}
  have hU : F u = {a} := by simp [F]
  have hR : F r = {b} := by simp [F,Function.update_of_ne hne.symm]
  have hF (v : V) (hu : v ≠ u) (hr : v ≠ r) : F v = Finset.univ := by
    simp [F,Function.update_of_ne hu,Function.update_of_ne hr]
  have he : Fintype.piFinset F = Finset.univ.filter (fun o : Outcomes O => (o u,o r) = (a,b)) := by
    ext o
    simp only [Fintype.mem_piFinset,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq]
    constructor
    · intro h; exact ⟨by simpa [hU] using h u, by simpa [hR] using h r⟩
    · rintro ⟨hu,hr⟩ v
      by_cases hv : v = u
      · subst v; simpa [hU] using hu
      by_cases hv' : v = r
      · subst v; simpa [hR] using hr
      simp [hF v hv hv']
  have hc := pair_quantum_rectangle q u r hne F hF
  rw [he,Finset.sum_filter,hU,hR] at hc
  simpa only [Finset.sum_singleton,pushMass] using hc

theorem four_push_AB {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] (f : (A × B) × (C × D) → ℝ) (a : A) (b : B) :
    pushMass f Prod.fst (a,b) = ∑ c : C, ∑ d : D, f ((a,b),(c,d)) := by
  classical
  simp [pushMass,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel]

theorem four_push_Ar {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C] (f : (A × B) × (C × D) → ℝ) (a : A) (c : C) :
    pushMass f (fun o => (o.1.1,o.2.1)) (a,c) = ∑ b : B, ∑ d : D, f ((a,b),(c,d)) := by
  classical
  simp [pushMass,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single c] <;> simp_all
  · intro x _ hx; simp [hx]
  · simp

theorem four_push_Bz {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq B] [DecidableEq D] (f : (A × B) × (C × D) → ℝ) (b : B) (d : D) :
    pushMass f (fun o => (o.1.2,o.2.2)) (b,d) = ∑ a : A, ∑ c : C, f ((a,b),(c,d)) := by
  classical
  simp [pushMass,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel]

/-- The physical lifted POVM in the original network is identity on every
reporter input except the designated single share. -/
theorem readout_effect_wire (q : QuantumModel H O) (s : S) (r : V) (x : O r) :
    ((readoutQuantumModel q s r).measure r).effect x =
      piTensor (wireAt s ((quantumReadout q s r).effect x)) := by
  simp only [readoutQuantumModel,Function.update_self,liftPOVM,Routing.reindexPOVM]
  exact (piTensor_wireAt (X := fun t => Fin (q.dim t r)) s ((quantumReadout q s r).effect x)).symm

/-- These are exact equalities of pushforward tables, not estimates on a
chosen observable. Thus arbitrary finite relabelings and answer tests are available. -/
theorem fourLaw_marginal_AB (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t) :
    pushMass (fourLaw q a b r z s t) Prod.fst = pushMass q.law (fun o => (o a,o b)) := by
  funext ⟨i,j⟩; rw [four_push_AB,fourLaw_sum_AB q h,pairBorn_pushMass q _ _ h.ab]

theorem fourLaw_marginal_Ar (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t) :
    pushMass (fourLaw q a b r z s t) (fun p => (p.1.1,p.2.1)) =
      pushMass (readoutQuantumModel q s r).law (fun o => (o a,o r)) := by
  funext ⟨i,x⟩
  rw [four_push_Ar,fourLaw_sum_Ar q h,pairBorn_pushMass _ a r h.ar,readout_effect_wire]
  have ha : (readoutQuantumModel q s r).measure a = q.measure a := Function.update_of_ne h.ar ..
  rw [ha]; rfl

theorem fourLaw_marginal_Bz (q : QuantumModel H O) {a b r z : V} {s t : S} (h : FourGeometry a b r z s t) :
    pushMass (fourLaw q a b r z s t) (fun p => (p.1.2,p.2.2)) =
      pushMass (readoutQuantumModel q t z).law (fun o => (o b,o z)) := by
  funext ⟨j,y⟩
  rw [four_push_Bz,fourLaw_sum_Bz q h,pairBorn_pushMass _ b z h.bz,readout_effect_wire]
  have hb : (readoutQuantumModel q t z).measure b = q.measure b := Function.update_of_ne h.bz ..
  rw [hb]; rfl

end MarginalIdentification



end BellEmbeddings.Readout
