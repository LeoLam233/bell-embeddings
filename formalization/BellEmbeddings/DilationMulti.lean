import BellEmbeddings.Dilation

/-! # Simultaneous finite Naimark dilation and purification

One enlarged local finite-dimensional Hilbert space per party works for all
settings. This result changes no behavior entries and introduces no requirement
of commutation between measurements at different settings. It is an exact
normal-form theorem, not a perturbation theorem for almost-projections. -/
noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
namespace BellEmbeddings.DilationMulti
section Naimark
variable {I O K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K]

def gate (f : K → O) (a : O) : Matrix K K ℂ := diagonal (fun k => if f k = a then 1 else 0)

theorem gate_hermitian (f : K → O) (a : O) : (gate f a).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro k
  by_cases h : f k = a <;> simp [h]

theorem gate_mul (f : K → O) (a b : O) : gate f a * gate f b =
    if a = b then gate f a else 0 := by
  classical
  by_cases h : a = b
  · subst b; simp only [ite_true,gate,Matrix.diagonal_mul_diagonal]
    congr 1; funext k; by_cases hk : f k = a <;> simp [hk]
  · rw [ite_eq_right h]
    simp only [gate,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hj : i = j
    · subst j; by_cases hi : f i = a <;> simp_all [Ne.symm h]
    · simp [Matrix.diagonal_apply_ne _ hj]

theorem gate_sum (f : K → O) : ∑ a, gate f a = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst j; simp [gate]
  · simp [gate,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

abbrev plane (I O : Type*) := I ⊕ (O × I)

def stack (P : POVM I O) : Matrix (O × I) I ℂ := fun k j => CFC.sqrt (P.effect k.1) k.2 j

theorem sqrt_herm (E : Matrix I I ℂ) : (CFC.sqrt E).conjTranspose = CFC.sqrt E :=
  (CFC.sqrt_nonneg E).posSemidef.isHermitian

theorem sqrt_sq (P : POVM I O) (a : O) :
    (CFC.sqrt (P.effect a)).conjTranspose * CFC.sqrt (P.effect a) = P.effect a := by
  rw [sqrt_herm,CFC.sqrt_mul_sqrt_self _ (P.positive a).nonneg]

theorem stack_isometry (P : POVM I O) : (stack P).conjTranspose * stack P = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have he (a : O) : (∑ k, star (stack P (a,k) i) * stack P (a,k) j) = P.effect a i j :=
    congrArg (fun M : Matrix I I ℂ => M i j) (sqrt_sq P a)
  simp only [Matrix.conjTranspose_apply, he]
  simpa only [Matrix.sum_apply] using congrArg (fun M : Matrix I I ℂ => M i j) P.complete

theorem stack_gate (P : POVM I O) (a : O) :
    (stack P).conjTranspose * gate Prod.fst a * stack P = P.effect a := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ k : O, if k = a then (∑ l : I, star (stack P (k,l) i) * stack P (k,l) j) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = a <;> simp [gate, Matrix.mul_diagonal, Matrix.conjTranspose_apply, h]
    _ = _ := by
      rw [Fintype.sum_ite_eq']
      exact congrArg (fun M : Matrix I I ℂ => M i j) (sqrt_sq P a)

def reflect (P : POVM I O) : Matrix (plane I O) (plane I O) ℂ :=
  Matrix.fromBlocks 0 (stack P).conjTranspose (stack P) (1 - stack P * (stack P).conjTranspose)

theorem reflect_herm (P : POVM I O) : (reflect P).IsHermitian := by
  unfold Matrix.IsHermitian reflect
  simp [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_mul]

theorem reflect_square (P : POVM I O) : reflect P * reflect P = 1 := by
  let V := stack P
  have hV : V.conjTranspose * V = 1 := stack_isometry P
  have hV' : (V * V.conjTranspose) * V = V := by rw [Matrix.mul_assoc, hV,Matrix.mul_one]
  have hP : (V * V.conjTranspose) * (V * V.conjTranspose) = V * V.conjTranspose := by
    rw [← Matrix.mul_assoc,hV']
  have hl : (1 - V * V.conjTranspose) * V = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hV',sub_self]
  have hr : V.conjTranspose * (1 - V * V.conjTranspose) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hV,Matrix.one_mul,sub_self]
  have hd : V * V.conjTranspose + (1 - V * V.conjTranspose) * (1 - V * V.conjTranspose) = 1 := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hP,sub_self,sub_zero,add_sub_cancel]
  change Matrix.fromBlocks 0 V.conjTranspose V (1 - V * V.conjTranspose) *
      Matrix.fromBlocks 0 V.conjTranspose V (1 - V * V.conjTranspose) = _
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,hV,hl,hr,hd,Matrix.fromBlocks_one]

def spread (P : POVM I O) (a₀ : O) (a : O) : Matrix (plane I O) (plane I O) ℂ :=
  reflect P * gate (Sum.elim (fun _ : I => a₀) Prod.fst) a * reflect P

theorem spread_hermitian (P : POVM I O) (a₀ a : O) : (spread P a₀ a).IsHermitian := by
  unfold Matrix.IsHermitian spread
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,reflect_herm,gate_hermitian,Matrix.mul_assoc]

theorem spread_mul (P : POVM I O) (a₀ a b : O) : spread P a₀ a * spread P a₀ b =
    if a = b then spread P a₀ a else 0 := by
  let G := gate (Sum.elim (fun _ : I => a₀) (Prod.fst : O × I → O))
  change (reflect P * G a * reflect P) * (reflect P * G b * reflect P) = _
  have hr : (reflect P * G a * reflect P) * (reflect P * G b * reflect P) =
      reflect P * (G a * (reflect P * reflect P) * G b) * reflect P := by simp only [Matrix.mul_assoc]
  rw [hr,reflect_square,mul_one,gate_mul]
  by_cases h : a=b <;> simp [h,spread,G]

theorem spread_sum (P : POVM I O) (a₀ : O) : ∑ a, spread P a₀ a = 1 := by
  unfold spread
  rw [← Finset.sum_mul,← Finset.mul_sum,gate_sum,mul_one,reflect_square]

theorem block_gate (a₀ a : O) : gate (Sum.elim (fun _ : I => a₀) (Prod.fst : O × I → O)) a =
    Matrix.fromBlocks (gate (fun _ : I => a₀) a) 0 0 (gate (Prod.fst : O × I → O) a) := by
  unfold gate
  rw [Matrix.fromBlocks_diagonal]
  congr 1
  funext x; cases x <;> rfl

theorem spread_compress (P : POVM I O) (a₀ a : O) :
    (spread P a₀ a).submatrix Sum.inl Sum.inl = P.effect a := by
  unfold spread reflect
  rw [block_gate, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  exact stack_gate P a

end Naimark
section Models
variable {X Y A B I J L K : Type*} [Fintype A] [Fintype B]
    [Fintype I] [Fintype J] [Fintype L] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq K]
    [DecidableEq A] [DecidableEq B]

/-- An honest finite projective measurement, with separate clauses making
self-adjointness, idempotency, pairwise orthogonality and totality explicit. -/
structure PVM (I A : Type*) [Fintype I] [Fintype A] [DecidableEq I] where
  effect : A → Matrix I I ℂ
  hermitian : ∀ a, (effect a).IsHermitian
  idempotent : ∀ a, effect a * effect a = effect a
  orthogonal : ∀ a b, a ≠ b → effect a * effect b = 0
  complete : ∑ a, effect a = 1

def pvm (P : POVM I A) (a₀ : A) : PVM (plane I A) A where
  effect := spread P a₀
  hermitian := spread_hermitian P a₀
  idempotent a := by simp [spread_mul]
  orthogonal a b h := by rw [spread_mul,ite_eq_right h]
  complete := spread_sum P a₀

def PVM.toPOVM (M : PVM I A) : POVM I A where
  effect := M.effect
  positive a := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self (M.effect a)
    rwa [M.hermitian a, M.idempotent a] at hp
  complete := M.complete

/-- A genuine normalized vector and local PVMs, all settings on fixed spaces. -/
structure Strategy (X Y A B I J : Type*) [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] where
  coeff : Matrix I J ℂ
  normalized : ∑ i, ∑ j, Complex.normSq (coeff i j) = 1
  alice : X → PVM I A
  bob : Y → PVM J B

def Strategy.law (p : Strategy X Y A B I J) : Behavior X Y A B :=
  fun x y a b => (Dilation.pureBell p.coeff ((p.alice x).effect a) ((p.bob y).effect b)).re

def extendPOVM (L : Type*) [Fintype L] [DecidableEq L] (P : POVM I A) : POVM (L × I) A where
  effect a := tensorMatrix (1 : Matrix L L ℂ) (P.effect a)
  positive a := Matrix.PosSemidef.one.kronecker (P.positive a)
  complete := by
    ext ⟨l,i⟩ ⟨l',i'⟩
    rw [Matrix.sum_apply]
    change (∑ a, (1 : Matrix L L ℂ) l l' * P.effect a i i') = _
    rw [← Finset.mul_sum]
    have h := congrArg (fun E : Matrix I I ℂ => E i i') P.complete
    simp only [Matrix.sum_apply] at h
    rw [h]
    exact congrArg (fun E : Matrix (L × I) (L × I) ℂ => E (l,i) (l',i')) Matrix.one_kronecker_one

theorem padded {M N : Type*} [Fintype M] [Fintype N]
    (ψ : Matrix I J ℂ) (U : Matrix (I ⊕ M) (I ⊕ M) ℂ)
    (V : Matrix (J ⊕ N) (J ⊕ N) ℂ) :
    Dilation.pureBell (Matrix.fromBlocks ψ 0 0 0) U V =
      Dilation.pureBell ψ (U.submatrix Sum.inl Sum.inl) (V.submatrix Sum.inl Sum.inl) := by
  simp only [Dilation.pureBell, Dilation.pureBorn, Fintype.sum_prod_type, Fintype.sum_sum_type, tensorMatrix,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,star_zero,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,Matrix.submatrix_apply]

abbrev Aux (q : BellQuantumModel X Y A B) := Fin q.dimA × Fin q.dimB
abbrev PA (q : BellQuantumModel X Y A B) := Aux q × Fin q.dimA
abbrev LA (q : BellQuantumModel X Y A B) := plane (PA q) A
abbrev LB (q : BellQuantumModel X Y A B) := plane (Fin q.dimB) B

abbrev psi (q : BellQuantumModel X Y A B) : Matrix (PA q) (Fin q.dimB) ℂ :=
  fun p b => Dilation.stateFactor q.state (p.2,b) p.1

abbrev coeff (q : BellQuantumModel X Y A B) : Matrix (LA q) (LB q) ℂ :=
  Matrix.fromBlocks (psi q) 0 0 0

theorem compress_identity {U V : Type*} [DecidableEq U] [DecidableEq V] :
    (1 : Matrix (U ⊕ V) (U ⊕ V) ℂ).submatrix Sum.inl Sum.inl = 1 := by
  ext i j; simp [Matrix.one_apply]

theorem coeff_norm (q : BellQuantumModel X Y A B) : ∑ i, ∑ j, Complex.normSq (coeff q i j) = 1 := by
  have h : Dilation.pureBell (psi q) 1 1 = 1 := by
    have hh := Dilation.purify_bell_born (Dilation.stateFactor q.state)
      (1 : Matrix (Fin q.dimA) (Fin q.dimA) ℂ) (1 : Matrix (Fin q.dimB) (Fin q.dimB) ℂ)
    rw [Dilation.factor_recovers,show tensorMatrix (1 : Matrix (Aux q) (Aux q) ℂ) 1 = 1 from
       Matrix.one_kronecker_one,show tensorMatrix (1 : Matrix (Fin q.dimA) (Fin q.dimA) ℂ) 1 = 1
       from Matrix.one_kronecker_one,mul_one,q.state.trace_one] at hh
    exact hh
  have hh := padded (psi q) (1 : Matrix (LA q) (LA q) ℂ) (1 : Matrix (LB q) (LB q) ℂ)
  rw [compress_identity,compress_identity,h,Dilation.pureBell_one] at hh
  exact_mod_cast hh

def strategy (q : BellQuantumModel X Y A B) (a₀ : A) (b₀ : B) :
    Strategy X Y A B (LA q) (LB q) where
  coeff := coeff q
  normalized := coeff_norm q
  alice x := pvm (extendPOVM (Aux q) (q.alice x)) a₀
  bob y := pvm (q.bob y) b₀

theorem strategy_law (q : BellQuantumModel X Y A B) (a₀ : A) (b₀ : B) :
    (strategy q a₀ b₀).law = q.law := by
  funext x y a b
  change (Dilation.pureBell (Matrix.fromBlocks (psi q) 0 0 0)
      (spread (extendPOVM (Aux q) (q.alice x)) a₀ a) (spread (q.bob y) b₀ b)).re = _
  rw [padded,spread_compress,spread_compress]
  change (Dilation.pureBell (psi q) (tensorMatrix 1 ((q.alice x).effect a)) ((q.bob y).effect b)).re = _
  rw [Dilation.purify_bell_born (Dilation.stateFactor q.state),Dilation.factor_recovers]
  rfl

def PVM.reindex (M : PVM I A) (e : J ≃ I) : PVM J A where
  effect a := (M.effect a).submatrix e e
  hermitian a := (M.hermitian a).submatrix e
  idempotent a := by rw [Matrix.submatrix_mul_equiv,M.idempotent]
  orthogonal a b h := by rw [Matrix.submatrix_mul_equiv,M.orthogonal a b h]; rfl
  complete := (Routing.reindexPOVM M.toPOVM e).complete

def Strategy.reindex (p : Strategy X Y A B I J) (e : K ≃ I) (f : L ≃ J) :
    Strategy X Y A B K L where
  coeff := p.coeff.submatrix e f
  normalized := by
    simp only [Matrix.submatrix_apply]
    simp_rw [fun i : K => f.sum_comp (fun j => Complex.normSq (p.coeff (e i) j))]
    rw [e.sum_comp (fun i => ∑ j, Complex.normSq (p.coeff i j)), p.normalized]
  alice x := (p.alice x).reindex e
  bob y := (p.bob y).reindex f

theorem Strategy.reindex_law (p : Strategy X Y A B I J) (e : K ≃ I) (f : L ≃ J) :
    (p.reindex e f).law = p.law := by
  funext x y a b
  change (Dilation.pureBell (p.coeff.submatrix e f) (((p.alice x).effect a).submatrix e e)
      (((p.bob y).effect b).submatrix f f)).re = _
  change _ = (Dilation.pureBell p.coeff _ _).re
  rw [Dilation.pureBell_entries,Dilation.pureBell_entries]
  congr 1
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv f
  intro j
  apply Fintype.sum_equiv e
  intro k
  apply Fintype.sum_equiv f
  intro l
  rfl

/-- A finite pure strategy with complete projective measurements, on common
spaces across all settings, preserving every joint probability of the raw model.
No bound is assumed on the original (or the output) dimensions. -/
theorem exists_fin_pure_pvm [Nonempty A] [Nonempty B] (q : BellQuantumModel X Y A B) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ p : Strategy X Y A B (Fin m) (Fin n), p.law = q.law := by
  letI : NeZero q.dimA := ⟨q.dimA_pos.ne'⟩
  letI : NeZero q.dimB := ⟨q.dimB_pos.ne'⟩
  let p := strategy q (Classical.choice ‹Nonempty A›) (Classical.choice ‹Nonempty B›)
  exact ⟨_,_,Fintype.card_pos (α := LA q),Fintype.card_pos (α := LB q),
    p.reindex (Fintype.equivFin _).symm (Fintype.equivFin _).symm,
    (p.reindex_law _ _).trans (strategy_law ..)⟩

/-- In the converse direction the concrete rank-one matrix is reconstructed.
Thus the normal form is not merely a restriction of a proposed external
definition of the quantum behaviors. -/
def pureDensity (p : Strategy X Y A B I J) : DensityMatrix (I × J) :=
  let C : Matrix (I × J) Unit ℂ := fun ij _ => p.coeff ij.1 ij.2
  { matrix := C * C.conjTranspose
    positive := Matrix.posSemidef_self_mul_conjTranspose _
    trace_one := by
      have h := Dilation.trace_factor_born C (1 : Matrix (I × J) (I × J) ℂ)
      rw [Matrix.mul_one, Fintype.sum_unique, Dilation.pureBorn_one] at h
      rw [h, Fintype.sum_prod_type]
      change (↑(∑ i, ∑ j, Complex.normSq (p.coeff i j)) : ℂ) = 1
      rw [p.normalized,Complex.ofReal_one] }

theorem Strategy.law_mem_Cq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : Strategy X Y A B (Fin m) (Fin n)) : p.law ∈ Cq X Y A B := by
  let q : BellQuantumModel X Y A B := {
    dimA := m, dimB := n, dimA_pos := hm, dimB_pos := hn, state := pureDensity p
    alice x := (p.alice x).toPOVM, bob y := (p.bob y).toPOVM }
  refine ⟨q, ?_⟩
  funext x y a b
  let C : Matrix (Fin m × Fin n) Unit ℂ := fun ij _ => p.coeff ij.1 ij.2
  change (((C * C.conjTranspose) * tensorMatrix ((p.alice x).effect a) ((p.bob y).effect b)).trace).re = _
  rw [Dilation.trace_factor_born, Fintype.sum_unique]
  rfl

def ProjectiveSet (X Y A B : Type*) [Fintype A] [Fintype B] : Set (Behavior X Y A B) :=
  {P | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ p : Strategy X Y A B (Fin m) (Fin n), p.law = P}

theorem Cq_eq_projective [Nonempty A] [Nonempty B] : Cq X Y A B = ProjectiveSet X Y A B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    exact exists_fin_pure_pvm q
  · rintro _ ⟨m,n,hm,hn,p,rfl⟩
    exact p.law_mem_Cq hm hn

/-- Thus the exact closure used by FMS can be computed from pure PVM laws,
without claiming a single finite dimension for the whole limit. -/
theorem Cqa_eq_closure_projective [Nonempty A] [Nonempty B] :
    Cqa X Y A B = closure (ProjectiveSet X Y A B) := by
  unfold Cqa
  rw [Cq_eq_projective (X := X) (Y := Y) (A := A) (B := B)]

theorem mem_Cqa_iff_projective_limit [Fintype X] [Fintype Y] [Nonempty A] [Nonempty B]
    (P : Behavior X Y A B) : P ∈ Cqa X Y A B ↔
    ∃ f : ℕ → Behavior X Y A B, (∀ j, f j ∈ ProjectiveSet X Y A B) ∧
      Filter.Tendsto f Filter.atTop (nhds P) := by
  rw [Cqa_eq_closure_projective]
  exact mem_closure_iff_seq_limit
end Models
end BellEmbeddings.DilationMulti
