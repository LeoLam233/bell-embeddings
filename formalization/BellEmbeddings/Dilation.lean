import BellEmbeddings.Model
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Common-space finite binary POVM dilation, including arbitrary mixed inputs. -/

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators
namespace BellEmbeddings.Dilation
section BinaryEffect
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev isometry (M : POVM I Bool) : Matrix (I ⊕ I) I ℂ :=
  Matrix.fromRows (CFC.sqrt (M.effect true)) (CFC.sqrt (M.effect false))

private theorem sqrt_self_adjoint (E : Matrix I I ℂ) : (CFC.sqrt E).conjTranspose = CFC.sqrt E :=
  (CFC.sqrt_nonneg E).posSemidef.isHermitian

theorem isometry_isometry (M : POVM I Bool) : (isometry M).conjTranspose * isometry M = 1 := by
  unfold isometry
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    sqrt_self_adjoint, sqrt_self_adjoint, CFC.sqrt_mul_sqrt_self _ ((M.positive _).nonneg),
    CFC.sqrt_mul_sqrt_self _ ((M.positive _).nonneg)]
  simpa [add_comm] using M.complete

def dilate (M : POVM I Bool) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  isometry M * (isometry M).conjTranspose

theorem dilate_hermitian (M : POVM I Bool) : (dilate M).IsHermitian :=
  (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian

theorem dilate_idempotent (M : POVM I Bool) : dilate M * dilate M = dilate M := by
  unfold dilate
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (isometry M) _ (isometry M), isometry_isometry, Matrix.mul_one]

theorem dilate_compression (M : POVM I Bool) : (dilate M).submatrix Sum.inl Sum.inl = M.effect true := by
  unfold dilate isometry
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromRows_mul_fromCols,
    sqrt_self_adjoint, sqrt_self_adjoint, CFC.sqrt_mul_sqrt_self _ ((M.positive _).nonneg)]
  rfl

theorem complement_compression (M : POVM I Bool) :
    ((1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) - dilate M).submatrix Sum.inl Sum.inl = M.effect false := by
  have hy : M.effect false + M.effect true = 1 := by simpa [add_comm] using M.complete
  change (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).submatrix Sum.inl Sum.inl - (dilate M).submatrix Sum.inl Sum.inl = _
  rw [dilate_compression]
  have hI : (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ).submatrix Sum.inl Sum.inl = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Sum.inl.injEq]
  rw [hI, ← hy, add_sub_cancel_right]
end BinaryEffect

section Pure
variable {K L I J : Type*} [Fintype K] [Fintype L] [Fintype I] [Fintype J]
variable [DecidableEq K] [DecidableEq L] [DecidableEq I] [DecidableEq J]

def pureBorn (φ : K → ℂ) (E : Matrix K K ℂ) : ℂ :=
  ∑ i, ∑ j, star (φ i) * E i j * φ j

def pureBell (ψ : Matrix I J ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ) : ℂ :=
  pureBorn (fun p : I × J => ψ p.1 p.2) (tensorMatrix A B)

theorem trace_factor_born (R : Matrix K L ℂ) (E : Matrix K K ℂ) :
    ((R * R.conjTranspose) * E).trace = ∑ l, pureBorn (fun x => R x l) E := by
  rw [← Matrix.trace_mul_cycle R.conjTranspose E R]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, pureBorn]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]

theorem purify_born (R : Matrix K L ℂ) (E : Matrix K K ℂ) :
    pureBorn (fun p : L × K => R p.2 p.1) (tensorMatrix (1 : Matrix L L ℂ) E) =
      ((R * R.conjTranspose) * E).trace := by
  rw [trace_factor_born]
  unfold pureBorn
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single l]
  · simp [tensorMatrix]
  · intro l' hne
    simp [tensorMatrix, Matrix.one_apply_ne' hne]

theorem purify_bell_born (R : Matrix (I × J) L ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    pureBell (fun p b => R (p.2,b) p.1 : Matrix (L × I) J ℂ)
      (tensorMatrix (1 : Matrix L L ℂ) A) B =
      ((R * R.conjTranspose) * tensorMatrix A B).trace := by
  rw [← purify_born]
  let e : ((L × I) × J) ≃ L × (I × J) := Equiv.prodAssoc _ _ _
  unfold pureBell pureBorn
  apply Fintype.sum_equiv e
  intro x
  apply Fintype.sum_equiv e
  intro y
  rcases x with ⟨⟨l,i⟩,j⟩
  rcases y with ⟨⟨l',i'⟩,j'⟩
  change star (R (i,j) l) * (((1 : Matrix L L ℂ) l l' * A i i') * B j j') * R (i',j') l' =
    star (R (i,j) l) * ((1 : Matrix L L ℂ) l l' * (A i i' * B j j')) * R (i',j') l'
  rw [mul_assoc ((1 : Matrix L L ℂ) l l')]

theorem pureBorn_one (φ : K → ℂ) :
    pureBorn φ 1 = (↑(∑ i, Complex.normSq (φ i)) : ℂ) := by
  unfold pureBorn
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · simp [Complex.normSq_eq_conj_mul_self]
  · intro j hne; simp [Matrix.one_apply_ne' hne]

theorem pureBell_one (ψ : Matrix I J ℂ) :
    pureBell ψ 1 1 = ↑(∑ i, ∑ j, Complex.normSq (ψ i j)) := by
  change pureBorn _ ((1 : Matrix I I ℂ).kronecker (1 : Matrix J J ℂ)) = _
  rw [show (1 : Matrix I I ℂ).kronecker (1 : Matrix J J ℂ) = 1 from Matrix.one_kronecker_one]
  rw [pureBorn_one, Fintype.sum_prod_type]

theorem padded_pureBell (ψ : Matrix I J ℂ) (A : Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (B : Matrix (J ⊕ J) (J ⊕ J) ℂ) :
    pureBell (Matrix.fromBlocks ψ 0 0 0) A B =
      pureBell ψ (A.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inl Sum.inl) := by
  simp only [pureBell, pureBorn, Fintype.sum_prod_type, Fintype.sum_sum_type, tensorMatrix,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, Matrix.submatrix_apply]
end Pure

section Binary
variable {I J L X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L]

def ignoreLeft (L : Type*) [Fintype L] [DecidableEq L] (M : POVM I Bool) : POVM (L × I) Bool where
  effect b := tensorMatrix (1 : Matrix L L ℂ) (M.effect b)
  positive b := Matrix.PosSemidef.one.kronecker (M.positive b)
  complete := by
    ext ⟨l,i⟩ ⟨l',j⟩
    rw [Matrix.sum_apply]
    change (∑ b, (1 : Matrix L L ℂ) l l' * M.effect b i j) = _
    rw [← Finset.mul_sum]
    have h := congrArg (fun K : Matrix I I ℂ => K i j) M.complete
    simp only [Matrix.sum_apply] at h
    rw [h]
    exact congrArg (fun K : Matrix (L × I) (L × I) ℂ => K (l,i) (l',j)) Matrix.one_kronecker_one

def projectEffect (M : POVM I Bool) (b : Bool) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  if b then dilate M else 1 - dilate M

@[simp] theorem projectEffect_compression (M : POVM I Bool) (b : Bool) :
    (projectEffect M b).submatrix Sum.inl Sum.inl = M.effect b := by
  cases b
  · exact complement_compression M
  · exact dilate_compression M

abbrev stateFactor (ρ : DensityMatrix I) : Matrix I I ℂ := CFC.sqrt ρ.matrix

theorem factor_recovers (ρ : DensityMatrix I) :
    stateFactor ρ * (stateFactor ρ).conjTranspose = ρ.matrix := by
  rw [sqrt_self_adjoint]
  exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.positive.nonneg

structure BinaryProjective (X Y I J : Type*) [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] where
  coeff : Matrix I J ℂ
  normalized : ∑ i, ∑ j, Complex.normSq (coeff i j) = 1
  alice : X → Matrix I I ℂ
  bob : Y → Matrix J J ℂ
  alice_hermitian : ∀ x, (alice x).IsHermitian
  alice_idempotent : ∀ x, alice x * alice x = alice x
  bob_hermitian : ∀ y, (bob y).IsHermitian
  bob_idempotent : ∀ y, bob y * bob y = bob y

def BinaryProjective.law (q : BinaryProjective X Y I J) : Behavior X Y Bool Bool :=
  fun x y a b => (pureBell q.coeff (if a then q.alice x else 1 - q.alice x)
    (if b then q.bob y else 1 - q.bob y)).re

abbrev PurifAux (q : BellQuantumModel X Y Bool Bool) := Fin q.dimA × Fin q.dimB
abbrev PurifA (q : BellQuantumModel X Y Bool Bool) := PurifAux q × Fin q.dimA
abbrev DilatedA (q : BellQuantumModel X Y Bool Bool) := PurifA q ⊕ PurifA q
abbrev DilatedB (q : BellQuantumModel X Y Bool Bool) := Fin q.dimB ⊕ Fin q.dimB

abbrev purifVector (q : BellQuantumModel X Y Bool Bool) : Matrix (PurifA q) (Fin q.dimB) ℂ :=
  fun z b => stateFactor q.state (z.2,b) z.1

abbrev extendedVector (q : BellQuantumModel X Y Bool Bool) :
    Matrix (DilatedA q) (DilatedB q) ℂ :=
  Matrix.fromBlocks (purifVector q) 0 0 0

theorem extended_normalized (q : BellQuantumModel X Y Bool Bool) :
    ∑ i, ∑ j, Complex.normSq (extendedVector q i j) = 1 := by
  have h : pureBell (purifVector q) 1 1 = 1 := by
    have a := purify_bell_born (stateFactor q.state)
      (1 : Matrix (Fin q.dimA) (Fin q.dimA) ℂ) (1 : Matrix (Fin q.dimB) (Fin q.dimB) ℂ)
    rw [factor_recovers, show tensorMatrix (1 : Matrix (PurifAux q) (PurifAux q) ℂ) 1 = 1
        from Matrix.one_kronecker_one, show tensorMatrix (1 : Matrix (Fin q.dimA) (Fin q.dimA) ℂ) 1 = 1
        from Matrix.one_kronecker_one, mul_one, q.state.trace_one] at a
    exact a
  have hi {K : Type} [DecidableEq K] :
      (1 : Matrix (K ⊕ K) (K ⊕ K) ℂ).submatrix Sum.inl Sum.inl = 1 := by
    ext i j; simp [Matrix.one_apply]
  have he := padded_pureBell (purifVector q) (1 : Matrix (DilatedA q) (DilatedA q) ℂ)
      (1 : Matrix (DilatedB q) (DilatedB q) ℂ)
  rw [hi,hi,h,pureBell_one] at he
  exact_mod_cast he

abbrev toBinaryProjective (q : BellQuantumModel X Y Bool Bool) :
    BinaryProjective X Y (DilatedA q) (DilatedB q) where
  coeff := extendedVector q
  normalized := extended_normalized q
  alice x := dilate (ignoreLeft (PurifAux q) (q.alice x))
  bob y := dilate (q.bob y)
  alice_hermitian x := dilate_hermitian _
  alice_idempotent x := dilate_idempotent _
  bob_hermitian y := dilate_hermitian _
  bob_idempotent y := dilate_idempotent _

theorem toBinaryProjective_law (q : BellQuantumModel X Y Bool Bool) :
    (toBinaryProjective q).law = q.law := by
  funext x y a b
  change (pureBell (extendedVector q)
      (projectEffect (ignoreLeft (PurifAux q) (q.alice x)) a)
      (projectEffect (q.bob y) b)).re = _
  rw [show extendedVector q = Matrix.fromBlocks (purifVector q) 0 0 0 from rfl,
    padded_pureBell, projectEffect_compression, projectEffect_compression]
  change (pureBell (purifVector q) (tensorMatrix 1 ((q.alice x).effect a))
    ((q.bob y).effect b)).re = _
  rw [purify_bell_born (stateFactor q.state), factor_recovers]
  rfl
end Binary

section ChangeBasis
variable {X Y I J U V : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem pureBell_entries (ψ : Matrix I J ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    pureBell ψ A B = ∑ i, ∑ j, ∑ k, ∑ l, star (ψ i j) * A i k * B j l * ψ k l := by
  simp [pureBell, pureBorn, Fintype.sum_prod_type, tensorMatrix, mul_assoc]

def BinaryProjective.reindex (q : BinaryProjective X Y I J) (e : U ≃ I) (f : V ≃ J) :
    BinaryProjective X Y U V where
  coeff := q.coeff.submatrix e f
  normalized := by
    simp only [Matrix.submatrix_apply]
    simp_rw [fun i : U => f.sum_comp (fun j => Complex.normSq (q.coeff (e i) j))]
    rw [e.sum_comp (fun i => ∑ j, Complex.normSq (q.coeff i j)), q.normalized]
  alice x := (q.alice x).submatrix e e
  bob y := (q.bob y).submatrix f f
  alice_hermitian x := (q.alice_hermitian x).submatrix e
  bob_hermitian y := (q.bob_hermitian y).submatrix f
  alice_idempotent x := by rw [Matrix.submatrix_mul_equiv, q.alice_idempotent]
  bob_idempotent y := by rw [Matrix.submatrix_mul_equiv, q.bob_idempotent]

private theorem submatrix_selected (e : U ≃ I) (A : Matrix I I ℂ) (b : Bool) :
    (if b then A.submatrix e e else 1 - A.submatrix e e) =
      (if b then A else 1 - A).submatrix e e := by
  ext i j
  cases b <;> simp [Matrix.submatrix_apply, Matrix.one_apply]

theorem BinaryProjective.reindex_law (q : BinaryProjective X Y I J) (e : U ≃ I) (f : V ≃ J) :
    (q.reindex e f).law = q.law := by
  funext x y a b
  unfold law
  change (pureBell (q.coeff.submatrix e f)
    (if a then (q.alice x).submatrix e e else 1 - (q.alice x).submatrix e e)
    (if b then (q.bob y).submatrix f f else 1 - (q.bob y).submatrix f f)).re = _
  rw [submatrix_selected, submatrix_selected, pureBell_entries, pureBell_entries]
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

theorem exists_fin_pure_projective (q : BellQuantumModel X Y Bool Bool) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ ∃ p : BinaryProjective X Y (Fin n) (Fin m),
      p.law = q.law := by
  letI : NeZero q.dimA := ⟨q.dimA_pos.ne'⟩
  letI : NeZero q.dimB := ⟨q.dimB_pos.ne'⟩
  exact ⟨_, _, Fintype.card_pos (α := DilatedA q), Fintype.card_pos (α := DilatedB q),
    (toBinaryProjective q).reindex (Fintype.equivFin _).symm (Fintype.equivFin _).symm,
    ((toBinaryProjective q).reindex_law _ _).trans (toBinaryProjective_law q)⟩
end ChangeBasis
end BellEmbeddings.Dilation
