import BellEmbeddings.Crossing
import BellEmbeddings.ReadoutJoint

/-! Physical factorization of two local answers and two independent single-share
readouts in an arbitrary quantum network. -/
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder BigOperators
namespace BellEmbeddings.QuantumInverseFactor
open Readout

section Pair
variable {W : Type*} [Fintype W] [DecidableEq W] {X : W → Type*}
    [∀ w, Fintype (X w)] [∀ w, DecidableEq (X w)]

abbrev Other (u v : W) (h : u ≠ v) := {i : {i : W // i ≠ u} // i ≠ ⟨v,h.symm⟩}

def pairSplit (u v : W) (h : u ≠ v) (X : W → Type*) :
    ((w : W) → X w) ≃ (X u × X v) × ((i : Other u v h) → X i.1.1) :=
  ((Equiv.piSplitAt u X).trans ((Equiv.refl _).prodCongr
    (Equiv.piSplitAt (⟨v,h.symm⟩ : {i : W // i ≠ u}) (fun i => X i.1)))).trans
      (Equiv.prodAssoc _ _ _).symm

theorem pairSplit_apply (u v : W) (h : u ≠ v) (X : W → Type*) (i : (w : W) → X w) :
    pairSplit u v h X i = ((i u,i v),fun w : Other u v h => i w.1.1) := rfl

theorem product_two {M : Type*} [CommMonoid M] (u v : W) (h : u ≠ v) (f : W → M) :
    (∏ w, f w) = f u * f v * ∏ i : Other u v h, f i.1.1 := by
  rw [product_at_compl u f, product_at_compl (⟨v,h.symm⟩ : {i : W // i ≠ u}) (fun i => f i.1), mul_assoc]

theorem piTensor_two (u v : W) (h : u ≠ v) (A : Matrix (X u) (X u) ℂ) (B : Matrix (X v) (X v) ℂ) :
    piTensor (fun w => wireAt u A w * wireAt v B w) =
    ((A ⊗ₖ B) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (pairSplit u v h X) (pairSplit u v h X) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, pairSplit_apply, Matrix.kroneckerMap_apply, piTensor]
  rw [product_two u v h]
  have h1 (w : Other u v h) : wireAt u A w.1.1 * wireAt v B w.1.1 = 1 := by
    rw [wireAt_other _ _ w.1.2, wireAt_other _ _ (fun e => w.2 (Subtype.ext e)), one_mul]
  simp only [wireAt_self, wireAt_other v u h, wireAt_other u v h.symm, mul_one, one_mul, h1]
  congr 1
  exact congrArg (fun M : Matrix ((w : Other u v h) → X w.1.1) _ ℂ =>
    M (fun w : Other u v h => i w.1.1) (fun w : Other u v h => j w.1.1))
    (piTensor_one (W := Other u v h) (X := fun w => X w.1.1))

def pairMarginal (u v : W) (h : u ≠ v) (ρ : DensityMatrix ((w : W) → X w)) : DensityMatrix (X u × X v) :=
  marginalLeft (reindexState ρ (pairSplit u v h X).symm)

theorem pairMarginal_test (u v : W) (h : u ≠ v) (ρ : DensityMatrix ((w : W) → X w))
    (A : Matrix (X u) (X u) ℂ) (B : Matrix (X v) (X v) ℂ) :
    (ρ.matrix * piTensor (fun w => wireAt u A w * wireAt v B w)).trace =
      ((pairMarginal u v h ρ).matrix * (A ⊗ₖ B)).trace := by
  rw [piTensor_two u v h, marginalLeft_test]
  rfl

theorem single_kron {I J : Type*} [DecidableEq I] [DecidableEq J] (i j : I) (a b : J) :
    Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single a b (1 : ℂ) = Matrix.single (i,a) (j,b) 1 := by
  ext ⟨i',a'⟩ ⟨j',b'⟩
  simp [Matrix.single_apply, Matrix.kronecker_apply, ite_and, apply_ite, ite_apply]
  split_ifs <;> simp_all

theorem pairMarginal_units (u v : W) (h : u ≠ v) (ρ : DensityMatrix ((w : W) → X w))
    (i j : X u) (a b : X v) :
    (ρ.matrix * piTensor (fun w => wireAt u (Matrix.single i j 1) w *
      wireAt v (Matrix.single a b 1) w)).trace = (pairMarginal u v h ρ).matrix (j,b) (i,a) := by
  rw [pairMarginal_test u v h, single_kron, Matrix.trace_mul_single]; simp

theorem steer_units {L : Type*} [Fintype L] (u r : W) (h : u ≠ r)
    (ρ : DensityMatrix ((w : W) → X w)) (D : POVM (X r) L) (x : L) (i j : X u) :
    (ρ.matrix * piTensor (fun w => wireAt u (Matrix.single i j 1) w * wireAt r (D.effect x) w)).trace =
      Crossing.steer (pairMarginal u r h ρ) D x j i := by
  rw [pairMarginal_test u r h, Matrix.trace_mul_comm, ← Crossing.steer_pairing, Matrix.trace_single_mul, one_smul]

theorem steer_mass {L : Type*} [Fintype L] (u r : W) (h : u ≠ r)
    (ρ : DensityMatrix ((w : W) → X w)) (D : POVM (X r) L) (x : L) :
    (Crossing.steer (pairMarginal u r h ρ) D x).trace =
      ((wireMarginal r ρ).matrix * D.effect x).trace := by
  have h1 := Crossing.steer_pairing (pairMarginal u r h ρ) D x (1 : Matrix (X u) (X u) ℂ)
  rw [one_mul, Matrix.trace_mul_comm, ← pairMarginal_test] at h1
  rw [← wireMarginal_test]
  simpa only [wireAt_one, one_mul] using h1

end Pair

section Network
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
    {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)] (q : QuantumModel H O)
    (s t : S) (hst : s ≠ t)

abbrev Nuis (v : V) := (h : Other s t hst) → Fin (q.dim h.1.1 v)
abbrev Ns (v : V) := Fintype.card (Nuis q s t hst v)
abbrev compress (v : V) : Nuis q s t hst v ≃ Fin (Ns q s t hst v) := Fintype.equivFin _

/-- Omit the absent incoming share at a Bell party, retaining *all* nuisance
source shares along with the local setting-source share. -/
def aliceSplit (a : V) (hat : a ∉ H.support t) :
    PartyBasis q.dim a ≃ (Fin (Ns q s t hst a) × Fin (q.dim s a)) where
  toFun i := (compress q s t hst a (fun h => i h.1.1),i s)
  invFun i := (pairSplit s t hst _).symm ((i.2,⟨0,q.dim_pos t a⟩),(compress q s t hst a).symm i.1)
  left_inv i := by
    apply (pairSplit s t hst (fun j => Fin (q.dim j a))).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change (⟨0,q.dim_pos t a⟩ : Fin (q.dim t a)) = i t
        have hd := q.dim_absent t a hat
        have hi := (i t).isLt
        apply Fin.ext; change 0 = (i t).val; omega
    · exact (compress q s t hst a).symm_apply_apply _
  right_inv i := by
    have h := (pairSplit s t hst (fun j => Fin (q.dim j a))).apply_symm_apply
      ((i.2,⟨0,q.dim_pos t a⟩),(compress q s t hst a).symm i.1)
    apply Prod.ext
    · exact (congrArg (fun k => compress q s t hst a k.2) h).trans
        ((compress q s t hst a).apply_symm_apply _)
    · exact congrArg (fun z => z.1.1) h

def bobSplit (b : V) (hbs : b ∉ H.support s) :
    PartyBasis q.dim b ≃ (Fin (Ns q s t hst b) × Fin (q.dim t b)) where
  toFun i := (compress q s t hst b (fun h => i h.1.1),i t)
  invFun i := (pairSplit s t hst _).symm ((⟨0,q.dim_pos s b⟩,i.2),(compress q s t hst b).symm i.1)
  left_inv i := by
    apply (pairSplit s t hst (fun j => Fin (q.dim j b))).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · apply Prod.ext
      · change (⟨0,q.dim_pos s b⟩ : Fin (q.dim s b)) = i s
        have hd := q.dim_absent s b hbs
        have hi := (i s).isLt
        apply Fin.ext; change 0 = (i s).val; omega
      · rfl
    · exact (compress q s t hst b).symm_apply_apply _
  right_inv i := by
    have h := (pairSplit s t hst (fun j => Fin (q.dim j b))).apply_symm_apply
      ((⟨0,q.dim_pos s b⟩,i.2),(compress q s t hst b).symm i.1)
    apply Prod.ext
    · exact (congrArg (fun k => compress q s t hst b k.2) h).trans
        ((compress q s t hst b).apply_symm_apply _)
    · exact congrArg (fun z => z.1.2) h

def nuisanceState (a b : V) (hab : a ≠ b) :
    DensityMatrix (Fin (Ns q s t hst a) × Fin (Ns q s t hst b)) :=
  let e := ((compress q s t hst a).symm.prodCongr (compress q s t hst b).symm).trans
    (Readout.splitCoordinates (fun h : Other s t hst =>
      Equiv.refl (Fin (q.dim h.1.1 a) × Fin (q.dim h.1.1 b)))).symm
  reindexState (tensorDensity (fun h : Other s t hst => pairMarginal a b hab (q.state h.1.1))) e

theorem nuisanceState_eval (a b : V) (hab : a ≠ b) (i j : Nuis q s t hst a) (k l : Nuis q s t hst b) :
    (nuisanceState q s t hst a b hab).matrix
      (compress q s t hst a i,compress q s t hst b k)
      (compress q s t hst a j,compress q s t hst b l) =
      ∏ h : Other s t hst, (pairMarginal a b hab (q.state h.1.1)).matrix (i h,k h) (j h,l h) := by
  change (∏ h, (pairMarginal a b hab (q.state h.1.1)).matrix
      ((compress q s t hst a).symm (compress q s t hst a i) h,
       (compress q s t hst b).symm (compress q s t hst b k) h)
      ((compress q s t hst a).symm (compress q s t hst a j) h,
       (compress q s t hst b).symm (compress q s t hst b l) h)) = _
  simp only [Equiv.symm_apply_apply]

theorem Ns_pos (v : V) : 0 < Ns q s t hst v := by
  letI : (h : Other s t hst) → Nonempty (Fin (q.dim h.1.1 v)) := fun h =>
    ⟨⟨0,q.dim_pos h.1.1 v⟩⟩
  exact Fintype.card_pos

end Network
section Probe
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
    {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)] (q : QuantumModel H O)
    (a b r z : V) (s t : S) (hab : a ≠ b) (har : a ≠ r) (haz : a ≠ z)
    (hbr : b ≠ r) (hbz : b ≠ z) (hst : s ≠ t) (hat : a ∉ H.support t) (hbs : b ∉ H.support s)

abbrev PlainIndices := (Fin (Ns q s t hst a) × Fin (Ns q s t hst b)) ×
  (Fin (q.dim s a) × Fin (q.dim t b))

def localProbe (η : WM q a s) (τ : WM q b t) : PM q a →ₗ[ℂ] PM q b →ₗ[ℂ] ℂ :=
  ∑ i : PlainIndices q a b s t hst, ∑ j : PlainIndices q a b s t hst,
    ((nuisanceState q s t hst a b hab).matrix i.1 j.1 * (η i.2.1 j.2.1 * τ i.2.2 j.2.2)) •
    (entryLinear ((aliceSplit q s t hst a hat).symm (j.1.1,j.2.1))
       ((aliceSplit q s t hst a hat).symm (i.1.1,i.2.1))).smulRight
    (entryLinear ((bobSplit q s t hst b hbs).symm (j.1.2,j.2.2))
       ((bobSplit q s t hst b hbs).symm (i.1.2,i.2.2)))

theorem localProbe_trace (η : WM q a s) (τ : WM q b t) (A : PM q a) (B : PM q b) :
    localProbe q a b s t hab hst hat hbs η τ A B =
      (((nuisanceState q s t hst a b hab).matrix ⊗ₖ (η ⊗ₖ τ)) * Crossing.twoEffects
        (A.submatrix (aliceSplit q s t hst a hat).symm (aliceSplit q s t hst a hat).symm)
        (B.submatrix (bobSplit q s t hst b hbs).symm (bobSplit q s t hst b hbs).symm)).trace := by
  simp only [localProbe, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul, entryLinear,
    Crossing.twoEffects, Matrix.kronecker_apply, Matrix.submatrix_apply]
  rfl

theorem twoEffects_single {I J K L : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (i j : I × J) (k l : K × L) :
    Crossing.twoEffects (Matrix.single i j 1) (Matrix.single k l 1) =
      Matrix.single ((i.1,k.1),(i.2,k.2)) ((j.1,l.1),(j.2,l.2)) 1 := by
  ext ⟨⟨u,v⟩,x,y⟩ ⟨⟨u',v'⟩,x',y'⟩
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  rcases k with ⟨k,k'⟩
  rcases l with ⟨l,l'⟩
  simp only [Crossing.twoEffects, Matrix.single_apply, Prod.mk.injEq]
  by_cases h : (i = u ∧ i' = x) ∧ j = u' ∧ j' = x' <;>
    by_cases g : (k = v ∧ k' = y) ∧ l = v' ∧ l' = y' <;> simp_all only [ite_true,ite_false,
      one_mul,zero_mul,mul_zero, and_true,true_and]
    <;> split_ifs <;> simp_all only [and_assoc] <;> tauto

theorem localProbe_units (η : WM q a s) (τ : WM q b t) (i j : PartyBasis q.dim a)
    (k l : PartyBasis q.dim b) :
    localProbe q a b s t hab hst hat hbs η τ (Matrix.single i j 1) (Matrix.single k l 1) =
      (∏ h : Other s t hst, (pairMarginal a b hab (q.state h.1.1)).matrix
        (j h.1.1,l h.1.1) (i h.1.1,k h.1.1)) * (η (j s) (i s) * τ (l t) (k t)) := by
  rw [localProbe_trace, reindexed_single, reindexed_single, twoEffects_single, Matrix.trace_mul_single]
  simp only [MulOpposite.op_one, one_smul]
  change ((nuisanceState q s t hst a b hab).matrix
    (compress q s t hst a (fun h => j h.1.1),compress q s t hst b (fun h => l h.1.1))
    (compress q s t hst a (fun h => i h.1.1),compress q s t hst b (fun h => k h.1.1))
      * (η (j s) (i s) * τ (l t) (k t))) = _
  rw [nuisanceState_eval]

def freezeReporters (D : WM q r s) (G : WM q z t) : PM q a →ₗ[ℂ] PM q b →ₗ[ℂ] ℂ where
  toFun A := {
    toFun := fun B => fourProbe q a b r z s t A B D G
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  map_add' := by intros; ext B; simp
  map_smul' := by intros; ext B; simp

theorem absent_unit (h : S) (v : V) (hv : v ∉ H.support h) (i j : Fin (q.dim h v)) :
    Matrix.single i j (1 : ℂ) = 1 := by
  letI : Subsingleton (Fin (q.dim h v)) := by rw [q.dim_absent h v hv]; infer_instance
  exact matrix_single_one_subsingleton i j

variable {X Y : Type*} [Fintype X] [Fintype Y]
    (D : POVM (Fin (q.dim s r)) X) (G : POVM (Fin (q.dim t z)) Y)

include hab har haz hbr hbz hst hat hbs

theorem fourProbe_on_units (x : X) (y : Y) (i j : PartyBasis q.dim a) (k l : PartyBasis q.dim b) :
    fourProbe q a b r z s t (Matrix.single i j 1) (Matrix.single k l 1) (D.effect x) (G.effect y) =
      (∏ h : Other s t hst, (pairMarginal a b hab (q.state h.1.1)).matrix
        (j h.1.1,l h.1.1) (i h.1.1,k h.1.1)) *
          (Crossing.steer (pairMarginal a r har (q.state s)) D x (j s) (i s) *
           Crossing.steer (pairMarginal b z hbz (q.state t)) G y (l t) (k t)) := by
  let U := fun h => Matrix.single (i h) (j h) (1 : ℂ)
  let B := fun h => Matrix.single (k h) (l h) (1 : ℂ)
  rw [← piTensor_single i j, ← piTensor_single k l, fourProbe_product_test _ _ _ _ _ _ _ hab har haz hbr hbz hst]
  change (∏ h, ((q.state h).matrix * piTensor (fun w =>
    (wireAt a (U h) w * wireAt b (B h) w) * (gridWire q r s (D.effect x) h w * gridWire q z t (G.effect y) h w))).trace) = _
  rw [product_two s t hst]
  have hs0 : B s = 1 := absent_unit q _ _ hbs _ _
  have ht0 : U t = 1 := absent_unit q _ _ hat _ _
  have hs (w : V) : (wireAt a (U s) w * wireAt b (B s) w) *
      (gridWire q r s (D.effect x) s w * gridWire q z t (G.effect y) s w) =
        wireAt a (U s) w * wireAt r (D.effect x) w := by
    simp [hs0,wireAt_one,gridWire,wireAt_other t s hst]
  have ht (w : V) : (wireAt a (U t) w * wireAt b (B t) w) *
      (gridWire q r s (D.effect x) t w * gridWire q z t (G.effect y) t w) =
        wireAt b (B t) w * wireAt z (G.effect y) w := by
    simp [ht0,wireAt_one,gridWire,wireAt_other s t hst.symm]
  have hother (h : Other s t hst) (w : V) :
      (wireAt a (U h.1.1) w * wireAt b (B h.1.1) w) *
      (gridWire q r s (D.effect x) h.1.1 w * gridWire q z t (G.effect y) h.1.1 w) =
      wireAt a (U h.1.1) w * wireAt b (B h.1.1) w := by
    simp [gridWire_inactive q r s (D.effect x) h.1.1 w (fun hn => h.1.2 hn.2),
      gridWire_inactive q z t (G.effect y) h.1.1 w (fun hn => h.2 (Subtype.ext hn.2))]
  simp_rw [hs, ht, hother]
  rw [steer_units a r har (q.state s) D x, steer_units b z hbz (q.state t) G y]
  have hnuis : (∏ h : Other s t hst, ((q.state h.1.1).matrix *
      piTensor (fun w => wireAt a (U h.1.1) w * wireAt b (B h.1.1) w)).trace) =
      ∏ h : Other s t hst, (pairMarginal a b hab (q.state h.1.1)).matrix
        (j h.1.1,l h.1.1) (i h.1.1,k h.1.1) :=
    Finset.prod_congr rfl fun h _ => pairMarginal_units a b hab (q.state h.1.1) _ _ _ _
  rw [hnuis, mul_comm]

theorem fourProbe_factor (x : X) (y : Y) (A : PM q a) (B : PM q b) :
    fourProbe q a b r z s t A B (D.effect x) (G.effect y) =
      localProbe q a b s t hab hst hat hbs
        (Crossing.steer (pairMarginal a r har (q.state s)) D x)
        (Crossing.steer (pairMarginal b z hbz (q.state t)) G y) A B := by
  have h : freezeReporters q a b r z s t (D.effect x) (G.effect y) =
      localProbe q a b s t hab hst hat hbs
        (Crossing.steer (pairMarginal a r har (q.state s)) D x)
        (Crossing.steer (pairMarginal b z hbz (q.state t)) G y) := by
    apply linear_agrees_on_units
    intro i j
    apply linear_agrees_on_units
    intro k l
    change fourProbe q a b r z s t _ _ _ _ = _
    rw [fourProbe_on_units q a b r z s t hab har haz hbr hbz hst hat hbs,
      localProbe_units]
  exact congrArg (fun L : PM q a →ₗ[ℂ] PM q b →ₗ[ℂ] ℂ => L A B) h

theorem fourProbe_fixed_Bell {A B : Type*} [Fintype A] [Fintype B]
    (E : POVM (PartyBasis q.dim a) A) (F : POVM (PartyBasis q.dim b) B) :
    ∃ Q ∈ Cq X Y A B, ∀ x y c d, (fourProbe q a b r z s t
      (E.effect c) (F.effect d) (D.effect x) (G.effect y)).re =
      ((wireMarginal r (q.state s)).matrix * D.effect x).trace.re *
      ((wireMarginal z (q.state t)).matrix * G.effect y).trace.re * Q x y c d := by
  let E' := Routing.reindexPOVM E (aliceSplit q s t hst a hat).symm
  let F' := Routing.reindexPOVM F (bobSplit q s t hst b hbs).symm
  obtain ⟨Q,hQ,hprob⟩ := Crossing.steeredJoint_fixed_Bell (Ns_pos q s t hst a) (Ns_pos q s t hst b)
    (nuisanceState q s t hst a b hab) (pairMarginal a r har (q.state s))
    (pairMarginal b z hbz (q.state t)) D G E' F'
  refine ⟨Q,hQ,fun x y c d => ?_⟩
  rw [fourProbe_factor q a b r z s t hab har haz hbr hbz hst hat hbs, localProbe_trace]
  change Crossing.steeredJoint _ _ _ D G E' F' x y c d = _
  rw [hprob,steer_mass,steer_mass]
end Probe
end BellEmbeddings.QuantumInverseFactor
