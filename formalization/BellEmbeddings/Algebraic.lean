import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import BellEmbeddings.Forest
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field

/-! Finite exact polynomial certificates for the positive decision branch.
There is no real-number oracle; operations to verify on a certificate are
rational polynomial identities. This file does not claim Turing decidability
until the search and the input-encoding link have both been discharged. -/

namespace BellEmbeddings.Algebraic
open Polynomial
open scoped Polynomial BigOperators

/-- Every finite algebraic table lies in a single explicitly presentable
number field. Different input entries need not generate disjoint extensions. -/
theorem exists_common_generator {I : Type*} [Finite I] (p : I → ℝ)
    (h : ∀ i, IsAlgebraic ℚ (p i)) :
    ∃ t : ℝ, IsIntegral ℚ t ∧ ∃ g : I → ℚ[X], ∀ i, Polynomial.aeval t (g i) = p i := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range p)
  haveI : Finite (Set.range p) := Set.finite_range p
  letI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i,rfl⟩ := hx; exact (h i).isIntegral)
  obtain ⟨t,ht⟩ := Field.exists_primitive_element ℚ K
  have hta : Algebra.adjoin ℚ ({t} : Set K) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic t) ht
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hta
  let x (i : I) : K := ⟨p i, IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have hrep (i : I) : ∃ g : ℚ[X], Polynomial.aeval t g = x i := by
    apply (show x i ∈ (Polynomial.aeval t : ℚ[X] →ₐ[ℚ] K).range from by rw [hta]; trivial)
  choose g hg using hrep
  refine ⟨K.val t, (Algebra.IsIntegral.isIntegral t).map K.val, g, ?_⟩
  intro i
  simpa only [Polynomial.aeval_algHom_apply, hg] using
    (show K.val (x i) = p i from rfl)

/-- A rational-polynomial encoding of a single real algebraic input entry.
Validity is a promise: there is a unique root in its open isolating interval. -/
structure Isolated where
  poly : ℚ[X]
  lo : ℚ
  hi : ℚ

def Isolated.rep (c : Isolated) (x : ℝ) : Prop :=
  (c.lo : ℝ) < x ∧ x < (c.hi : ℝ) ∧ Polynomial.aeval x c.poly = 0 ∧
    ∀ y : ℝ, (c.lo : ℝ) < y → y < (c.hi : ℝ) → Polynomial.aeval y c.poly = 0 → y = x

theorem Isolated.rep_unique {c : Isolated} {x y : ℝ}
    (hx : c.rep x) (hy : c.rep y) : y = x := hx.2.2.2 y hy.1 hy.2.1 hy.2.2.1


theorem Isolated.rep_algebraic {c : Isolated} {x : ℝ} (hx : c.rep x) : IsAlgebraic ℚ x := by
  refine ⟨c.poly, ?_, hx.2.2.1⟩
  intro h
  let y : ℝ := (x+c.hi)/2
  have hxy : x < y := by dsimp [y]; linarith [hx.2.1]
  have hyh : y < (c.hi : ℝ) := by dsimp [y]; linarith [hx.2.1]
  exact hxy.ne' (hx.2.2.2 y (hx.1.trans hxy) hyh (by simp [h]))

/-- The actual individual input polynomials impose exact polynomial identities
on the common field generator; there is no irreducibility assumption on them. -/
theorem common_presentation_of_isolated {I : Type*} [Finite I] (c : I → Isolated)
    (p : I → ℝ) (hp : ∀ i, (c i).rep (p i)) :
    ∃ t : ℝ, IsIntegral ℚ t ∧ ∃ g : I → ℚ[X], ∀ i,
      Polynomial.aeval t (g i) = p i ∧
      minpoly ℚ t ∣ (c i).poly.comp (g i) ∧
      ((c i).lo : ℝ) < Polynomial.aeval t (g i) ∧
      Polynomial.aeval t (g i) < ((c i).hi : ℝ) := by
  obtain ⟨t,ht,g,hg⟩ := exists_common_generator p (fun i => Isolated.rep_algebraic (hp i))
  refine ⟨t,ht,g,fun i => ⟨hg i, ?_, hg i ▸ (hp i).1, hg i ▸ (hp i).2.1⟩⟩
  rw [minpoly.dvd_iff, Polynomial.aeval_comp, hg]
  exact (hp i).2.2.1

section Residual
variable {V S : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
variable {O : V → Type*} [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]

/-- Symbolic interpolation of a cylinder in the common generator. -/
theorem aeval_cylinder (t : ℝ) (g : Outcomes O → ℚ[X]) (A : Finset V) (x : Outcomes O) :
    Polynomial.aeval t (Forest.cylinderMass g A x) =
      Forest.cylinderMass (fun i => Polynomial.aeval t (g i)) A x := by
  classical
  unfold Forest.cylinderMass
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

noncomputable def residual (g : Outcomes O → ℚ[X]) (A W : Finset V) (x : Outcomes O) : ℚ[X] :=
  Forest.cylinderMass g (A ∪ W) x - Forest.cylinderMass g A x * Forest.cylinderMass g W x

theorem separation_iff_divides (row : V → Finset S) (t : ℝ) (g : Outcomes O → ℚ[X]) :
    Forest.separationEquations row (fun i => Polynomial.aeval t (g i)) ↔
      ∀ A W : Finset V, Forest.sourceSeparated row A W → ∀ x,
        minpoly ℚ t ∣ residual g A W x := by
  simp only [Forest.separationEquations, minpoly.dvd_iff, residual, map_sub, map_mul,
    aeval_cylinder, sub_eq_zero]

theorem minor_iff_exists_quotient (t : ℝ) (g : Outcomes O → ℚ[X]) (A W : Finset V)
    (x : Outcomes O) :
    Forest.cylinderMass (fun i => Polynomial.aeval t (g i)) (A ∪ W) x =
      Forest.cylinderMass (fun i => Polynomial.aeval t (g i)) A x *
      Forest.cylinderMass (fun i => Polynomial.aeval t (g i)) W x ↔
      ∃ h : ℚ[X], residual g A W x = minpoly ℚ t * h := by
  change _ ↔ minpoly ℚ t ∣ residual g A W x
  simp only [minpoly.dvd_iff, residual, map_sub, map_mul, aeval_cylinder, sub_eq_zero]


/-- A failed cylinder equation has a rational polynomial Bezout certificate. -/
theorem minor_ne_iff_exists_bezout (t : ℝ) (ht : IsIntegral ℚ t)
    (g : Outcomes O → ℚ[X]) (A W : Finset V) (x : Outcomes O) :
    Forest.cylinderMass (fun i => Polynomial.aeval t (g i)) (A ∪ W) x ≠
      Forest.cylinderMass (fun i => Polynomial.aeval t (g i)) A x *
      Forest.cylinderMass (fun i => Polynomial.aeval t (g i)) W x ↔
      ∃ a b : ℚ[X], a * minpoly ℚ t + b * residual g A W x = 1 := by
  change _ ↔ IsCoprime (minpoly ℚ t) (residual g A W x)
  rw [(minpoly.irreducible ht).coprime_iff_not_dvd, minpoly.dvd_iff]
  simp only [residual, map_sub, map_mul, aeval_cylinder, sub_eq_zero]

end Residual
end BellEmbeddings.Algebraic


namespace BellEmbeddings.Algebraic
open Polynomial
open scoped Polynomial BigOperators
namespace WordPoly
abbrev Word := List ℚ
noncomputable def expression : Word → ℚ[X]
  | [] => 0
  | a :: u => C a + X * expression u

theorem expression_surjective (q : ℚ[X]) : ∃ u : Word, expression u = q := by
  by_cases hq : q.natDegree = 0
  · refine ⟨[q.coeff 0], ?_⟩
    simp [expression, ← Polynomial.eq_C_of_natDegree_eq_zero hq]
  · obtain ⟨u,hu⟩ := expression_surjective q.divX
    exact ⟨q.coeff 0 :: u, by rw [expression, hu, add_comm, Polynomial.X_mul_divX_add]⟩
termination_by q.natDegree
decreasing_by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega

def center {K : Type*} [Field K] [CharZero K] (c : K) : Word → K
  | [] => 0
  | a :: u => (a : K) + c * center c u

def radius {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c d : K) : Word → K
  | [] => 0
  | _ :: u => |c| * radius c d u + d * (|center c u| + radius c d u)

theorem center_aeval (q : Word) (c : ℝ) : center c q = Polynomial.aeval c (expression q) := by
  induction q with
  | nil => simp [center,expression]
  | cons a u ih => simp [center,expression,ih]

theorem center_cast (q : Word) (c : ℚ) : ((center c q : ℚ) : ℝ) = center (c : ℝ) q := by
  induction q with
  | nil => simp [center]
  | cons a u ih => simp [center,ih]

theorem radius_cast (q : Word) (c d : ℚ) : ((radius c d q : ℚ) : ℝ) = radius (c : ℝ) (d : ℝ) q := by
  induction q with
  | nil => simp [radius]
  | cons a u ih => simp [radius,ih,center_cast,Rat.cast_abs]

theorem bound {c x d : ℝ} (hd : |x-c| ≤ d) (q : Word) :
    |center x q - center c q| ≤ radius c d q := by
  have hdz : 0 ≤ d := (abs_nonneg _).trans hd
  induction q with
  | nil => simp [center,radius]
  | cons _ u ih =>
    simp only [center,add_sub_add_left_eq_sub,radius]
    have hx : |center x u| ≤ |center c u| + radius c d u := by
      calc
        _ = |center c u + (center x u - center c u)| := by ring_nf
        _ ≤ |center c u| + |center x u - center c u| := abs_add_le _ _
        _ ≤ _ := by gcongr
    calc
      |x * center x u - c * center c u| =
        |c*(center x u-center c u)+(x-c)*center x u| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; gcongr

theorem radius_zero (c : ℝ) (q : Word) : radius c 0 q = 0 := by
  induction q <;> simp [radius, *]

theorem continuous_center (q : Word) : Continuous fun c : ℝ => center c q := by
  induction q <;> simp only [center] <;> fun_prop

theorem continuous_radius (q : Word) : Continuous fun z : ℝ × ℝ => radius z.1 z.2 q := by
  induction q with
  | nil => exact continuous_const
  | cons a u ih =>
    simp only [radius]
    exact (continuous_fst.abs.mul ih).add
      (continuous_snd.mul (((continuous_center u).comp continuous_fst).abs.add ih))
end WordPoly
end BellEmbeddings.Algebraic


namespace BellEmbeddings.Algebraic
open Polynomial Set Filter
open scoped Polynomial Topology

/-- A real root of a separable rational polynomial can be bracketed by
opposite rational signs, inside any supplied neighborhood of (t,t). -/
theorem sign_bracket {t : ℝ} {m : ℚ[X]} (hm : m.Separable) (ht : Polynomial.aeval t m = 0)
    {P : ℝ × ℝ → Prop} (hP : ∀ᶠ z in 𝓝 (t,t), P z) :
    ∃ l u : ℚ, (l : ℝ) < t ∧ t < (u : ℝ) ∧ P (l,u) ∧ m.eval l * m.eval u < 0 := by
  let f := m.map (algebraMap ℚ ℝ)
  have hf : f.IsRoot t := by simpa [f, IsRoot.def, eval_map_algebraMap] using ht
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hf
  have hqt : q.eval t ≠ 0 := by
    have h := hm.aeval_derivative_ne_zero ht
    rw [← eval_map_algebraMap, ← derivative_map] at h
    change (f.derivative).eval t ≠ 0 at h
    simpa [hq, derivative_mul] using h
  have hb : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), 0 < q.eval z.1 * q.eval z.2 := by
    apply continuousAt_const.eventually_lt
      ((q.continuous.comp continuous_fst).mul (q.continuous.comp continuous_snd)).continuousAt
    simpa using mul_self_pos.mpr hqt
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.mp (hP.and hb)
  obtain ⟨l,hlt,hlt'⟩ := exists_rat_btwn (show t-e < t by linarith)
  obtain ⟨u,hut,hut'⟩ := exists_rat_btwn (show t < t+e by linarith)
  have hpair : dist ((l:ℝ),(u:ℝ)) (t,t) < e := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  obtain ⟨hp,hpos⟩ := hball hpair
  refine ⟨l,u,hlt',hut,hp,?_⟩
  have hprod : f.eval (l:ℝ) * f.eval (u:ℝ) < 0 := by
    simp only [hq, eval_mul, eval_sub, eval_X, eval_C]
    rw [show ((l:ℝ)-t) * q.eval (l:ℝ) * (((u:ℝ)-t)*q.eval (u:ℝ)) =
      (((l:ℝ)-t)*((u:ℝ)-t))*(q.eval (l:ℝ)*q.eval (u:ℝ)) by ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt') (sub_pos.mpr hut)) hpos
  have hcast (a : ℚ) : f.eval (a:ℝ) = (m.eval a : ℚ) := by
    exact Polynomial.eval_map _ _ |>.trans (Polynomial.eval₂_at_apply _ _)
  rw [hcast,hcast] at hprod
  exact_mod_cast hprod

/-- Conversely a sign-changing bracket supplies an actual common real root;
only ordinary rational sign and polynomial checks are needed in the verifier. -/
theorem root_of_sign_bracket {m : ℚ[X]} {l u : ℚ} (hlu : l ≤ u)
    (h : m.eval l * m.eval u < 0) :
    ∃ x : ℝ, x ∈ Icc (l:ℝ) (u:ℝ) ∧ Polynomial.aeval x m = 0 := by
  have castEval (a : ℚ) : Polynomial.aeval (a:ℝ) m = ((m.eval a : ℚ) : ℝ) := by
    exact Polynomial.eval₂_at_apply _ _
  have hlr : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have hmul : Polynomial.aeval (l:ℝ) m * Polynomial.aeval (u:ℝ) m < 0 := by
    rw [castEval,castEval]; exact_mod_cast h
  obtain (⟨h1,h2⟩|⟨h1,h2⟩) := mul_neg_iff.mp hmul
  · exact intermediate_value_Icc' hlr m.continuousOn_aeval ⟨h2.le,h1.le⟩
  · exact intermediate_value_Icc hlr m.continuousOn_aeval ⟨h1.le,h2.le⟩

end BellEmbeddings.Algebraic


namespace BellEmbeddings.Algebraic.Raw
abbrev Q := (ℕ × ℕ) × ℕ

def pos (a : Q) : ℕ := a.1.1
def neg (a : Q) : ℕ := a.1.2
def den (a : Q) : ℕ := a.2 + 1
def val (a : Q) : ℚ := ((pos a : ℚ) - neg a) / den a
def fromNat (n : ℕ) : Q := ((n,0),0)
def zero : Q := fromNat 0
def add (a b : Q) : Q :=
  ((pos a * den b + pos b * den a, neg a * den b + neg b * den a), den a * den b - 1)
def opp (a : Q) : Q := ((neg a,pos a),a.2)
def mul (a b : Q) : Q :=
  ((pos a * pos b + neg a * neg b, pos a * neg b + neg a * pos b), den a * den b - 1)
def leftCross (a b : Q) : ℕ := pos a * den b + neg b * den a
def lt (a b : Q) : Bool := decide (leftCross a b < leftCross b a)
def eq (a b : Q) : Bool := decide (leftCross a b = leftCross b a)
def absWord (a : Q) : Q := if lt a zero then opp a else a

theorem den_pos (a : Q) : 0 < den a := Nat.succ_pos _
@[simp] theorem val_fromNat (n : ℕ) : val (fromNat n) = n := by
  simp [val,fromNat,pos,neg,den]
@[simp] theorem val_zero : val zero = 0 := by simp [zero]
@[simp] theorem val_opp (a : Q) : val (opp a) = -val a := by
  simp only [val,opp,pos,neg,den]; ring
@[simp] theorem val_add (a b : Q) : val (add a b) = val a + val b := by
  have hab := Nat.mul_pos (den_pos a) (den_pos b)
  have hd : den (add a b) = den a * den b := Nat.sub_add_cancel hab
  have ha : (den a:ℚ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b:ℚ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  simp only [val,hd]
  change ((↑(pos a * den b + pos b * den a) : ℚ) - ↑(neg a * den b + neg b * den a)) /
    ↑(den a * den b) = _
  push_cast
  field_simp
  ring
@[simp] theorem val_mul (a b : Q) : val (mul a b) = val a * val b := by
  have hab := Nat.mul_pos (den_pos a) (den_pos b)
  have hd : den (mul a b) = den a * den b := Nat.sub_add_cancel hab
  have ha : (den a:ℚ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b:ℚ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  simp only [val,hd]
  change ((↑(pos a * pos b + neg a * neg b) : ℚ) - ↑(pos a * neg b + neg a * pos b)) /
    ↑(den a * den b) = _
  push_cast
  field_simp
  ring
@[simp] theorem lt_spec (a b : Q) : lt a b = true ↔ val a < val b := by
  simp only [lt, decide_eq_true_eq, val]
  have ha : (0:ℚ) < den a := by exact_mod_cast den_pos a
  have hb : (0:ℚ) < den b := by exact_mod_cast den_pos b
  rw [div_lt_div_iff₀ ha hb]
  unfold leftCross
  constructor <;> intro h
  · have hh : ((pos a * den b + neg b * den a:ℕ):ℚ) < ((pos b * den a + neg a * den b:ℕ):ℚ) := by exact_mod_cast h
    push_cast at hh; linarith
  · exact_mod_cast (show (pos a:ℚ)*den b+(neg b:ℚ)*den a<(pos b:ℚ)*den a+(neg a:ℚ)*den b by linarith)
@[simp] theorem eq_spec (a b : Q) : eq a b = true ↔ val a = val b := by
  simp only [eq, decide_eq_true_eq, val]
  have ha : (den a:ℚ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b:ℚ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  rw [div_eq_div_iff ha hb]
  unfold leftCross
  constructor <;> intro h
  · have hh : ((pos a * den b + neg b * den a:ℕ):ℚ) = ((pos b * den a + neg a * den b:ℕ):ℚ) := by exact_mod_cast h
    push_cast at hh; linarith
  · exact_mod_cast (show (pos a:ℚ)*den b+(neg b:ℚ)*den a=(pos b:ℚ)*den a+(neg a:ℚ)*den b by linarith)
@[simp] theorem val_abs (a : Q) : val (absWord a) = |val a| := by
  unfold absWord
  by_cases h : lt a zero = true
  · simp [h,abs_of_neg (by simpa using (lt_spec _ _).mp h)]
  · simp [h,abs_of_nonneg (le_of_not_gt (by simpa using h))]
theorem val_surjective (r : ℚ) : ∃ a : Q, val a = r := by
  refine ⟨((r.num.toNat,(-r.num).toNat),r.den-1),?_⟩
  have hd : r.den - 1 + 1 = r.den := Nat.sub_add_cancel r.den_pos
  have hn : (r.num.toNat:ℤ) - ((-r.num).toNat:ℤ) = r.num := by omega
  have hn' : ((r.num.toNat:ℕ):ℚ) - (((-r.num).toNat:ℕ):ℚ) = (r.num:ℚ) := by exact_mod_cast hn
  simpa only [val,pos,neg,den,hd,hn'] using r.num_div_den

section Primitive
variable {A : Type*} [Primcodable A] {f g : A → Q}
private theorem ppos (h : Primrec f) : Primrec fun x => pos (f x) := Primrec.fst.comp (Primrec.fst.comp h)
private theorem pneg (h : Primrec f) : Primrec fun x => neg (f x) := Primrec.snd.comp (Primrec.fst.comp h)
private theorem pden (h : Primrec f) : Primrec fun x => den (f x) := Primrec.succ.comp (Primrec.snd.comp h)
theorem prim_fromNat {f : A → ℕ} (hf : Primrec f) : Primrec fun x => fromNat (f x) :=
    (hf.pair (Primrec.const 0)).pair (Primrec.const 0)
theorem prim_add (hf : Primrec f) (hg : Primrec g) : Primrec fun x => add (f x) (g x) :=
  ((Primrec.nat_add.comp (Primrec.nat_mul.comp (ppos hf) (pden hg))
      (Primrec.nat_mul.comp (ppos hg) (pden hf))).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (pneg hf) (pden hg))
      (Primrec.nat_mul.comp (pneg hg) (pden hf)))).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (pden hf) (pden hg)) (Primrec.const 1))
theorem prim_mul (hf : Primrec f) (hg : Primrec g) : Primrec fun x => mul (f x) (g x) :=
  ((Primrec.nat_add.comp (Primrec.nat_mul.comp (ppos hf) (ppos hg))
      (Primrec.nat_mul.comp (pneg hf) (pneg hg))).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (ppos hf) (pneg hg))
      (Primrec.nat_mul.comp (pneg hf) (ppos hg)))).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (pden hf) (pden hg)) (Primrec.const 1))
theorem prim_opp (hf : Primrec f) : Primrec fun x => opp (f x) :=
  ((pneg hf).pair (ppos hf)).pair (Primrec.snd.comp hf)
private theorem pcross (hf : Primrec f) (hg : Primrec g) : Primrec fun x => leftCross (f x) (g x) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (ppos hf) (pden hg))
    (Primrec.nat_mul.comp (pneg hg) (pden hf))
theorem prim_lt (hf : Primrec f) (hg : Primrec g) : Primrec fun x => lt (f x) (g x) :=
  Primrec.nat_lt.decide.comp (pcross hf hg) (pcross hg hf)
theorem prim_eq (hf : Primrec f) (hg : Primrec g) : Primrec fun x => eq (f x) (g x) :=
  Primrec.eq.decide.comp (pcross hf hg) (pcross hg hf)
theorem prim_abs (hf : Primrec f) : Primrec fun x => absWord (f x) :=
  (Primrec.cond (prim_lt hf (Primrec.const zero)) (prim_opp hf) hf).of_eq (by
    intro x; simp only [absWord,Bool.cond_eq_ite])
end Primitive

end BellEmbeddings.Algebraic.Raw


namespace BellEmbeddings.Algebraic
open Polynomial Set Filter WordPoly
open scoped Polynomial Topology

/-- Every field generator candidate is represented by rational coefficient
lists, not by an inaccessible real number. -/
structure Presentation (I : Type*) where
  generator : Word
  lo : ℚ
  hi : ℚ
  coord : I → Word
  quotient : I → Word

def Presentation.checks {I : Type*} (z : Presentation I) (c : I → Isolated) : Prop :=
  z.lo ≤ z.hi ∧ (expression z.generator).eval z.lo * (expression z.generator).eval z.hi < 0 ∧
  ∀ i, (c i).poly.comp (expression (z.coord i)) = expression z.generator * expression (z.quotient i) ∧
    (c i).lo < center z.lo (z.coord i) - radius z.lo (z.hi-z.lo) (z.coord i) ∧
    center z.lo (z.coord i) + radius z.lo (z.hi-z.lo) (z.coord i) < (c i).hi

theorem Presentation.checks_sound {I : Type*} (z : Presentation I) (c : I → Isolated)
    (p : I → ℝ) (hp : ∀ i, (c i).rep (p i)) (hz : z.checks c) :
    ∃ t : ℝ, Polynomial.aeval t (expression z.generator) = 0 ∧
      ∀ i, Polynomial.aeval t (expression (z.coord i)) = p i := by
  obtain ⟨t,ht,hzero⟩ := root_of_sign_bracket hz.1 hz.2.1
  refine ⟨t,hzero,?_⟩
  intro i
  let v := z.coord i
  obtain ⟨hcomp,hlo,hhi⟩ := hz.2.2 i
  have hδ : |t-(z.lo:ℝ)| ≤ ((z.hi-z.lo:ℚ):ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),Rat.cast_sub]; linarith [ht.2]
  have hb := abs_le.mp (bound hδ v)
  have hlo' : ((c i).lo:ℝ) < (center z.lo v:ℚ) - (radius z.lo (z.hi-z.lo) v:ℚ) := by exact_mod_cast hlo
  have hhi' : (center z.lo v:ℚ) + (radius z.lo (z.hi-z.lo) v:ℚ) < ((c i).hi:ℝ) := by exact_mod_cast hhi
  simp only [center_cast,radius_cast] at hlo' hhi'
  change Polynomial.aeval t (expression v) = p i
  apply (hp i).2.2.2
  · rw [← center_aeval]; linarith [hb.1]
  · rw [← center_aeval]; linarith [hb.2]
  · rw [← Polynomial.aeval_comp, hcomp, map_mul, hzero,zero_mul]

/-- For each valid *individual* isolated table, there is a finite rational
presentation accepted by these checks, with its actual minimal polynomial.
Thus highly correlated algebraic coordinates do not create false negatives. -/
theorem exists_checked_presentation {I : Type*} [Finite I] (c : I → Isolated) (p : I → ℝ)
    (hp : ∀ i, (c i).rep (p i)) :
    ∃ z : Presentation I, z.checks c ∧ ∃ t : ℝ, IsIntegral ℚ t ∧
      expression z.generator = minpoly ℚ t ∧ ∀ i, Polynomial.aeval t (expression (z.coord i)) = p i := by
  classical
  obtain ⟨t,ht,g,hg⟩ := common_presentation_of_isolated c p hp
  obtain ⟨m,hm⟩ := expression_surjective (minpoly ℚ t)
  choose a ha using fun i => expression_surjective (g i)
  choose k hk using fun i => (hg i).2.1
  choose b hb using fun i => expression_surjective (k i)
  let cut (i : I) (z : ℝ × ℝ) := radius z.1 (z.2-z.1) (a i)
  let ctr (i : I) (z : ℝ × ℝ) := center z.1 (a i)
  let good (z : ℝ × ℝ) := ∀ i, ((c i).lo:ℝ) < ctr i z - cut i z ∧ ctr i z + cut i z < ((c i).hi:ℝ)
  have hg' : ∀ᶠ z in 𝓝 (t,t), good z := by
    apply Filter.eventually_all.mpr
    intro i
    have hr : Continuous (cut i) := (continuous_radius (a i)).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))
    have hc : Continuous (ctr i) := (continuous_center (a i)).comp continuous_fst
    have he : ctr i (t,t) = p i := by simp [ctr,center_aeval,ha,(hg i).1]
    have he' : cut i (t,t) = 0 := by simp [cut,radius_zero]
    apply Filter.Eventually.and
    · apply continuousAt_const.eventually_lt (hc.sub hr).continuousAt
      simpa [he,he'] using (hp i).1
    · apply (hc.add hr).continuousAt.eventually_lt continuousAt_const
      simpa [he,he'] using (hp i).2.1
  have hsep : (minpoly ℚ t).Separable := (minpoly.irreducible ht).separable
  obtain ⟨l,u,hl,hu,hrect,hsign⟩ := sign_bracket hsep (minpoly.aeval ℚ t) hg'
  refine ⟨⟨m,l,u,a,b⟩, ⟨by exact_mod_cast (hl.trans hu).le, ?_, fun i => ?_⟩,t,ht,hm,fun i => (ha i) ▸ (hg i).1⟩
  · simpa only [hm] using hsign
  · refine ⟨by simp only [ha,hm,hb,hk], ?_, ?_⟩
    · have h := (hrect i).1
      simp only [ctr,cut,← Rat.cast_sub,← radius_cast,← center_cast] at h
      exact_mod_cast h
    · have h := (hrect i).2
      simp only [ctr,cut,← Rat.cast_sub,← radius_cast,← center_cast] at h
      exact_mod_cast h
end BellEmbeddings.Algebraic


namespace BellEmbeddings.Algebraic.Raw
open Polynomial WordPoly
open scoped Polynomial

abbrev Poly := List Q
def word (l : Poly) : Word := l.map val
noncomputable def expr (l : Poly) : ℚ[X] := expression (word l)
def numEval (x : Q) (l : Poly) : Q := l.foldr (fun a q => add a (mul x q)) zero

@[simp] theorem val_numEval (x : Q) (l : Poly) : val (numEval x l) = (expr l).eval (val x) := by
  induction l with
  | nil => simp [numEval,expr,word,expression]
  | cons a t ih =>
    change val (add a (mul x (numEval x t))) = (C (val a) + X * expr t).eval (val x)
    simp [ih]

theorem raw_word_surj (p : Word) : ∃ r : Poly, word r = p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := val_surjective a
    exact ⟨s::r,by simp [word,hs,word] at hr ⊢; exact hr⟩

theorem raw_expr_surj (q : ℚ[X]) : ∃ r : Poly, expr r = q := by
  obtain ⟨p,hp⟩ := expression_surjective q
  obtain ⟨r,hr⟩ := raw_word_surj p
  exact ⟨r,by rw [expr,hr,hp]⟩

theorem natDegree_expr_le (l : Poly) : (expr l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [expr,expression,word]
  | cons a l ih =>
    change (C (val a) + X * expr l).natDegree ≤ l.length+1
    apply Polynomial.natDegree_add_le_of_degree_le _ _
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by simpa [add_comm] using Nat.succ_le_succ ih)

def intervalStep (c d a : Q) (b : Q×Q) : Q×Q :=
  (add a (mul c b.1), add (mul (absWord c) b.2) (mul d (add (absWord b.1) b.2)))
def ballEval (c d : Q) (l : Poly) : Q×Q := l.foldr (intervalStep c d) (zero,zero)
theorem ballEval_spec (c d : Q) (l : Poly) :
    val (ballEval c d l).1 = center (val c) (word l) ∧
    val (ballEval c d l).2 = radius (val c) (val d) (word l) := by
  induction l with
  | nil => simp [ballEval,word,center,radius]
  | cons a t ih =>
    change val (add a (mul c (ballEval c d t).1)) = _ ∧
      val (add (mul (absWord c) (ballEval c d t).2) (mul d (add (absWord (ballEval c d t).1) (ballEval c d t).2))) = _
    simp only [val_add,val_mul,val_abs,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

section
variable {A : Type*} [Primcodable A]
theorem prim_numEval {f : A → Q} {l : A → Poly} (hf : Primrec f) (hl : Primrec l) :
    Primrec fun a => numEval (f a) (l a) :=
  Primrec.list_foldr hl (Primrec.const zero) ((prim_add (Primrec.fst.comp Primrec.snd)
    (prim_mul (hf.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂)
theorem prim_ballEval {c d : A → Q} {l : A → Poly} (hc : Primrec c) (hd : Primrec d)
    (hl : Primrec l) : Primrec fun a => ballEval (c a) (d a) (l a) :=
  Primrec.list_foldr hl (Primrec.const (zero,zero))
    (((prim_add (Primrec.fst.comp Primrec.snd)
      (prim_mul (hc.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
    (prim_add (prim_mul (prim_abs (hc.comp Primrec.fst)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (prim_mul (hd.comp Primrec.fst)
        (prim_add (prim_abs (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))).to₂)
end
end BellEmbeddings.Algebraic.Raw


namespace BellEmbeddings.Algebraic.Raw
open Polynomial
open scoped Polynomial
variable {A : Type*} [Primcodable A]
/-- A compiled rational-polynomial expression. Its evaluator accepts rational
input words (so substitution is an actual operation), and its degree bound is
a total primitive recursive natural number. -/
structure Program (p : A → ℚ[X]) where
  degree : A → ℕ
  eval : A → Q → Q
  degree_pr : Primrec degree
  eval_pr : Primrec₂ eval
  degree_ok : ∀ a, (p a).natDegree ≤ degree a
  eval_ok : ∀ a x, val (eval a x) = (p a).eval (val x)

namespace Program
variable {p q : A → ℚ[X]}
def input (f : A → Poly) (hf : Primrec f) : Program (fun a => expr (f a)) where
  degree a := (f a).length
  eval a x := numEval x (f a)
  degree_pr := Primrec.list_length.comp hf
  eval_pr := (prim_numEval Primrec.snd (hf.comp Primrec.fst)).to₂
  degree_ok a := natDegree_expr_le _
  eval_ok a x := val_numEval _ _
def constant (c : Q) : Program (fun _ : A => C (val c)) where
  degree _ := 0
  eval _ _ := c
  degree_pr := Primrec.const _
  eval_pr := Primrec₂.const _
  degree_ok _ := by simp
  eval_ok _ _ := by simp

def sum (u : Program p) (v : Program q) : Program (fun a => p a + q a) where
  degree a := u.degree a + v.degree a
  eval a x := add (u.eval a x) (v.eval a x)
  degree_pr := Primrec.nat_add.comp u.degree_pr v.degree_pr
  eval_pr := (prim_add u.eval_pr v.eval_pr).to₂
  degree_ok a := Polynomial.natDegree_add_le_of_degree_le
    ((u.degree_ok a).trans (Nat.le_add_right _ _)) ((v.degree_ok a).trans (Nat.le_add_left _ _))
  eval_ok a x := by simp [u.eval_ok,v.eval_ok]
def product (u : Program p) (v : Program q) : Program (fun a => p a * q a) where
  degree a := u.degree a + v.degree a
  eval a x := mul (u.eval a x) (v.eval a x)
  degree_pr := Primrec.nat_add.comp u.degree_pr v.degree_pr
  eval_pr := (prim_mul u.eval_pr v.eval_pr).to₂
  degree_ok a := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (u.degree_ok a) (v.degree_ok a))
  eval_ok a x := by simp [u.eval_ok,v.eval_ok]
def negative (u : Program p) : Program (fun a => -p a) where
  degree := u.degree
  eval a x := opp (u.eval a x)
  degree_pr := u.degree_pr
  eval_pr := (prim_opp u.eval_pr).to₂
  degree_ok a := by simpa using u.degree_ok a
  eval_ok a x := by simp [u.eval_ok]
def substitute (u : Program p) (v : Program q) : Program (fun a => (p a).comp (q a)) where
  degree a := u.degree a * v.degree a
  eval a x := u.eval a (v.eval a x)
  degree_pr := Primrec.nat_mul.comp u.degree_pr v.degree_pr
  eval_pr := (u.eval_pr.comp Primrec.fst v.eval_pr).to₂
  degree_ok a := Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul (u.degree_ok a) (v.degree_ok a))
  eval_ok a x := by simp [u.eval_ok,v.eval_ok]

-- The later Mathlib name Primrec.list_all is absent on the 4.34.1 pin.
-- Same finite Bool-fold proof as Mathlib/Computability/Primrec/List (Apache-2.0).
private theorem primListAll {β : Type*} [Primcodable β]
    {l : A → List β} {test : A → β → Bool}
    (hl : Primrec l) (ht : Primrec₂ test) : Primrec fun a => (l a).all (test a) :=
  (Primrec.list_foldr hl (Primrec.const true) <|
    Primrec.to₂ <| Primrec.and.comp (ht.comp Primrec.fst <| Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).of_eq
    fun a => by dsimp; induction l a <;> simp [*]

def allZero (u : Program p) (a : A) : Bool :=
  (List.range (u.degree a+1)).all (fun n => eq (u.eval a (fromNat n)) zero)

theorem allZero_pr (u : Program p) : Primrec u.allZero :=
  primListAll (Primrec.list_range.comp (Primrec.succ.comp u.degree_pr))
    ((prim_eq (u.eval_pr.comp Primrec.fst (prim_fromNat Primrec.snd)) (Primrec.const zero)).to₂)

theorem allZero_spec (u : Program p) (a : A) : u.allZero a = true ↔ p a = 0 := by
  simp only [allZero,List.all_eq_true,List.mem_range,eq_spec,u.eval_ok,val_fromNat,val_zero]
  constructor
  · intro h
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p a)
      (f := fun i : Fin (u.degree a+1) => (i.val : ℚ))
    · intro i j h'; apply Fin.ext; change (i.val:ℚ) = (j.val:ℚ) at h'; exact_mod_cast h'
    · intro i; exact h _ i.isLt
    · simpa using Nat.lt_succ_of_le (u.degree_ok a)
  · intro h n _; simp [h]

/-- Genuine primitive recursive comparison, not classical decidability for
Mathlib's polynomial over exact reals. -/
def equals (u : Program p) (v : Program q) (a : A) : Bool :=
  (List.range (u.degree a+v.degree a+1)).all fun n => eq (u.eval a (fromNat n)) (v.eval a (fromNat n))
theorem equals_pr (u : Program p) (v : Program q) : Primrec (u.equals v) :=
  primListAll (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_add.comp u.degree_pr v.degree_pr)))
    ((prim_eq (u.eval_pr.comp Primrec.fst (prim_fromNat Primrec.snd))
      (v.eval_pr.comp Primrec.fst (prim_fromNat Primrec.snd))).to₂)
theorem equals_spec (u : Program p) (v : Program q) (a : A) :
    u.equals v a = true ↔ p a = q a := by
  simp only [equals,List.all_eq_true,List.mem_range,eq_spec,u.eval_ok,v.eval_ok,val_fromNat]
  constructor
  · intro h
    have ht : (u.sum v.negative).allZero a = true := by
      simp only [allZero,List.all_eq_true,List.mem_range,eq_spec,val_fromNat,val_zero]
      intro n hn
      rw [(u.sum v.negative).eval_ok]
      simp [h n hn]
    exact add_neg_eq_zero.mp (((u.sum v.negative).allZero_spec a).mp ht)
  · intro h n _; rw [h]
end Program
end BellEmbeddings.Algebraic.Raw


namespace BellEmbeddings.Algebraic.Raw
open Polynomial WordPoly
open scoped Polynomial
abbrev Entry := Poly × (Q × Q)
abbrev Input (n : ℕ) := Fin n → Entry
abbrev Pres (n : ℕ) := Poly × ((Q × Q) × ((Fin n → Poly) × (Fin n → Poly)))

noncomputable def decodeEntry (a : Entry) : Isolated := ⟨expr a.1, val a.2.1, val a.2.2⟩
def decodePres {n : ℕ} (a : Pres n) : Presentation (Fin n) where
  generator := word a.1
  lo := val a.2.1.1
  hi := val a.2.1.2
  coord i := word (a.2.2.1 i)
  quotient i := word (a.2.2.2 i)

theorem decodePres_surj {n : ℕ} (u : Presentation (Fin n)) : ∃ a, decodePres a = u := by
  obtain ⟨m,hm⟩ := raw_word_surj u.generator
  obtain ⟨l,hl⟩ := val_surjective u.lo
  obtain ⟨h,hh⟩ := val_surjective u.hi
  choose c hc using fun i => raw_word_surj (u.coord i)
  choose d hd using fun i => raw_word_surj (u.quotient i)
  refine ⟨⟨m,(l,h),c,d⟩,?_⟩
  cases u <;> simp_all [decodePres]

section
variable {A : Type*} [Primcodable A]
theorem finite_forall_pr {I : Type*} [Fintype I] {p : I → A → Prop} (h : ∀ i, PrimrecPred (p i)) :
    PrimrecPred fun a => ∀ i, p i a := by
  classical
  have hf (s : Finset I) : PrimrecPred (fun a => ∀ i ∈ s, p i a) := by
    induction s using Finset.induction with
    | empty => exact (Primrec.eq.comp (Primrec.const true) (Primrec.const true)).of_eq (by simp)
    | insert i s hi ih =>
      exact ((h i).and ih).of_eq fun a => by simp
  exact (hf Finset.univ).of_eq fun a => by simp

theorem lt_pred {f g : A → Q} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun a => val (f a) < val (g a)) :=
  (Primrec.eq.comp (prim_lt hf hg) (Primrec.const true)).of_eq (fun _ => lt_spec _ _)

theorem program_pred {p q : A → ℚ[X]} (s : Program p) (t : Program q) :
    PrimrecPred fun a => p a = q a :=
  (Primrec.eq.comp (s.equals_pr t) (Primrec.const true)).of_eq (fun _ => s.equals_spec t _)

theorem presentation_pr {n : ℕ} {d : A → Input n} {z : A → Pres n} (hd : Primrec d) (hz : Primrec z) :
    PrimrecPred fun a => (decodePres (z a)).checks (fun i => decodeEntry (d a i)) := by
  let m := fun a => (z a).1
  let l := fun a => (z a).2.1.1
  let h := fun a => (z a).2.1.2
  let g := fun (i : Fin n) a => (z a).2.2.1 i
  let k := fun (i : Fin n) a => (z a).2.2.2 i
  have pm : Primrec m := Primrec.fst.comp hz
  have pl : Primrec l := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hz))
  have ph : Primrec h := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hz))
  have pg (i : Fin n) : Primrec (g i) := Primrec.fin_app.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hz))) (Primrec.const i)
  have pk (i : Fin n) : Primrec (k i) := Primrec.fin_app.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hz))) (Primrec.const i)
  have pc (i : Fin n) : Primrec fun a => d a i := Primrec.fin_app.comp hd (Primrec.const i)
  have hlh : PrimrecPred fun a => val (l a) ≤ val (h a) :=
    (lt_pred ph pl).not.of_eq (fun _ => not_lt)
  have hsign := (lt_pred (prim_mul (prim_numEval pl pm) (prim_numEval ph pm)) (Primrec.const zero)).of_eq
    (q := fun a => (expr (m a)).eval (val (l a)) * (expr (m a)).eval (val (h a)) < 0)
    (fun _ => by simp)
  refine hlh.and (hsign.and (finite_forall_pr fun i => ?_))
  have hh := program_pred ((Program.input _ (Primrec.fst.comp (pc i))).substitute (Program.input _ (pg i)))
    ((Program.input _ pm).product (Program.input _ (pk i)))
  let b := fun a => ballEval (l a) (add (h a) (opp (l a))) (g i a)
  have pb : Primrec b := prim_ballEval pl (prim_add ph (prim_opp pl)) (pg i)
  have blo := lt_pred (Primrec.fst.comp (Primrec.snd.comp (pc i)))
    (prim_add (Primrec.fst.comp pb) (prim_opp (Primrec.snd.comp pb)))
  have bhi := lt_pred (prim_add (Primrec.fst.comp pb) (Primrec.snd.comp pb))
    (Primrec.snd.comp (Primrec.snd.comp (pc i)))
  refine hh.and ((blo.and bhi).of_eq (fun a => ?_))
  have hb := ballEval_spec (l a) (add (h a) (opp (l a))) (g i a)
  simp only [val_add,val_opp,← sub_eq_add_neg] at hb
  change (_ < val (add (b a).1 (opp (b a).2)) ∧ val (add (b a).1 (b a).2) < _) ↔ _
  simp only [val_add,val_opp,b,hb,← sub_eq_add_neg,hb.1,hb.2]
  rfl
end
end BellEmbeddings.Algebraic.Raw


namespace BellEmbeddings.Algebraic.Raw
open Polynomial
open scoped Polynomial
inductive Term (I : Type*) where
  | var : I → Term I
  | zero : Term I
  | one : Term I
  | plus : Term I → Term I → Term I
  | times : Term I → Term I → Term I
  | minus : Term I → Term I

def Term.run {I R : Type*} [CommRing R] (x : I → R) : Term I → R
  | .var i => x i
  | .zero => 0
  | .one => 1
  | .plus e d => e.run x + d.run x
  | .times e d => e.run x * d.run x
  | .minus e => -e.run x

theorem Term.run_map {I R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (x : I → R) (e : Term I) :
    h (e.run x) = e.run (fun i => h (x i)) := by induction e <;> simp [Term.run, *]

noncomputable def Term.compile {I A : Type*} [Primcodable A] {z : I → A → ℚ[X]}
    (v : ∀ i, Program (z i)) (e : Term I) : Program (fun a => e.run fun i => z i a) := by
  induction e with
  | var i => exact v i
  | zero =>
    simpa only [Term.run,val_zero,Polynomial.C_0] using (Program.constant (A := A) Raw.zero)
  | one =>
    simpa only [Term.run,val_fromNat,Nat.cast_one,Polynomial.C_1] using (Program.constant (A := A) (fromNat 1))
  | plus u v i j => exact i.sum j
  | times u v i j => exact i.product j
  | minus u i => exact i.negative

abbrev Cert (n : ℕ) := Pres n × (Bool × (Poly × Poly))
noncomputable def polyTerm {n : ℕ} (e : Term (Fin n)) (z : Pres n) : ℚ[X] :=
  e.run (fun i => expr (z.2.2.1 i))
noncomputable def accepted {n : ℕ} (e : Term (Fin n)) (v : Input n × Cert n) : Prop :=
  (decodePres v.2.1).checks (fun i => decodeEntry (v.1 i)) ∧
    if v.2.2.1 then polyTerm e v.2.1 = expr v.2.1.1 * expr v.2.2.2.1
    else expr v.2.2.2.1 * expr v.2.1.1 + expr v.2.2.2.2 * polyTerm e v.2.1 = 1

theorem accepted_pr {n : ℕ} (e : Term (Fin n)) : PrimrecPred (accepted e) := by
  let A := Input n × Cert n
  let z (v : A) := v.2.1
  have pz : Primrec z := Primrec.fst.comp Primrec.snd
  have po : Primrec (fun v : A => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let left : Program (fun v : A => polyTerm e (z v)) := e.compile (fun i => Program.input
    (fun v => (z v).2.2.1 i) (Primrec.fin_app.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pz))) (Primrec.const i)))
  let M := Program.input (fun v : A => (z v).1) (Primrec.fst.comp pz)
  let U := Program.input (fun v : A => v.2.2.2.1) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  let V := Program.input (fun v : A => v.2.2.2.2) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have ht := program_pred left (M.product U)
  have hf := program_pred ((U.product M).sum (V.product left)) (Program.constant (fromNat 1))
  have hpos := Primrec.eq.comp po (Primrec.const true)
  refine (presentation_pr Primrec.fst pz).and ((hpos.and ht).or ((hpos.not).and hf) |>.of_eq fun a => ?_)
  cases hb : a.2.2.1 <;> simp [hb,val_fromNat,z]

theorem accepted_sound {n : ℕ} (e : Term (Fin n)) (c : Input n) (s : Cert n) (p : Fin n → ℝ)
    (hp : ∀ i, (decodeEntry (c i)).rep (p i)) (hs : accepted e (c,s)) :
    s.2.1 = true ↔ e.run p = 0 := by
  obtain ⟨t,ht,hg⟩ := Presentation.checks_sound (decodePres s.1) _ p hp hs.1
  change Polynomial.aeval t (expr s.1.1) = 0 at ht
  have hg' : (fun i => Polynomial.aeval t (expr (s.1.2.2.1 i))) = p := funext hg
  have he : Polynomial.aeval t (polyTerm e s.1) = e.run p :=
    (e.run_map ((Polynomial.aeval t : ℚ[X] →ₐ[ℚ] ℝ).toRingHom) (fun i => expr (s.1.2.2.1 i))).trans (congrArg (fun f => e.run f) hg')
  have hx := hs.2
  cases h : s.2.1 with
  | true =>
    simp only [h,if_true] at hx
    have hm := congrArg (Polynomial.aeval t) hx
    simpa [ht,he] using hm
  | false =>
    simp only [h,Bool.false_eq_true,if_false] at hx
    constructor
    · intro hb; contradiction
    · intro heq
      have hm := congrArg (Polynomial.aeval t) hx
      simp [ht,he,heq] at hm

theorem accepted_complete {n : ℕ} (e : Term (Fin n)) (c : Input n) (p : Fin n → ℝ)
    (hp : ∀ i, (decodeEntry (c i)).rep (p i)) : ∃ s : Cert n, accepted e (c,s) := by
  classical
  obtain ⟨s,hs,t,ht,hm,hg⟩ := exists_checked_presentation (fun i => decodeEntry (c i)) p hp
  obtain ⟨v,rfl⟩ := decodePres_surj s
  have em : expr v.1 = minpoly ℚ t := hm
  have he : Polynomial.aeval t (polyTerm e v) = e.run p :=
    (e.run_map ((Polynomial.aeval t : ℚ[X] →ₐ[ℚ] ℝ).toRingHom) (fun i => expr (v.2.2.1 i))).trans (congrArg (fun f => e.run f) (funext hg))
  by_cases hz : e.run p = 0
  · obtain ⟨k,hk⟩ := minpoly.dvd_iff.mpr (he.trans hz)
    obtain ⟨w,hw⟩ := raw_expr_surj k
    exact ⟨(v,true,w,[]),hs,by simpa only [if_true,em,hw] using hk⟩
  · have hcop : IsCoprime (minpoly ℚ t) (polyTerm e v) :=
      (minpoly.irreducible ht).coprime_iff_not_dvd.mpr (fun h => hz (he.symm.trans (minpoly.dvd_iff.mp h)))
    obtain ⟨a,b,hab⟩ := hcop
    obtain ⟨x,hx⟩ := raw_expr_surj a
    obtain ⟨y,hy⟩ := raw_expr_surj b
    exact ⟨(v,false,x,y),hs,by simpa only [Bool.false_eq_true,if_false,em,hx,hy] using hab⟩

end BellEmbeddings.Algebraic.Raw


namespace BellEmbeddings.Algebraic.Raw
/-- Dovetail over encodings of certificates. Inhabited default decodes cause
only duplicate candidates, never a false answer. -/
theorem search_machine {C W : Type*} [Primcodable C] [Primcodable W] [Inhabited W]
    (good : C × W → Prop) (hg : PrimrecPred good) (out : W → Bool) (ho : Primrec out) :
    ∃ f : C → Part Bool, Partrec f ∧ ∀ c, (∃ s, good (c,s)) →
      ∃ b ∈ f c, ∃ s, good (c,s) ∧ out s = b := by
  let dec : ℕ → W := fun k => (Encodable.decode k).getD default
  have pd : Primrec dec := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  let G (u : C×ℕ) := good (u.1,dec u.2)
  have hr : PrimrecPred G := hg.comp (Primrec.fst.pair (pd.comp Primrec.snd))
  letI : DecidablePred G := hr.choose
  let search (c:C) (k:ℕ) : Option Bool := if G (c,k) then some (out (dec k)) else none
  have hsr : Primrec₂ search := (Primrec.ite hr
    (Primrec.option_some.comp (ho.comp (pd.comp Primrec.snd))) (Primrec.const none)).to₂
  refine ⟨fun c => Nat.rfindOpt (search c),Partrec.rfindOpt hsr.to_comp, ?_⟩
  rintro c ⟨s,hs⟩
  have hd : dec (Encodable.encode s) = s := by simp [dec]
  have hx : G (c,Encodable.encode s) := by change good (c,dec (Encodable.encode s)); rwa [hd]
  have hdom : (Nat.rfindOpt (search c)).Dom := Nat.rfindOpt_dom.mpr
    ⟨Encodable.encode s,out s,by simp [search,hx,hd]⟩
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨k,hk⟩ := Nat.rfindOpt_spec hb
  by_cases h : G (c,k)
  · exact ⟨b,hb,dec k,h,by simpa [search,h,eq_comm] using hk⟩
  · simp [search,h] at hk

theorem term_machine {n : ℕ} (e : Term (Fin n)) :
    ∃ f : Input n → Part Bool, Partrec f ∧ ∀ c p, (∀ i, (decodeEntry (c i)).rep (p i)) →
      ∃ b ∈ f c, (b = true ↔ e.run p = 0) := by
  obtain ⟨f,hf,hfull⟩ := search_machine (accepted e) (accepted_pr e) (fun s : Cert n => s.2.1)
    (Primrec.fst.comp Primrec.snd)
  refine ⟨f,hf,?_⟩
  intro c p hp
  obtain ⟨b,hb,s,hs,hout⟩ := hfull c (accepted_complete e c p hp)
  exact ⟨b,hb,hout ▸ (accepted_sound e c s p hp hs)⟩
end BellEmbeddings.Algebraic.Raw


namespace BellEmbeddings.Algebraic.Raw
open scoped BigOperators
namespace Term
def sumList {I J : Type*} (t : J → Term I) : List J → Term I
  | [] => .zero
  | j::u => .plus (t j) (sumList t u)
theorem run_sumList {I J K : Type*} [CommRing K] (x : I → K) (t : J → Term I) (s : List J) :
    (sumList t s).run x = (s.map (fun j => (t j).run x)).sum := by
  induction s <;> simp [sumList,run, *]
noncomputable def sumSet {I J : Type*} (s : Finset J) (t : J → Term I) := sumList t s.toList
theorem run_sumSet {I J K : Type*} [CommRing K] (x : I → K) (s : Finset J) (t : J → Term I) :
    (sumSet s t).run x = ∑ j ∈ s, (t j).run x :=
  (run_sumList x t _).trans (Finset.sum_map_toList s _)
end Term
section
variable {V S : Type*} [Fintype V] [DecidableEq V] [DecidableEq S]
variable {O : V → Type*} [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]
variable {n : ℕ} (e : Outcomes O ≃ Fin n)

noncomputable def cylinderTerm (D : Finset V) (x : Outcomes O) : Term (Fin n) :=
  Term.sumSet (Finset.univ.filter (fun y => Forest.agrees D y x)) (fun y => .var (e y))

theorem run_cylinderTerm (p : Fin n → ℝ) (D : Finset V) (x : Outcomes O) :
    (cylinderTerm e D x).run p = Forest.cylinderMass (fun y => p (e y)) D x := by
  classical
  simp only [cylinderTerm,Term.run_sumSet,Term.run,Finset.sum_filter, Forest.cylinderMass]

abbrev MinorIndex (O : V → Type*) := (Finset V × Finset V) × Outcomes O
noncomputable def minorTerm (r : MinorIndex O) : Term (Fin n) :=
  .plus (cylinderTerm e (r.1.1 ∪ r.1.2) r.2)
    (.minus (.times (cylinderTerm e r.1.1 r.2) (cylinderTerm e r.1.2 r.2)))

noncomputable def checkTerm (row : V → Finset S) : Term (Fin n) := by
  classical
  exact Term.sumSet (Finset.univ.filter fun j : MinorIndex O => Forest.sourceSeparated row j.1.1 j.1.2)
    (fun j => .times (minorTerm e j) (minorTerm e j))

theorem run_checkTerm (row : V → Finset S) (p : Fin n → ℝ) :
    (checkTerm e row).run p = 0 ↔ Forest.separationEquations row (fun i => p (e i)) := by
  classical
  simp only [checkTerm,Term.run_sumSet,Term.run]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mul_self_eq_zero,minorTerm,
    Term.run,run_cylinderTerm,add_neg_eq_zero]
  exact ⟨fun h A W hw x => h ((A,W),x) hw, fun h j hj => h j.1.1 j.1.2 hj j.2⟩

def represents (c : Input n) (p : Outcomes O → ℝ) : Prop :=
  ∀ x, (decodeEntry (c (e x))).rep (p x)

theorem represents_unique {c : Input n} {p q : Outcomes O → ℝ}
    (hp : represents e c p) (hq : represents e c q) : q=p :=
  funext fun i => Isolated.rep_unique (hp i) (hq i)

end
section
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {O : V → Type*} [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)]
variable {n : ℕ} (e : Outcomes O ≃ Fin n)

/-- Positive algorithmic direction of the classification, on the *original*
network. The only input promise is a probability table specified entry by
entry by noncanonical rational polynomials and rational isolating intervals.
It returns membership in the actual closure of finite-dimensional laws. -/
theorem laminar_closure_membership_machine (H : Network V S) (hl : H.reduced.Laminar) :
    ∃ f : Input n → Part Bool, Partrec f ∧ ∀ c p, represents e c p → IsTable p →
      ∃ b ∈ f c, (b = true ↔ p ∈ closure (QH H O)) := by
  obtain ⟨f,hf,hr⟩ := term_machine (checkTerm e H.row)
  refine ⟨f,hf,?_⟩
  intro c p hrep htable
  let q (i : Fin n) := p (e.symm i)
  have hq (i : Fin n) : (decodeEntry (c i)).rep (q i) := by
    simpa [q] using hrep (e.symm i)
  obtain ⟨b,hb,hz⟩ := hr c q hq
  refine ⟨b,hb,hz.trans ?_⟩
  rw [run_checkTerm, (Forest.raw_laminar_quantum_closed H hl O).closure_eq,
    (Forest.raw_forest_simulation.{0} H hl O).2.2]
  change Forest.separationEquations H.row (fun i => p (e.symm (e i))) ↔ IsTable p ∧ Forest.separationEquations H.row p
  simp [htable]

/-- Logical promise-problem formulation, definitionally the manuscript
classification's DecidesOn relation (code in Classification.lean). -/
theorem laminar_closure_membership_decidesOn (H : Network V S) (hl : H.reduced.Laminar) :
    ∃ f : Input n → Part Bool, Partrec f ∧ ∀ c,
      (∃ p, represents e c p ∧ IsTable p) →
      ∃ b ∈ f c, (b = true ↔ ∃ p, represents e c p ∧ p ∈ closure (QH H O)) := by
  obtain ⟨f,hf,h⟩ := laminar_closure_membership_machine e H hl
  refine ⟨f,hf,?_⟩
  rintro c ⟨p,hh,hp⟩
  obtain ⟨b,hb,hiff⟩ := h c p hh hp
  refine ⟨b,hb,hiff.trans ⟨fun hm => ⟨p,hh,hm⟩,?_⟩⟩
  rintro ⟨q,hq,hm⟩
  exact (represents_unique e hh hq) ▸ hm
end
end BellEmbeddings.Algebraic.Raw


namespace BellEmbeddings.Algebraic.Raw
open Polynomial Set Filter
open scoped Polynomial Topology

theorem decodeEntry_surjective (c : Isolated) : ∃ a : Entry, decodeEntry a = c := by
  obtain ⟨m,hm⟩ := raw_expr_surj c.poly
  obtain ⟨l,hl⟩ := val_surjective c.lo
  obtain ⟨h,hh⟩ := val_surjective c.hi
  exact ⟨(m,l,h),by cases c; simp_all [decodeEntry]⟩

/-- Ordinary isolated-root words represent all real algebraic numbers, and no
transcendental. Endpoints may be chosen strictly away from the selected root
without making the input polynomial squarefree or primitive. -/
theorem exists_isolated_iff (x : ℝ) :
    (∃ a : Entry, (decodeEntry a).rep x) ↔ IsAlgebraic ℚ x := by
  constructor
  · rintro ⟨a,ha⟩; exact Isolated.rep_algebraic ha
  · rintro ⟨m,hm,hx⟩
    let f := m.map (algebraMap ℚ ℝ)
    have hfin : ({y : ℝ | f.IsRoot y} \ {x} : Set ℝ).Finite :=
      (Polynomial.finite_setOf_isRoot (Polynomial.map_ne_zero hm)).sdiff
    have ho : ∀ᶠ y in 𝓝 x, y ∉ ({y : ℝ | f.IsRoot y} \ {x} : Set ℝ) :=
      hfin.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp ho
    obtain ⟨l,hl,hlx⟩ := exists_rat_btwn (show x-δ < x by linarith)
    obtain ⟨u,hux,hu⟩ := exists_rat_btwn (show x < x+δ by linarith)
    obtain ⟨a,ha⟩ := decodeEntry_surjective (Isolated.mk m l u)
    refine ⟨a,ha ▸ ⟨hlx,hux,hx,?_⟩⟩
    intro y hly hyu hy
    change (l:ℝ) < y at hly
    change y < (u:ℝ) at hyu
    by_contra hn
    have hdist : dist y x < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    apply hball hdist
    exact ⟨by simpa [f,IsRoot.def,eval_map_algebraMap] using hy,hn⟩

/-- The input domain of the algorithm is not a proper subclass of algebraic
tables and does not require joint number-field data to be supplied. -/
theorem exists_represents_iff {V : Type*} {O : V → Type*} {n : ℕ}
    (e : Outcomes O ≃ Fin n) (p : Outcomes O → ℝ) :
    (∃ c : Input n, represents e c p) ↔ ∀ i, IsAlgebraic ℚ (p i) := by
  constructor
  · rintro ⟨c,hc⟩ i
    exact (exists_isolated_iff _).mp ⟨_,hc i⟩
  · intro hp
    choose a ha using (fun i => (exists_isolated_iff _).mpr (hp i))
    refine ⟨fun i => a (e.symm i),?_⟩
    intro i; simpa using ha i
end BellEmbeddings.Algebraic.Raw
