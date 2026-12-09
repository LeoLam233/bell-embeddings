import BellEmbeddings.Model
import BellEmbeddings.Readout
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Quantitative part of the crossing construction

We work with literal real-valued tables. No finiteness of the hidden variables is
required for the coupling estimate: the finite type indexing its array is the
joint output alphabet, not a hidden sample space. The last estimate combines the
one-share error bounds with the price of replacing the setting marginal.
-/

namespace BellEmbeddings.Crossing

open Finset

noncomputable section

variable {I J U V X Y A B : Type*}

/-- Total variation, in the convention of the paper (half of the finite ℓ¹ norm). -/
def tv [Fintype I] (p q : I → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

theorem tv_nonneg [Fintype I] (p q : I → ℝ) : 0 ≤ tv p q := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (by norm_num)

@[simp] theorem tv_self [Fintype I] (p : I → ℝ) : tv p p = 0 := by simp [tv]

theorem tv_comm [Fintype I] (p q : I → ℝ) : tv p q = tv q p := by
  simp only [tv, abs_sub_comm (p _) (q _)]

theorem tv_triangle [Fintype I] (p q r : I → ℝ) :
    tv p r ≤ tv p q + tv q r := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => abs_sub_le (p i) (q i) (r i))
  rw [Finset.sum_add_distrib] at h
  unfold tv
  linarith

/-- Push forward an array along a deterministic reporting rule. -/
def push [Fintype I] [DecidableEq J] (f : I → J) (p : I → ℝ) (j : J) : ℝ :=
  ∑ i, if f i = j then p i else 0

/-- A finite deterministic marginal, including dropping any number of coordinates,
cannot increase total variation. -/
theorem tv_push_le [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (p q : I → ℝ) : tv (push f p) (push f q) ≤ tv p q := by
  classical
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ∑ j, |push f p j - push f q j|
        = ∑ j, |∑ i, (if f i = j then p i - q i else 0)| := by
          apply Finset.sum_congr rfl
          intro j _
          congr 1
          unfold push
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          split <;> simp_all
    _ ≤ ∑ j, ∑ i, |(if f i = j then p i - q i else 0)| := by
          apply Finset.sum_le_sum
          intro j _
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |p i - q i| := by
          rw [Finset.sum_comm]
          simp [apply_ite]

theorem push_comp [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq U]
    (g : J → U) (f : I → J) (p : I → ℝ) :
    push g (push f p) = push (g ∘ f) p := by
  classical
  funext u
  unfold push
  calc
    (∑ j, if g j = u then ∑ i, (if f i = j then p i else 0) else 0)
        = ∑ j, ∑ i, (if g j = u then (if f i = j then p i else 0) else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          split <;> simp_all
    _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          have he : ∀ j, (if g j = u then (if f i = j then p i else 0) else 0) =
              (if f i = j then (if (g ∘ f) i = u then p i else 0) else 0) := by
            intro j
            by_cases h : f i = j
            · subst j; simp
            · simp [h]
          simp [he]

@[simp] theorem push_id [Fintype I] [DecidableEq I] (p : I → ℝ) :
    push id p = p := by
  funext i
  simp [push]

/-- An encoding with a deterministic decoder is an exact isometry. -/
theorem tv_push_of_leftInverse [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I → J) (d : J → I) (h : Function.LeftInverse d e) (p q : I → ℝ) :
    tv (push e p) (push e q) = tv p q := by
  apply le_antisymm (tv_push_le e p q)
  have hcomp : d ∘ e = id := funext h
  have h' := tv_push_le d (push e p) (push e q)
  simpa only [push_comp, hcomp, push_id] using h'

/-- Total mass is unchanged by a deterministic reporting rule. -/
theorem sum_push [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (p : I → ℝ) : ∑ j, push f p j = ∑ i, p i := by
  classical
  unfold push
  rw [Finset.sum_comm]
  simp

/-- Difference of the probabilities of any event is at most total variation.
Only equality of the two total masses is needed. -/
theorem event_le_tv [Fintype I] (f : I → Bool) (p q : I → ℝ)
    (hm : (∑ i, p i) = ∑ i, q i) :
    |push f p true - push f q true| ≤ tv p q := by
  have hs : ∑ j, push f p j = ∑ j, push f q j := by simpa only [sum_push] using hm
  rw [Fintype.sum_bool, Fintype.sum_bool] at hs
  have hfalse : push f p false - push f q false = -(push f p true - push f q true) := by linarith
  have he : tv (push f p) (push f q) = |push f p true - push f q true| := by
    simp only [tv, Fintype.sum_bool, hfalse, abs_neg]
    ring
  rw [← he]
  exact tv_push_le _ _ _

theorem tv_eq_zero_iff [Fintype I] (p q : I → ℝ) : tv p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold tv at h
    funext i
    have hi : |p i - q i| ≤ ∑ j, |p j - q j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (p j - q j)) (Finset.mem_univ i)
    have hz : |p i - q i| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · rintro rfl; simp

/-- At a single coupled outcome, changing the reported point costs zero if the
reports agree, and twice the atomic weight in the ℓ¹ norm otherwise. -/
private theorem atom_cost [Fintype J] [DecidableEq J] (i j : J) (t : ℝ) (ht : 0 ≤ t) :
    (∑ z : J, |(if i = z then t else 0) - (if j = z then t else 0)|) =
      if i = j then 0 else 2 * t := by
  classical
  by_cases h : i = j
  · subst j
    simp
  · rw [ite_eq_right h]
    have point : ∀ z : J, |(if i = z then t else 0) - (if j = z then t else 0)| =
        (if i = z then t else 0) + (if j = z then t else 0) := by
      intro z
      by_cases hiz : i = z
      · subst z
        simp [Ne.symm h, abs_of_nonneg ht]
      · by_cases hjz : j = z
        · subst z
          simp [h, abs_of_nonneg ht]
        · simp [hiz, hjz]
    simp_rw [point]
    rw [Finset.sum_add_distrib]
    simp [two_mul]

/-- Coupling inequality on the finite joint output array. Hidden source spaces need
not themselves be finite. No normalization is required of the nonnegative weights. -/
theorem tv_coupled [Fintype I] [Fintype J] [DecidableEq J] (f g : I → J)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    tv (push f w) (push g w) ≤ ∑ i, if f i = g i then 0 else w i := by
  classical
  unfold tv
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    ∑ j, |push f w j - push g w j|
        = ∑ j, |∑ i, ((if f i = j then w i else 0) - (if g i = j then w i else 0))| := by
          simp only [push, Finset.sum_sub_distrib]
    _ ≤ ∑ j, ∑ i, |(if f i = j then w i else 0) - (if g i = j then w i else 0)| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, if f i = g i then 0 else 2 * w i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => atom_cost (f i) (g i) (w i) (hw i)
    _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          split <;> simp_all [mul_comm]

/-- Changing two coordinates of the same coupled sample, leaving all other
coordinates unchanged, costs at most the sum of the two disagreement masses. -/
theorem tv_two_settings [Fintype I] [Fintype X] [Fintype Y] [Fintype A]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (x x' : I → X) (y y' : I → Y) (a : I → A) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    tv (push (fun i => ((x i, y i), a i)) w) (push (fun i => ((x' i, y' i), a i)) w) ≤
      (∑ i, if x i = x' i then 0 else w i) + (∑ i, if y i = y' i then 0 else w i) := by
  classical
  refine (tv_coupled _ _ _ hw).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : x i = x' i <;> by_cases hy : y i = y' i <;> simp [hx, hy, hw i]

/-- The precise local output alphabet. A function from a false membership/equality
proposition supplies its unique empty tuple; a true one supplies exactly one label. -/
abbrev Output [DecidableEq V] (S T : Finset V) (u v w : V) (X Y A B : Type*) :=
  ((w ∈ S → X) × (w ∈ T → Y)) × ((w = u → A) × (w = v → B))

def encodeTuple [DecidableEq V] (S T : Finset V) (u v : V) (z : (X × Y) × (A × B))
    (w : V) : Output S T u v w X Y A B :=
  ((fun _ => z.1.1, fun _ => z.1.2), (fun _ => z.2.1, fun _ => z.2.2))

def decodeTuple [DecidableEq V] (S T : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ T)
    (out : ∀ w, Output S T u v w X Y A B) : (X × Y) × (A × B) :=
  (((out u).1.1 hu, (out v).1.2 hv), ((out u).2.1 rfl, (out v).2.2 rfl))

theorem decode_encode [DecidableEq V] (S T : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ T) :
    Function.LeftInverse
      (decodeTuple (X := X) (Y := Y) (A := A) (B := B) S T u v hu hv)
      (encodeTuple S T u v) := by
  intro z
  rfl

/-- An input law extended by the conditional table of answers. -/
def joint (π : I → ℝ) (P : I → J → ℝ) (z : I × J) : ℝ := π z.1 * P z.1 z.2

/-- Full support, rather than an assumption on the target behavior, makes the
weighted distance separate all setting rows. -/
theorem weighted_tv_eq_zero_iff [Fintype I] [Fintype J] (π : I → ℝ)
    (hπ : ∀ i, 0 < π i) (P Q : I → J → ℝ) :
    tv (joint π P) (joint π Q) = 0 ↔ P = Q := by
  rw [tv_eq_zero_iff]
  constructor
  · intro h
    funext i j
    exact mul_left_cancel₀ (ne_of_gt (hπ i)) (congrFun h (i, j))
  · rintro rfl
    rfl

/-- Formula (4.2) for the full input-weighted Bell table. -/
theorem weighted_tv_formula [Fintype I] [Fintype J] (π : I → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (P Q : I → J → ℝ) :
    tv (joint π P) (joint π Q) = (∑ i, ∑ j, π i * |P i j - Q i j|) / 2 := by
  simp only [tv, Fintype.sum_prod_type, joint, ← mul_sub, abs_mul, abs_of_nonneg (hπ _)]

/-- Changing only an input law changes its joint by exactly the same total variation,
even for inputs of probability zero. -/
theorem tv_joint_same [Fintype I] [Fintype J] (π π' : I → ℝ) (Q : I → J → ℝ)
    (hq : ∀ i j, 0 ≤ Q i j) (hs : ∀ i, ∑ j, Q i j = 1) :
    tv (joint π Q) (joint π' Q) = tv π π' := by
  unfold tv
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [joint, ← sub_mul, abs_mul, abs_of_nonneg (hq _ _), ← Finset.mul_sum, hs, mul_one]

def prodLaw (μ : X → ℝ) (ν : Y → ℝ) (s : X × Y) : ℝ := μ s.1 * ν s.2

theorem tv_prod_left [Fintype X] [Fintype Y] (μ μ' : X → ℝ) (ν : Y → ℝ)
    (hn : ∀ y, 0 ≤ ν y) (hs : ∑ y, ν y = 1) :
    tv (prodLaw μ ν) (prodLaw μ' ν) = tv μ μ' :=
  tv_joint_same μ μ' (fun _ y => ν y) (fun _ y => hn y) (fun _ => hs)

theorem tv_prod_right [Fintype X] [Fintype Y] (μ : X → ℝ) (ν ν' : Y → ℝ)
    (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1) :
    tv (prodLaw μ ν) (prodLaw μ ν') = tv ν ν' := by
  unfold tv
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [prodLaw, ← mul_sub, abs_mul, abs_of_nonneg (hn _), ← Finset.mul_sum,
    ← Finset.sum_mul, hs, one_mul]

/-- Change a product input law one marginal at a time. -/
theorem tv_prod_le [Fintype X] [Fintype Y] (μ μ' : X → ℝ) (ν ν' : Y → ℝ)
    (hn : ∀ y, 0 ≤ ν y) (hs : ∑ y, ν y = 1)
    (hm : ∀ x, 0 ≤ μ' x) (ht : ∑ x, μ' x = 1) :
    tv (prodLaw μ ν) (prodLaw μ' ν') ≤ tv μ μ' + tv ν ν' := by
  calc
    _ ≤ tv (prodLaw μ ν) (prodLaw μ' ν) + tv (prodLaw μ' ν) (prodLaw μ' ν') :=
      tv_triangle _ _ _
    _ = _ := by rw [tv_prod_left _ _ _ hn hs, tv_prod_right _ _ _ hm ht]

/-- The numerical last step of the robust inverse. Here the coupled readout experiment
has joint distribution `joint (prodLaw μhat νhat) Q`; the existence and physical
realization of that experiment are not asserted by this numerical lemma. -/
theorem robust_reweight [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (μ μhat : X → ℝ) (ν νhat : Y → ℝ)
    (P Q : (X × Y) → (A × B) → ℝ) (ε : ℝ) (k l : ℕ)
    (hμhat : ∀ x, 0 ≤ μhat x) (hμhat₁ : ∑ x, μhat x = 1)
    (hν : ∀ y, 0 ≤ ν y) (hν₁ : ∑ y, ν y = 1)
    (hQ : ∀ s a, 0 ≤ Q s a) (hQ₁ : ∀ s, ∑ a, Q s a = 1)
    (hμ : tv μ μhat ≤ ε) (hνerr : tv ν νhat ≤ ε)
    (hcoup : tv (joint (prodLaw μhat νhat) Q) (joint (prodLaw μ ν) P)
                ≤ ((k : ℝ) + l - 1) * ε) :
    tv (joint (prodLaw μ ν) P) (joint (prodLaw μ ν) Q) ≤ ((k : ℝ) + l + 1) * ε := by
  have hprod := tv_prod_le μ μhat ν νhat hν hν₁ hμhat hμhat₁
  have htri := tv_triangle (joint (prodLaw μ ν) Q) (joint (prodLaw μhat νhat) Q)
    (joint (prodLaw μ ν) P)
  rw [tv_joint_same _ _ _ hQ hQ₁] at htri
  rw [tv_comm]
  nlinarith


/-- Independent sampling of answers to every counterfactual setting, used only
after the ordinary Bell latent variable has been fixed. -/
def responseWeight [Fintype X] (K : X → A → ℝ) (f : X → A) : ℝ :=
  ∏ x, K x (f x)

theorem sum_responseWeight [Fintype X] [Fintype A] [DecidableEq X]
    (K : X → A → ℝ) (hK : ∀ x, ∑ a, K x a = 1) :
    (∑ f, responseWeight K f) = 1 := by
  classical
  simp only [responseWeight, ← Fintype.prod_sum, hK, Finset.prod_const_one]

theorem marginal_responseWeight [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
    (K : X → A → ℝ) (hK : ∀ x, ∑ a, K x a = 1) (x : X) (a : A) :
    (∑ f, if f x = a then responseWeight K f else 0) = K x a := by
  classical
  let K' : X → A → ℝ := fun i j => if i = x ∧ j ≠ a then 0 else K i j
  have hsel (f : X → A) :
      (if f x = a then responseWeight K f else 0) = ∏ i, K' i (f i) := by
    by_cases h : f x = a
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = x
      · subst i; simp [K', h]
      · simp [K', hi]
    · rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [K', h])).symm
  have hrow (i : X) : (∑ j, K' i j) = if i = x then K x a else 1 := by
    by_cases h : i = x
    · subst i
      simp [K', ite_not]
    · simp [K', h, hK]
  simp_rw [hsel]
  rw [← Fintype.prod_sum]
  simp_rw [hrow]
  simp

def pairWeight [Fintype X] [Fintype Y] (K : X → A → ℝ) (L : Y → B → ℝ)
    (f : (X → A) × (Y → B)) : ℝ := responseWeight K f.1 * responseWeight L f.2

theorem pairWeight_table [Fintype X] [Fintype A] [DecidableEq X]
    [Fintype Y] [Fintype B] [DecidableEq Y]
    (K : X → A → ℝ) (L : Y → B → ℝ)
    (hK : ∀ x a, 0 ≤ K x a) (hL : ∀ y b, 0 ≤ L y b)
    (hK₁ : ∀ x, ∑ a, K x a = 1) (hL₁ : ∀ y, ∑ b, L y b = 1) :
    (∀ f, 0 ≤ pairWeight K L f) ∧ (∑ f, pairWeight K L f) = 1 := by
  constructor
  · intro f
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hK i _) (Finset.prod_nonneg fun i _ => hL i _)
  · simp only [Fintype.sum_prod_type, pairWeight, ← Finset.mul_sum, sum_responseWeight _ hL₁,
      mul_one, sum_responseWeight _ hK₁]

theorem pairWeight_answer [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
    [Fintype Y] [Fintype B] [DecidableEq Y] [DecidableEq B]
    (K : X → A → ℝ) (L : Y → B → ℝ)
    (hK : ∀ x, ∑ a, K x a = 1) (hL : ∀ y, ∑ b, L y b = 1) (x : X) (y : Y) (a : A) (b : B) :
    (∑ f : (X → A) × (Y → B), if f.1 x = a ∧ f.2 y = b then pairWeight K L f else 0) =
      K x a * L y b := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ f : X → A, ∑ g : Y → B,
          (if f x = a then responseWeight K f else 0) *
          (if g y = b then responseWeight L g else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        apply Finset.sum_congr rfl
        intro g _
        by_cases hf : f x = a <;> by_cases hg : g y = b <;> simp [hf, hg, pairWeight]
    _ = _ := by
        simp only [← Finset.mul_sum, marginal_responseWeight L hL, ← Finset.sum_mul,
          marginal_responseWeight K hK]

open MeasureTheory in
/-- Arbitrary measurable shared randomness and stochastic local responses are a
genuine finite convex mixture of deterministic pairs (R3 §4). No regular
conditional probabilities or finite hidden-variable hypothesis is used. -/
theorem integral_deterministic_mixture
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
    [Fintype Y] [Fintype B] [DecidableEq Y] [DecidableEq B]
    (K : Ω → X → A → ℝ) (L : Ω → Y → B → ℝ)
    (hmK : ∀ x a, Measurable (fun z => K z x a)) (hmL : ∀ y b, Measurable (fun z => L z y b))
    (hK : ∀ z x a, 0 ≤ K z x a) (hL : ∀ z y b, 0 ≤ L z y b)
    (hK₁ : ∀ z x, ∑ a, K z x a = 1) (hL₁ : ∀ z y, ∑ b, L z y b = 1) :
    ∃ w : (X → A) × (Y → B) → ℝ, (∀ f, 0 ≤ w f) ∧ (∑ f, w f) = 1 ∧
      ∀ x y a b, (∫ z, K z x a * L z y b ∂ρ) =
        ∑ f, if f.1 x = a ∧ f.2 y = b then w f else 0 := by
  classical
  let W (f : (X → A) × (Y → B)) (z : Ω) := pairWeight (K z) (L z) f
  have Wtab (z : Ω) : (∀ f, 0 ≤ W f z) ∧ (∑ f, W f z) = 1 :=
    pairWeight_table _ _ (hK z) (hL z) (hK₁ z) (hL₁ z)
  have Wies (f : (X → A) × (Y → B)) : Integrable (W f) ρ := by
    have hm : Measurable (W f) := by
      exact (Finset.measurable_prod Finset.univ (fun i _ => hmK i (f.1 i))).mul
        (Finset.measurable_prod Finset.univ (fun j _ => hmL j (f.2 j)))
    apply (integrable_const (μ := ρ) (1 : ℝ)).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg ((Wtab z).1 f)]
    rw [← (Wtab z).2]
    exact Finset.single_le_sum (fun i _ => (Wtab z).1 i) (Finset.mem_univ f)
  refine ⟨fun f => ∫ z, W f z ∂ρ, fun f => integral_nonneg (fun z => (Wtab z).1 f), ?_, ?_⟩
  · rw [← integral_finsetSum Finset.univ (fun i _ => Wies i)]
    simp only [(Wtab _).2, integral_const, probReal_univ, one_smul]
  · intro x y a b
    calc
      _ = ∫ z, ∑ f, (if f.1 x = a ∧ f.2 y = b then W f z else 0) ∂ρ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun z => (pairWeight_answer _ _ (hK₁ z) (hL₁ z) x y a b).symm)
      _ = ∑ f, ∫ z, (if f.1 x = a ∧ f.2 y = b then W f z else 0) ∂ρ := by
        apply integral_finsetSum
        intro f _
        by_cases h : f.1 x = a ∧ f.2 y = b <;> simp [h, Wies]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases h : f.1 x = a ∧ f.2 y = b <;> simp [h]

open MeasureTheory in
/-- Direct witness in the paper's literal deterministic-strategy `Cloc`. -/
theorem mem_Cloc_of_hidden_responses
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    [Fintype X] [Fintype A] [Fintype Y] [Fintype B]
    (K : Ω → X → A → ℝ) (L : Ω → Y → B → ℝ)
    (hmK : ∀ x a, Measurable (fun z => K z x a)) (hmL : ∀ y b, Measurable (fun z => L z y b))
    (hK : ∀ z x, IsTable (K z x)) (hL : ∀ z y, IsTable (L z y)) :
    (fun x y a b => ∫ z, K z x a * L z y b ∂ρ) ∈ Cloc X Y A B := by
  classical
  obtain ⟨w, hw, hs, hp⟩ := integral_deterministic_mixture ρ K L hmK hmL
    (fun z x => (hK z x).1) (fun z y => (hL z y).1)
    (fun z x => (hK z x).2) (fun z y => (hL z y).2)
  exact ⟨w, ⟨hw, hs⟩, hp⟩

/-- The literal weighted joint table of the paper, with tuple ordering `((x,y),(a,b))`. -/
def bellJoint (μ : X → ℝ) (ν : Y → ℝ) (P : Behavior X Y A B) :
    (X × Y) × (A × B) → ℝ :=
  joint (prodLaw μ ν) fun s ab => P s.1 s.2 ab.1 ab.2

def dPi [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (μ : X → ℝ) (ν : Y → ℝ)
    (P Q : Behavior X Y A B) : ℝ := tv (bellJoint μ ν P) (bellJoint μ ν Q)

noncomputable instance outputFintype [DecidableEq V] (S T : Finset V) (u v w : V)
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    Fintype (Output S T u v w X Y A B) := by
  classical
  unfold Output
  infer_instance

/-- The encoding as an actual joint law on all parties, with zero on unencoded
output tuples. It is not an arbitrary encoding interface. -/
def iota [Fintype V] [DecidableEq V] (S T : Finset V) (u v : V)
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (P : Behavior X Y A B) :
    Outcomes (fun w => Output S T u v w X Y A B) → ℝ := by
  classical
  exact push (encodeTuple S T u v) (bellJoint μ ν P)

/-- Equation (4.2), directly for the full network tuple and original curried behavior. -/
theorem iota_isometry [Fintype V] [DecidableEq V] (S T : Finset V) (u v : V)
    (hu : u ∈ S) (hv : v ∈ T) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (P Q : Behavior X Y A B) :
    tv (iota S T u v μ ν P) (iota S T u v μ ν Q) = dPi μ ν P Q := by
  classical
  exact tv_push_of_leftInverse _ _ (decode_encode S T u v hu hv) _ _

theorem dPi_eq_zero_iff [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 < μ x) (hν : ∀ y, 0 < ν y)
    (P Q : Behavior X Y A B) : dPi μ ν P Q = 0 ↔ P = Q := by
  change tv (joint (prodLaw μ ν) _) (joint (prodLaw μ ν) _) = 0 ↔ _
  rw [weighted_tv_eq_zero_iff (prodLaw μ ν) (fun s => mul_pos (hμ s.1) (hν s.2))]
  constructor
  · intro h
    funext x y a b
    exact congrFun (congrFun h (x, y)) (a, b)
  · rintro rfl
    rfl


section Topology
open Filter Topology

/-- Literal half-ℓ¹ convergence is exactly ordinary finite coordinate convergence. -/
theorem tendsto_tv_zero_iff {Z : Type*} (l : Filter Z) [Fintype I] (p : Z → I → ℝ)
    (q : I → ℝ) : Tendsto (fun z => tv (p z) q) l (𝓝 0) ↔ Tendsto p l (𝓝 q) := by
  constructor
  · intro h
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (g := fun z => 2 * tv (p z) q)
    · intro z
      rw [Real.dist_eq]
      have he := Finset.single_le_sum (s := (Finset.univ : Finset I))
        (f := fun i => |p z i - q i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      unfold tv
      linarith
    · simpa using (h.const_mul 2)
  · intro h
    have hi (i : I) := (tendsto_pi_nhds.mp h i).sub_const (q i)
    have ha (i : I) : Tendsto (fun z => |p z i - q i|) l (𝓝 (0:ℝ)) := by
      simpa using (hi i).abs
    have hs := tendsto_finsetSum (Finset.univ : Finset I) (fun i _ => ha i)
    simpa [tv] using hs.div_const 2

/-- The weighted Bell distance has the ordinary topology on all tables. This
statement does not presume positivity, normalization or nonsignalling of an
individual table. -/
theorem tendsto_dPi_zero_iff {Z : Type*} (l : Filter Z)
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 < μ x) (hν : ∀ y, 0 < ν y)
    (P : Z → Behavior X Y A B) (Q : Behavior X Y A B) :
    Tendsto (fun z => dPi μ ν (P z) Q) l (𝓝 0) ↔ Tendsto P l (𝓝 Q) := by
  change Tendsto (fun z => tv (bellJoint μ ν (P z)) (bellJoint μ ν Q)) l (𝓝 0) ↔ _
  rw [tendsto_tv_zero_iff]
  constructor
  · intro h
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    have e := (tendsto_pi_nhds.mp h ((x,y),(a,b))).const_mul ((μ x * ν y)⁻¹)
    simpa [bellJoint, joint, prodLaw, ← mul_assoc, (hμ x).ne', (hν y).ne'] using e
  · intro h
    apply tendsto_pi_nhds.mpr
    rintro ⟨⟨x,y⟩,a,b⟩
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h x) y) a) b).const_mul (μ x * ν y)

/-- Infimal (not minimizing) distance to a set. This is used for the corollary
because the finite quantum model set may be nonclosed. -/
def distanceTo {M : Type*} (D : M → M → ℝ) (x : M) (s : Set M) :=
  sInf ((D x) '' s)

private theorem distances_bddBelow {M : Type*} (D : M → M → ℝ) (h : ∀ x y, 0 ≤ D x y)
    (x : M) (s : Set M) : BddBelow (D x '' s) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact h x y⟩

/-- General passage from an isometry with a quantitative inverse on a class of
realizations to the two distance inequalities of (4.7). No minimizers are assumed.
The actual forward and inverse theorems must be supplied to specialize this lemma. -/
theorem distance_sandwich {M N : Type*} (d : M → M → ℝ) (t : N → N → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y, 0 ≤ t x y)
    (e : M → N) (C : Set M) (S : Set N) (p : M) (κ : ℝ) (hκ : 0 < κ)
    (hC : C.Nonempty) (he : ∀ q ∈ C, e q ∈ S)
    (hi : ∀ q ∈ C, t (e p) (e q) = d p q)
    (hr : ∀ r ∈ S, ∃ q ∈ C, d p q ≤ κ * t (e p) r) :
    κ⁻¹ * distanceTo d p C ≤ distanceTo t (e p) S ∧
    distanceTo t (e p) S ≤ distanceTo d p C := by
  have hS : S.Nonempty := by
    obtain ⟨q,hq⟩ := hC
    exact ⟨e q,he q hq⟩
  constructor
  · apply le_csInf (hS.image _)
    rintro _ ⟨r,hrS,rfl⟩
    obtain ⟨q,hq,hqr⟩ := hr r hrS
    have hp : distanceTo d p C ≤ d p q :=
      csInf_le (distances_bddBelow _ hd p C) ⟨q,hq,rfl⟩
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hκ).mpr ((hp.trans hqr).trans_eq (mul_comm _ _))
  · apply le_csInf (hC.image _)
    rintro _ ⟨q,hq,rfl⟩
    rw [← hi q hq]
    exact csInf_le (distances_bddBelow _ ht (e p) S) ⟨e q,he q hq,rfl⟩

/-- Conditional topological corollary for the *actual* embedding and the ordinary
finite-table topology, factored from the as-yet independent physical forward and
inverse constructions. This is a lemma, not the paper's complete Corollary 4.2. -/
theorem iota_closure_of_robust [Fintype V] [DecidableEq V] (S T : Finset V) (u v : V)
    (hu : u ∈ S) (hv : v ∈ T) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 < μ x) (hν : ∀ y, 0 < ν y)
    (P : Behavior X Y A B) (C : Set (Behavior X Y A B))
    (N : Set (Outcomes (fun w => Output S T u v w X Y A B) → ℝ)) (κ : ℝ)
    (hf : ∀ Q ∈ C, iota S T u v μ ν Q ∈ N)
    (hr : ∀ R ∈ N, ∃ Q ∈ C, dPi μ ν P Q ≤ κ * tv R (iota S T u v μ ν P)) :
    iota S T u v μ ν P ∈ closure N ↔ P ∈ closure C := by
  classical
  constructor
  · intro h
    obtain ⟨R,hR,hlim⟩ := mem_closure_iff_seq_limit.mp h
    choose Q hQ he using fun n => hr (R n) (hR n)
    have hzero := (tendsto_tv_zero_iff atTop R _).mpr hlim
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨Q,hQ,(tendsto_dPi_zero_iff atTop μ ν hμ hν Q P).mp ?_⟩
    apply squeeze_zero (fun n => tv_nonneg _ _) (g := fun n => κ * tv (R n) (iota S T u v μ ν P))
    · intro n; exact (tv_comm _ _).le.trans (he n)
    · simpa using hzero.const_mul κ
  · intro h
    obtain ⟨Q,hQ,hlim⟩ := mem_closure_iff_seq_limit.mp h
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n => iota S T u v μ ν (Q n), fun n => hf _ (hQ n),
      (tendsto_tv_zero_iff atTop _ _).mp ?_⟩
    simpa only [iota_isometry S T u v hu hv] using
      ((tendsto_dPi_zero_iff atTop μ ν hμ hν Q P).mpr hlim)

end Topology

section HiddenSources
open MeasureTheory

variable {Ω Z T : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace T]

/-- Normalization of a stochastic response against a single readout likelihood
on an arbitrary measurable source space. The source is independent of the latent
variable z. A zero readout row is completed by one fixed deterministic response. -/
theorem tilt_classical_response [Fintype A] [Nonempty A] (η : Measure Ω)
    [IsProbabilityMeasure η] (d : Ω → ℝ) (hm : Measurable d)
    (hd : ∀ s, 0 ≤ d s ∧ d s ≤ 1) (K : Z × Ω → A → ℝ)
    (hK : ∀ a, Measurable fun t => K t a) (hT : ∀ t, IsTable (K t)) :
    ∃ K' : Z → A → ℝ, (∀ a, Measurable (fun z => K' z a)) ∧ (∀ z, IsTable (K' z)) ∧
      ∀ z a, (∫ s, d s * K (z,s) a ∂η) = (∫ s, d s ∂η) * K' z a := by
  classical
  let t : ℝ := ∫ s, d s ∂η
  let g : Z → A → ℝ := fun z a => ∫ s, d s * K (z,s) a ∂η
  have hn (z : Z) (a : A) : 0 ≤ g z a :=
    integral_nonneg (fun s => mul_nonneg (hd s).1 ((hT (z,s)).1 a))
  have hm' (a : A) : Measurable (fun z => g z a) :=
    (((hm.comp measurable_snd).mul (hK a)).stronglyMeasurable.integral_prod_right').measurable
  have hi (z : Z) (a : A) : Integrable (fun s => d s * K (z,s) a) η := by
    apply (integrable_const (μ := η) (1 : ℝ)).mono'
      ((hm.mul ((hK a).comp measurable_prodMk_left)).aestronglyMeasurable)
    apply ae_of_all
    intro s
    change ‖d s * K (z,s) a‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd s).1 ((hT (z,s)).1 a))]
    have hx : K (z,s) a ≤ (1:ℝ) := by
      rw [← (hT (z,s)).2]
      exact Finset.single_le_sum (fun j _ => (hT _).1 j) (Finset.mem_univ a)
    exact mul_le_one₀ (hd s).2 ((hT _).1 a) hx
  have hsum (z : Z) : (∑ a, g z a) = t := by
    change (∑ a, ∫ s, d s * K (z,s) a ∂η) = _
    rw [← integral_finsetSum Finset.univ (fun a _ => hi z a)]
    simp only [← Finset.mul_sum, (hT _).2, mul_one, t]
  by_cases ht : t = 0
  · let a₀ : A := Classical.choice inferInstance
    refine ⟨fun _ a => if a₀ = a then 1 else 0, fun _ => measurable_const, ?_, ?_⟩
    · intro z
      constructor
      · intro a; change 0 ≤ (if a₀ = a then (1:ℝ) else 0); split <;> norm_num
      · simp
    · intro z a
      change g z a = t * _
      rw [ht, zero_mul]
      have hh := Finset.single_le_sum (s := (Finset.univ : Finset A))
        (f := g z) (fun a _ => hn z a) (Finset.mem_univ a)
      rw [hsum, ht] at hh
      exact le_antisymm hh (hn z a)
  · have hnon : 0 ≤ t := integral_nonneg (fun s => (hd s).1)
    refine ⟨fun z a => g z a / t, fun a => (hm' a).div_const t, ?_, ?_⟩
    · intro z
      exact ⟨fun a => div_nonneg (hn z a) hnon, by rw [← Finset.sum_div, hsum, div_self ht]⟩
    · intro z a
      change g z a = t * (g z a / t)
      field_simp

/-- Complete construction of the local behavior for the S/T/Z form of the joint
readout experiment. S and T may be nonatomic; the nuisance variable Z is arbitrary.
This exhibits the same single `Cloc` witness for every setting, including zero rows. -/
theorem independent_readout_Cloc [Fintype X] [Fintype Y]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (η : Measure Ω) (θ : Measure T) (ξ : Measure Z)
    [IsProbabilityMeasure η] [IsProbabilityMeasure θ] [IsProbabilityMeasure ξ]
    (d : X → Ω → ℝ) (g : Y → T → ℝ)
    (hd : ∀ x, Measurable (d x)) (hg : ∀ y, Measurable (g y))
    (hd₁ : ∀ x s, 0 ≤ d x s ∧ d x s ≤ 1) (hg₁ : ∀ y t, 0 ≤ g y t ∧ g y t ≤ 1)
    (K : Z × Ω → A → ℝ) (L : Z × T → B → ℝ)
    (hmK : ∀ a, Measurable fun z => K z a) (hmL : ∀ b, Measurable fun z => L z b)
    (hK : ∀ z, IsTable (K z)) (hL : ∀ z, IsTable (L z)) :
    ∃ Q ∈ Cloc X Y A B, ∀ x y a b,
      (∫ z, ∫ u : Ω × T, (d x u.1 * K (z,u.1) a) * (g y u.2 * L (z,u.2) b)
        ∂(η.prod θ) ∂ξ) = (∫ s, d x s ∂η) * (∫ t, g y t ∂θ) * Q x y a b := by
  classical
  choose K' hmK' htK' herK using
    fun x => tilt_classical_response η (d x) (hd x) (hd₁ x) K hmK hK
  choose L' hmL' htL' herL using
    fun y => tilt_classical_response θ (g y) (hg y) (hg₁ y) L hmL hL
  refine ⟨_, mem_Cloc_of_hidden_responses ξ (fun z x a => K' x z a) (fun z y b => L' y z b)
    hmK' hmL' (fun z x => htK' x z) (fun z y => htL' y z), ?_⟩
  intro x y a b
  calc
    _ = ∫ z, ((∫ s, d x s ∂η) * (∫ t, g y t ∂θ)) * (K' x z a * L' y z b) ∂ξ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      change (∫ u : Ω × T, (d x u.1 * K (z,u.1) a) * (g y u.2 * L (z,u.2) b) ∂η.prod θ) = _
      rw [integral_prod_mul (fun u => d x u * K (z,u) a) (fun t => g y t * L (z,t) b),
        herK x z a, herL y z b]
      ring
    _ = _ := integral_const_mul _ _

end HiddenSources

section Geometry
variable {Src : Type*} [Fintype Src] [DecidableEq V]

/-- Role witnesses from a literal crossing in the incidence matrix. -/
theorem exists_source_roles (H : Network V Src) (u v : V) (h : H.Crossing u v) :
    ∃ s t z, u ∈ H.support s ∧ v ∉ H.support s ∧ v ∈ H.support t ∧ u ∉ H.support t ∧
      u ∈ H.support z ∧ v ∈ H.support z := by
  obtain ⟨⟨z, huz, hvz⟩, ⟨s, hus, hvs⟩, ⟨t, hut, hvt⟩⟩ := h
  exact ⟨s,t,z, by simpa using hus, by simpa using hvs, by simpa using hvt,
    by simpa using hut, by simpa using huz, by simpa using hvz⟩

/-- On a reduced support family, both reporters can in fact be chosen outside the
connector Z. They are distinct from the Bell parties, but need not be distinct
from each other. No unjustified reporter distinctness is imposed. -/
theorem exists_reporters (H : Network V Src) {u v : V} {s t z : Src}
    (hmax : ∀ i j, H.support i ⊆ H.support j → H.support i = H.support j)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z) :
    (∃ r ∈ H.support s, r ∉ H.support z ∧ r ≠ u ∧ r ≠ v) ∧
    (∃ r ∈ H.support t, r ∉ H.support z ∧ r ≠ u ∧ r ≠ v) ∧
    2 ≤ (H.support s).card ∧ 2 ≤ (H.support t).card := by
  have hS : ¬ H.support s ⊆ H.support z := fun hs => hvs ((hmax s z hs).symm ▸ hvz)
  have hT : ¬ H.support t ⊆ H.support z := fun ht => hut ((hmax t z ht).symm ▸ huz)
  obtain ⟨r, hr, hrz⟩ := Finset.not_subset.mp hS
  obtain ⟨w, hw, hwz⟩ := Finset.not_subset.mp hT
  have hru : r ≠ u := fun e => hrz (e ▸ huz)
  have hrv : r ≠ v := fun e => hrz (e ▸ hvz)
  have hwu : w ≠ u := fun e => hwz (e ▸ huz)
  have hwv : w ≠ v := fun e => hwz (e ▸ hvz)
  exact ⟨⟨r,hr,hrz,hru,hrv⟩, ⟨w,hw,hwz,hwu,hwv⟩,
    Finset.one_lt_card.mpr ⟨r,hr,u,hus,hru⟩, Finset.one_lt_card.mpr ⟨w,hw,v,hvt,hwv⟩⟩

end Geometry

section PhysicalContraction
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {M N : Type*} [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

/-- Actual matrix coefficients of a normalized or subnormalized local partial
expectation. This is the order of indices required for an entangled spectator. -/
theorem effectReadout_entry (η : Matrix J J ℂ) (hη : η.PosSemidef)
    (E : Matrix (I × J) (I × J) ℂ) (i j : I) :
    Readout.effectReadout η hη E i j = ∑ a : J, ∑ b : J, η a b * E (i,b) (j,a) := by
  classical
  have h := Readout.trace_mul_effectReadout (single j i 1) η hη E
  rw [trace_single_mul, one_smul] at h
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    single_apply, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Tensor of both Bell-party answer effects in the source-major order:
first the pair of Bell shares, then the two setting-source ancillas. -/
def twoEffects (E : Matrix (I × J) (I × J) ℂ) (F : Matrix (M × N) (M × N) ℂ) :
    Matrix ((I × M) × (J × N)) ((I × M) × (J × N)) ℂ :=
  fun u v => E (u.1.1, u.2.1) (v.1.1, v.2.1) * F (u.1.2, u.2.2) (v.1.2, v.2.2)

/-- Local conditioning is compatible with distinct setting-source preparations
at the *operator* level, not only on products of witness states. -/
theorem effectReadout_two (η : Matrix J J ℂ) (hη : η.PosSemidef)
    (τ : Matrix N N ℂ) (hτ : τ.PosSemidef)
    (E : Matrix (I × J) (I × J) ℂ) (F : Matrix (M × N) (M × N) ℂ) :
    Readout.effectReadout (η ⊗ₖ τ) (hη.kronecker hτ) (twoEffects E F) =
      Readout.effectReadout η hη E ⊗ₖ Readout.effectReadout τ hτ F := by
  ext ⟨u₁,u₂⟩ ⟨v₁,v₂⟩
  simp only [Matrix.kronecker_apply, effectReadout_entry, twoEffects, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A single fixed bipartite preparation suffices when the two steering
readouts act on independent preparations; Ω may be entangled. -/
theorem trace_two_conditioned (Ω : Matrix (I × M) (I × M) ℂ)
    (η : Matrix J J ℂ) (hη : η.PosSemidef) (τ : Matrix N N ℂ) (hτ : τ.PosSemidef)
    (E : Matrix (I × J) (I × J) ℂ) (F : Matrix (M × N) (M × N) ℂ) :
    ((Ω ⊗ₖ (η ⊗ₖ τ)) * twoEffects E F).trace =
      (Ω * (Readout.effectReadout η hη E ⊗ₖ Readout.effectReadout τ hτ F)).trace := by
  rw [← Readout.trace_mul_effectReadout Ω (η ⊗ₖ τ) (hη.kronecker hτ),
    effectReadout_two]

/-- If the two designated reporters coincide, their distinct shares can still
be measured together by this concrete product POVM. -/
def jointReporterPOVM [Fintype X] [Fintype Y] (D : POVM J X) (G : POVM N Y) :
    POVM (J × N) (X × Y) where
  effect z := D.effect z.1 ⊗ₖ G.effect z.2
  positive z := (D.positive z.1).kronecker (G.positive z.2)
  complete := by
    calc
      (∑ z : X × Y, D.effect z.1 ⊗ₖ G.effect z.2) =
          (∑ x, D.effect x) ⊗ₖ (∑ y, G.effect y) := by
        ext ⟨i,j⟩ ⟨i',j'⟩
        simp only [Matrix.sum_apply, Fintype.sum_prod_type, kronecker_apply,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ = 1 := by rw [D.complete, G.complete, one_kronecker_one]

/-- Physical ancillary state changes a fixed answer POVM into a normalized
local POVM on the original Bell system. -/
def feedState [Fintype A] (σ : DensityMatrix J) (E : POVM (I × J) A) : POVM I A where
  effect a := Readout.effectReadout σ.matrix σ.positive (E.effect a)
  positive a := Readout.effectReadout_posSemidef σ.matrix σ.positive (E.positive a)
  complete := Readout.effectReadout_sum_one σ.matrix σ.positive σ.trace_one E.effect E.complete

/-- Witness in the literal set Cq, on the *same* finite Bell system at every
setting (including any unused setting with an arbitrarily completed state). -/
theorem mem_Cq_of_conditioned_preparations
    [Fintype A] [Fintype B] (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (Ω : DensityMatrix (Fin m × Fin n)) (α : X → DensityMatrix J) (β : Y → DensityMatrix N)
    (E : POVM (Fin m × J) A) (F : POVM (Fin n × N) B) :
    (fun x y a b => (((Ω.matrix ⊗ₖ ((α x).matrix ⊗ₖ (β y).matrix)) *
      twoEffects (E.effect a) (F.effect b)).trace).re) ∈ Cq X Y A B := by
  let q : BellQuantumModel X Y A B := {
    dimA := m, dimB := n, dimA_pos := hm, dimB_pos := hn, state := Ω,
    alice := fun x => feedState (α x) E, bob := fun y => feedState (β y) F }
  refine ⟨q, ?_⟩
  funext x y a b
  exact congrArg Complex.re (trace_two_conditioned Ω.matrix (α x).matrix (α x).positive
    (β y).matrix (β y).positive (E.effect a) (F.effect b)).symm

/-- The readout on the remote share yields an actual positive, unnormalized
local state. Its trace pairings are given by the original joint measurement. -/
def steer [Fintype X] (ρ : DensityMatrix (I × J)) (D : POVM J X) (x : X) : Matrix I I ℂ :=
  Readout.effectReadout (D.effect x) (D.positive x) ρ.matrix

theorem steer_pos [Fintype X] (ρ : DensityMatrix (I × J)) (D : POVM J X) (x : X) :
    (steer ρ D x).PosSemidef :=
  Readout.effectReadout_posSemidef _ _ ρ.positive

theorem steer_pairing [Fintype X] (ρ : DensityMatrix (I × J)) (D : POVM J X) (x : X)
    (W : Matrix I I ℂ) :
    (W * steer ρ D x).trace = ((W ⊗ₖ D.effect x) * ρ.matrix).trace :=
  Readout.trace_mul_effectReadout _ _ _ _

theorem steer_sum [Fintype X] (ρ : DensityMatrix (I × J)) (D : POVM J X) :
    (∑ x, steer ρ D x) = Readout.partialTraceAux ρ.matrix := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro W
  rw [Matrix.mul_sum, Matrix.trace_sum, Readout.trace_mul_partialTraceAux]
  simp_rw [steer_pairing]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul]
  congr 2
  calc
    (∑ x, W ⊗ₖ D.effect x) = W ⊗ₖ (∑ x, D.effect x) := by
      ext ⟨a,b⟩ ⟨c,d⟩; simp [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]
    _ = _ := by rw [D.complete]


/-- Source-level identity for both remote effects at once; their reporters may
coincide, since the actual operators act on two distinct source factors. -/
theorem pair_steering [Fintype X] [Fintype Y]
    (ρ : DensityMatrix (I × J)) (σ : DensityMatrix (M × N))
    (D : POVM J X) (G : POVM N Y) (x : X) (y : Y) (W : Matrix (I × M) (I × M) ℂ) :
    ((W ⊗ₖ ((jointReporterPOVM D G).effect (x,y))) * twoEffects ρ.matrix σ.matrix).trace =
      (W * (steer ρ D x ⊗ₖ steer σ G y)).trace := by
  change ((W ⊗ₖ (D.effect x ⊗ₖ G.effect y)) * twoEffects ρ.matrix σ.matrix).trace = _
  exact trace_two_conditioned W (D.effect x) (D.positive x) (G.effect y) (G.positive y)
    ρ.matrix σ.matrix

theorem steer_trace_table [Fintype X] (ρ : DensityMatrix (I × J)) (D : POVM J X) :
    IsTable (fun x => (steer ρ D x).trace.re) := by
  constructor
  · intro x
    exact (Complex.nonneg_iff.mp (steer_pos ρ D x).trace_nonneg).1
  · rw [← Complex.re_sum, ← Matrix.trace_sum, steer_sum]
    have hh : (Readout.partialTraceAux ρ.matrix).trace = ρ.matrix.trace := by
      have h := Readout.trace_mul_partialTraceAux (1 : Matrix I I ℂ) ρ.matrix
      rwa [one_mul, one_kronecker_one, one_mul] at h
    simp [hh, ρ.trace_one]

/-- A positive subnormalized state has a well-defined real trace and is zero if
that trace vanishes. We use an arbitrary complete density at a zero-weight setting,
on exactly the same Hilbert space as for all other settings. -/
def normalizeOr (fallback : DensityMatrix J) (M : Matrix J J ℂ) (hM : M.PosSemidef) :
    DensityMatrix J :=
  if hz : M.trace.re = 0 then fallback else
    { matrix := (M.trace.re)⁻¹ • M
      positive := hM.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp hM.trace_nonneg).1)
      trace_one := by
        have him : M.trace.im = 0 := (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm
        have hre : M.trace = (M.trace.re : ℂ) := Complex.ext (by simp) (by simpa using him)
        rw [Matrix.trace_smul]
        change ((M.trace.re)⁻¹ : ℝ) • M.trace = 1
        rw [Complex.real_smul, hre]
        simp [hz] }

theorem normalizeOr_times_mass (fallback : DensityMatrix J) (M : Matrix J J ℂ)
    (hM : M.PosSemidef) : M.trace.re • (normalizeOr fallback M hM).matrix = M := by
  by_cases hzero : M.trace.re = 0
  · have him : M.trace.im = 0 := (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm
    have hz : M.trace = 0 := Complex.ext (by simpa using hzero) (by simpa using him)
    have hMzero := hM.trace_eq_zero_iff.mp hz
    simp [hzero, hMzero]
  · simp [normalizeOr, hzero, smul_smul]


/-- Unconditional local density of a setting-source pair; a canonical fallback
when a possible label is never produced on that source. -/
def localMarginal (ρ : DensityMatrix (I × J)) : DensityMatrix I where
  matrix := Readout.partialTraceAux ρ.matrix
  positive := Readout.partialTraceAux_posSemidef ρ.positive
  trace_one := by
    have h := Readout.trace_mul_partialTraceAux (1 : Matrix I I ℂ) ρ.matrix
    rwa [one_mul, one_kronecker_one, one_mul, ρ.trace_one] at h

/-- Joint physical law after the remote measurements, as the Born functional
on the two subnormalized conditional local factors. The probabilities of the
readouts have *not* been divided out. -/
def steeredJoint [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {m n : ℕ} (Ω : DensityMatrix (Fin m × Fin n)) (ρ : DensityMatrix (I × J))
    (σ : DensityMatrix (M × N)) (D : POVM J X) (G : POVM N Y)
    (E : POVM (Fin m × I) A) (F : POVM (Fin n × M) B)
    (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (((Ω.matrix ⊗ₖ (steer ρ D x ⊗ₖ steer σ G y)) * twoEffects (E.effect a) (F.effect b)).trace).re

/-- The two-readout postselection in (4.5) has a single finite Bell realization,
including *all* zero-probability rows, not just a separate realization in each fiber.
The two probabilities are obtained from their physical one-share readout preparations. -/
theorem steeredJoint_fixed_Bell [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Ω : DensityMatrix (Fin m × Fin n)) (ρ : DensityMatrix (I × J))
    (σ : DensityMatrix (M × N)) (D : POVM J X) (G : POVM N Y)
    (E : POVM (Fin m × I) A) (F : POVM (Fin n × M) B) :
    ∃ Q ∈ Cq X Y A B, ∀ x y a b, steeredJoint Ω ρ σ D G E F x y a b =
      (steer ρ D x).trace.re * (steer σ G y).trace.re * Q x y a b := by
  let α := fun x => normalizeOr (localMarginal ρ) (steer ρ D x) (steer_pos ρ D x)
  let β := fun y => normalizeOr (localMarginal σ) (steer σ G y) (steer_pos σ G y)
  refine ⟨_, mem_Cq_of_conditioned_preparations m n hm hn Ω α β E F, ?_⟩
  intro x y a b
  have hα : (steer ρ D x).trace.re • (α x).matrix = steer ρ D x :=
    normalizeOr_times_mass _ _ _
  have hβ : (steer σ G y).trace.re • (β y).matrix = steer σ G y :=
    normalizeOr_times_mass _ _ _
  unfold steeredJoint
  conv_lhs =>
    rw [← hα, ← hβ, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring


/-- The density at a single classical basis label (or its projector as an effect). -/
def basisDensity (i : I) : DensityMatrix I where
  matrix := single i i 1
  positive := by
    rw [← Matrix.diagonal_single]
    apply Matrix.PosSemidef.diagonal
    intro j
    simp only [Pi.single_apply]
    split <;> simp
  trace_one := Matrix.trace_single_eq_same _ _

/-- Classical shared settings encoded as a mixture of actual basis vectors on
all recipient shares. The code need not be injective for positivity or normalization. -/
def copiedSource [Fintype X] (μ : X → ℝ) (hμ : IsTable μ) (code : X → I) :
    DensityMatrix I where
  matrix := ∑ x, μ x • (basisDensity (code x)).matrix
  positive := Matrix.posSemidef_sum _ fun x _ => (basisDensity (code x)).positive.smul (hμ.1 x)
  trace_one := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, (basisDensity _).trace_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]

/-- A network trace containing an independent classical setting source really
is its weighted sum over consistent label codes, not a coherence assumption. -/
theorem copiedSource_born [Fintype X] (μ : X → ℝ) (hμ : IsTable μ) (code : X → I)
    (E : Matrix I I ℂ) :
    ((copiedSource μ hμ code).matrix * E).trace =
      ∑ x, (μ x : ℂ) * E (code x) (code x) := by
  change ((∑ x, μ x • (basisDensity (code x)).matrix) * E).trace = _
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Matrix.smul_mul, Matrix.trace_smul, basisDensity, Matrix.trace_single_mul, Complex.real_smul]

/-- One fixed joint POVM reads the local classical label and performs its controlled
Bell POVM. The output records *both* local values. -/
def controlledAnswer [Fintype X] [DecidableEq X] [Fintype A] (M : X → POVM I A) :
    POVM (I × X) (X × A) where
  effect xa := (M xa.1).effect xa.2 ⊗ₖ (basisDensity xa.1).matrix
  positive xa := ((M xa.1).positive xa.2).kronecker (basisDensity xa.1).positive
  complete := by
    rw [Fintype.sum_prod_type]
    have inner (x : X) : (∑ a, (M x).effect a ⊗ₖ (basisDensity x).matrix) =
        (1 : Matrix I I ℂ) ⊗ₖ (basisDensity x).matrix := by
      rw [← (M x).complete]
      ext ⟨i,j⟩ ⟨i',j'⟩
      simp [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]
    simp only [inner]
    have htot : ∑ x : X, (basisDensity x).matrix = 1 := Matrix.sum_single_one
    rw [← Matrix.one_kronecker_one (m := I) (n := X) (α := ℂ), ← htot]
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

theorem feed_basis_controlled [Fintype X] [DecidableEq X] [Fintype A] (M : X → POVM I A)
    (x x' : X) (a : A) :
    ((feedState (basisDensity x) (controlledAnswer M)).effect (x',a)) =
      if x = x' then (M x).effect a else 0 := by
  ext i j
  change Readout.effectReadout _ _ _ i j = _
  rw [effectReadout_entry]
  by_cases hx : x = x'
  · subst x'
    simp [controlledAnswer, basisDensity, Matrix.single_apply, ite_and, ite_mul, mul_ite,
      ← Finset.sum_ite_irrel, eq_comm]
  · simp [controlledAnswer, basisDensity, Matrix.single_apply, ite_and, ite_mul, mul_ite,
      ← Finset.sum_ite_irrel, hx, Ne.symm hx]


end PhysicalContraction

section ClassicalForward
variable {Src : Type*} [Fintype V] [Fintype Src] [DecidableEq V] [DecidableEq Src]
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- An inactive role supplies exactly one symbol, hence mass one. -/
def slotProb (p : Prop) [Decidable p] (w : I → ℝ) (x : p → I) : ℝ :=
  if h : p then w (x h) else 1

theorem slotProb_table [Fintype I] (p : Prop) [Decidable p] (w : I → ℝ) (hw : IsTable w) :
    IsTable (slotProb p w) := by
  classical
  by_cases h : p
  · let e : (p → I) ≃ I :=
      ⟨fun f => f h, fun i _ => i, fun f => by funext j; rfl, fun i => rfl⟩
    exact ⟨fun f => by simpa [slotProb, h] using hw.1 (f h), by
      simpa [slotProb, h, e] using (e.sum_comp w).trans hw.2⟩
  · letI : IsEmpty p := ⟨h⟩
    simp [IsTable, slotProb, h]

theorem prod_slotProb {F : Type*} (r : Src) (law : F → ℝ) (g : ∀ h : Src, h = r → F) :
    (∏ h, slotProb (h=r) law (g h)) = law (g r rfl) := by
  rw [Fintype.prod_eq_single r]
  · simp [slotProb]
  · intro h hh; simp [slotProb,hh]

/-- The same physical source can carry several independent role registers. -/
abbrev RoleSlot (h s t z : Src) (X Y A B : Type*) :=
  ((h = s → X) × (h = t → Y)) × (h = z → (X → A) × (Y → B))

def slotEquiv (s t z : Src) : (∀ h, RoleSlot h s t z X Y A B) ≃
    (X × Y) × ((X → A) × (Y → B)) where
  toFun f := (((f s).1.1 rfl,(f t).1.2 rfl),(f z).2 rfl)
  invFun p _ := ((fun _ => p.1.1,fun _ => p.1.2),fun _ => p.2)
  left_inv f := by
    funext h
    apply Prod.ext
    · apply Prod.ext <;> funext e <;> cases e <;> rfl
    · funext e; cases e; rfl
  right_inv p := rfl

def slotLaw (s t z : Src) (μ : X → ℝ) (ν : Y → ℝ) (w : (X → A) × (Y → B) → ℝ)
    (h : Src) (r : RoleSlot h s t z X Y A B) :=
  (slotProb (h=s) μ r.1.1 * slotProb (h=t) ν r.1.2) * slotProb (h=z) w r.2

theorem slotLaw_table [DecidableEq X] [DecidableEq Y] (s t z : Src) (μ : X → ℝ) (ν : Y → ℝ) (w : (X → A) × (Y → B) → ℝ)
    (hμ : IsTable μ) (hν : IsTable ν) (hw : IsTable w) (h : Src) :
    IsTable (slotLaw s t z μ ν w h) := by
  classical
  have e := slotProb_table (h=s) μ hμ
  have f := slotProb_table (h=t) ν hν
  have g := slotProb_table (h=z) w hw
  refine ⟨fun i => mul_nonneg (mul_nonneg (e.1 _) (f.1 _)) (g.1 _), ?_⟩
  simp only [Fintype.sum_prod_type, slotLaw, ← Finset.mul_sum, g.2, mul_one, f.2, e.2]

def localRoleOutput (H : Network V Src) (u v : V) (s t z : Src)
    (hus : u ∈ H.support s) (hvt : v ∈ H.support t) (huz : u ∈ H.support z)
    (hvz : v ∈ H.support z) (l : V)
    (r : ∀ h : H.Incident l, RoleSlot h.1 s t z X Y A B) :
    Output (H.support s) (H.support t) u v l X Y A B :=
  ((fun hl => (r ⟨s,hl⟩).1.1 rfl,fun hl => (r ⟨t,hl⟩).1.2 rfl),
   (fun e => ((r ⟨z,e.symm ▸ huz⟩).2 rfl).1 ((r ⟨s,e.symm ▸ hus⟩).1.1 rfl),
    fun e => ((r ⟨z,e.symm ▸ hvz⟩).2 rfl).2 ((r ⟨t,e.symm ▸ hvt⟩).1.2 rfl)))

theorem push_preserve_key [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq U]
    (f : I → J → U) (p : I → ℝ) (q : J → ℝ) (i : I) (u : U) :
    push (fun z : I × J => (z.1,f z.1 z.2)) (fun z => p z.1 * q z.2) (i,u) =
    p i * ∑ j, if f i j = u then q j else 0 := by
  classical
  unfold push
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : f i j = u <;> simp [h]
  · intro k hk
    simp [hk]

/-- Realize a deterministic-strategy Bell mixture on the *actual* raw hypergraph,
with a private random register for each setting and a shared strategy register.
All extra parties/sources, including coincident reporters, are retained. -/
theorem finite_classical_forward [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (H : Network V Src) (u v : V) (s t z : Src)
    (hus : u ∈ H.support s) (hvt : v ∈ H.support t) (huz : u ∈ H.support z)
    (hvz : v ∈ H.support z) (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : P ∈ Cloc X Y A B) :
    ∃ C : FiniteClassicalModel H (fun l => Output (H.support s) (H.support t) u v l X Y A B),
      C.law = iota (H.support s) (H.support t) u v μ ν P := by
  classical
  obtain ⟨w, hw, hmix⟩ := hP
  let R (h : Src) := RoleSlot h s t z X Y A B
  let e (h : Src) : Fin (Fintype.card (R h)) ≃ R h := (Fintype.equivFin _).symm
  let f := localRoleOutput (X:=X) (Y:=Y) (A:=A) (B:=B) H u v s t z hus hvt huz hvz
  let C : FiniteClassicalModel H (fun l => Output (H.support s) (H.support t) u v l X Y A B) := {
    card := fun h => Fintype.card (R h)
    card_pos := fun h => Fintype.card_pos
    weights := fun h a => slotLaw s t z μ ν w h (e h a)
    weights_table := fun h => ⟨fun i => (slotLaw_table s t z μ ν w hμ hν hw h).1 _,
       ((e h).sum_comp _).trans (slotLaw_table s t z μ ν w hμ hν hw h).2⟩
    response := fun l c o => if f l (fun h => e h.1 (c h)) = o then 1 else 0
    response_table := fun l c => ⟨fun o => by dsimp only; split <;> norm_num, by simp⟩ }
  let E := (Equiv.piCongrRight e).trans (slotEquiv (X:=X) (Y:=Y) (A:=A) (B:=B) s t z)
  let obj (a : (X × Y) × ((X→A)×(Y→B))) := (a.1,(a.2.1 a.1.1,a.2.2 a.1.2))
  let W (a : (X × Y) × ((X→A)×(Y→B))) := (μ a.1.1 * ν a.1.2) * w a.2
  have hj : push obj W = bellJoint μ ν P := by
    funext a
    obtain ⟨⟨x,y⟩,a,b⟩ := a
    change push (fun k : (X×Y)×((X→A)×(Y→B)) => (k.1,(k.2.1 k.1.1,k.2.2 k.1.2)))
      (fun k => (μ k.1.1 * ν k.1.2) * w k.2) ((x,y),(a,b)) = (μ x * ν y) * P x y a b
    rw [push_preserve_key (fun (k : X×Y) (g : (X→A)×(Y→B)) => (g.1 k.1,g.2 k.2)) (fun k : X×Y => μ k.1 * ν k.2) w,
      hmix x y a b]
    simp only [Prod.mk.injEq]
  refine ⟨C, ?_⟩
  funext o
  change C.law o = push (encodeTuple (H.support s) (H.support t) u v) (bellJoint μ ν P) o
  rw [← hj, push_comp]
  unfold FiniteClassicalModel.law push
  apply Fintype.sum_equiv E
  intro c
  have weights : (∏ h, C.weights h (c h)) = W (E c) := by
    change (∏ h, (slotProb (h=s) μ ((e h (c h)).1.1) *
      slotProb (h=t) ν ((e h (c h)).1.2)) * slotProb (h=z) w ((e h (c h)).2)) = _
    simp only [Finset.prod_mul_distrib]
    rw [prod_slotProb s μ (fun h => (e h (c h)).1.1),
      prod_slotProb t ν (fun h => (e h (c h)).1.2),
      prod_slotProb z w (fun h => (e h (c h)).2)]
    rfl
  rw [weights]
  change W (E c) * (∏ l, if f l (fun h => e h.1 (c h.1)) = o l then (1:ℝ) else 0) = _
  rw [Fintype.prod_boole]
  have same : (fun l => f l (fun h => e h.1 (c h.1))) =
      encodeTuple (H.support s) (H.support t) u v (obj (E c)) := rfl
  by_cases h : encodeTuple (H.support s) (H.support t) u v (obj (E c)) = o
  · have ht : ∀ l, f l (fun j => e j.1 (c j.1)) = o l := fun l => congrFun (same.trans h) l
    simp [h,ht]
  · have ht : ¬ ∀ l, f l (fun j => e j.1 (c j.1)) = o l := fun H => h (same.symm.trans (funext H))
    simp [h,ht]

universe w
theorem iota_mem_CH_of_Cloc [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (H : Network V Src) (u v : V) (s t z : Src)
    (hus : u ∈ H.support s) (hvt : v ∈ H.support t) (huz : u ∈ H.support z)
    (hvz : v ∈ H.support z) (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : P ∈ Cloc X Y A B) :
    iota (H.support s) (H.support t) u v μ ν P ∈ CH.{w} H _ := by
  obtain ⟨C,h⟩ := finite_classical_forward H u v s t z hus hvt huz hvz μ ν hμ hν P hP
  rw [← h]
  exact C.law_mem_CH

end ClassicalForward

end

end BellEmbeddings.Crossing
