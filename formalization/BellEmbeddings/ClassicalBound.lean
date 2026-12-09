import BellEmbeddings.Model
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Uniform finite hidden alphabets for independent-source classical networks.
Finite dimensionality belongs to the observed vector, not the hidden spaces. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace BellEmbeddings.ClassicalBound

section Barycentres
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {α : Type*} [MeasurableSpace α]

abbrev bound (E : Type*) [AddCommGroup E] [Module ℝ E] := Module.finrank ℝ E + 1

/-- Closed sets containing every mixture of at most dim E+1 values of f
contain its expectation. This does not assert the raw convex hull is closed. -/
theorem integral_mem_of_combinations (μ : Measure α) [IsProbabilityMeasure μ] (f : α → E)
    (hf : Integrable f μ) (K : Set E) (hK : IsClosed K)
    (h : ∀ (w : stdSimplex ℝ (Fin (bound E))) (z : Fin (bound E) → α),
      (∑ i, w.val i • f (z i)) ∈ K) : (∫ x, f x ∂μ) ∈ K := by
  classical
  have cv := convex_convexHull ℝ (Set.range f)
  have hav : (∫ x, f x ∂μ) ∈ closure (convexHull ℝ (Set.range f)) :=
    cv.closure.integral_mem isClosed_closure
      (ae_of_all μ (fun x => subset_closure (subset_convexHull ℝ _ ⟨x,rfl⟩))) hf
  apply (closure_minimal (t := K) ?_ hK) hav
  intro y hy
  obtain ⟨ι, fi, a, w, ha, hi, hw, hsum, heq⟩ := eq_pos_convex_span_of_mem_convexHull hy
  letI := fi
  have hcard : Fintype.card ι ≤ bound E :=
    hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : ι ↪ Fin (bound E) := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice (r := fun (i : ι) (u : α) => f u = a i)
    (fun i => ha ⟨i, rfl⟩)
  let z' := Function.extend e z (fun _ => Classical.choice (nonempty_of_isProbabilityMeasure μ))
  let w' : stdSimplex ℝ (Fin (bound E)) :=
    ⟨finitePush e w, finitePush_isTable e w ⟨fun i => (hw i).le, hsum⟩⟩
  have hz' (i : ι) : z' (e i) = z i := e.injective.extend_apply .. 
  have hw' : (∑ j, w'.val j • f (z' j)) = y := by
    unfold w' finitePush
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, hz', hz, heq]
  exact hw' ▸ h w' z'

end Barycentres

section Parameters
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
    (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)] (n : ℕ)

abbrev Parameters := (S → stdSimplex ℝ (Fin n)) ×
    ((v : V) → ((s : H.Incident v) → Fin n) → stdSimplex ℝ (O v))

def evaluate (p : Parameters H O n) (o : Outcomes O) : ℝ :=
  ∑ i : S → Fin n, (∏ s, (p.1 s).val (i s)) *
      ∏ v, (p.2 v (fun s => i s.1)).val (o v)

theorem continuous_evaluate : Continuous (evaluate H O n) := by
  apply continuous_pi
  intro o
  unfold evaluate
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro s _
    exact (continuous_apply (i s)).comp (continuous_subtype_val.comp
      ((continuous_apply s).comp continuous_fst))
  · apply continuous_finsetProd
    intro v _
    exact (continuous_apply (o v)).comp (continuous_subtype_val.comp
      ((continuous_apply (fun s : H.Incident v => i s.1)).comp ((continuous_apply v).comp continuous_snd)))

def boundedSet : Set (Outcomes O → ℝ) := Set.range (evaluate H O n)

theorem isCompact_boundedSet : IsCompact (boundedSet H O n) := isCompact_range (continuous_evaluate H O n)

def asFinite (p : Parameters H O n) (hn : 0 < n) : FiniteClassicalModel H O where
  card _ := n
  card_pos _ := hn
  weights s := (p.1 s).val
  weights_table s := (p.1 s).property
  response v i := (p.2 v i).val
  response_table v i := (p.2 v i).property

theorem asFinite_law (p : Parameters H O n) (hn : 0 < n) :
    (asFinite H O n p hn).law = evaluate H O n p := rfl

end Parameters

section Atom
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ}

def weightPMF (w : stdSimplex ℝ (Fin n)) : PMF (Fin n) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w.val i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => w.property.1 i), w.property.2]
    simp)

def atom (w : stdSimplex ℝ (Fin n)) (z : Fin n → α) : Measure α :=
  ((weightPMF w).toMeasure).map z

instance atom_prob (w : stdSimplex ℝ (Fin n)) (z : Fin n → α) : IsProbabilityMeasure (atom w z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite z).aemeasurable).mpr inferInstance

theorem integral_atom (w : stdSimplex ℝ (Fin n)) (z : Fin n → α) (f : α → E)
    (hm : StronglyMeasurable f) :
    (∫ a, f a ∂atom w z) = ∑ i, w.val i • f (z i) := by
  unfold atom
  rw [integral_map (measurable_of_finite z).aemeasurable hm.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite : Integrable (fun i => f (z i)) (weightPMF w).toMeasure)]
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    weightPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (w.property.1 _)]

end Atom

section Update
variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]

/-- Resample a single coordinate from ν while keeping every other independent
source law. The discarded old coordinate has probability one. -/
theorem measurePreserving_update (μ : (s : S) → Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)]
    (s : S) (ν : Measure (Ω s)) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : Ω s × ((s : S) → Ω s) => Function.update z.2 s z.1)
      (ν.prod (Measure.pi μ)) (Measure.pi (Function.update μ s ν)) := by
  have hm : Measurable (fun z : Ω s × ((s : S) → Ω s) => Function.update z.2 s z.1) := by
    apply measurable_pi_iff.mpr
    intro t
    by_cases h : t = s
    · subst t; simpa using (measurable_fst : Measurable (Prod.fst : Ω s × ((s : S) → Ω s) → Ω s))
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply t).comp measurable_snd
  letI hp (t : S) : IsProbabilityMeasure ((Function.update μ s ν) t) := by
    by_cases h : t = s
    · subst t; simpa using (inferInstance : IsProbabilityMeasure ν)
    · simpa [Function.update_of_ne h] using (inferInstance : IsProbabilityMeasure (μ t))
  refine ⟨hm,(Measure.pi_eq (fun t ht => ?_)).symm⟩
  have hp : (fun z : Ω s × ((i : S) → Ω i) => Function.update z.2 s z.1) ⁻¹' Set.univ.pi t =
      (t s) ×ˢ (Set.univ.pi (Function.update t s Set.univ)) := by
    ext ⟨a,x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h s,fun i => ?_⟩
      by_cases e : i = s
      · subst i; simp
      · simpa [Function.update_of_ne e] using h i
    · rintro ⟨ha,hx⟩ i
      by_cases e : i = s
      · subst i; simpa using ha
      · simpa [Function.update_of_ne e] using hx i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), hp, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ
      (fun i => μ i ((Function.update t s Set.univ) i)) (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ
      (fun i => Function.update μ s ν i (t i)) (Finset.mem_univ s)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

end Update

section Elimination
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
    {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]
    {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]
    (C : ClassicalModel H O Ω)

abbrev N (O : V → Type*) [∀ v, Fintype (O v)] := bound (Outcomes O → ℝ)

theorem bound_eq_outcome_card (O : V → Type*) [∀ v, Fintype (O v)] :
    N O = Fintype.card (Outcomes O) + 1 := by
  simp only [N, bound, Module.finrank_fintype_fun_eq_card]

theorem kernel_measurable : Measurable C.conditionalLaw :=
  measurable_pi_iff.mpr (fun o => C.conditionalLaw_measurable o)

theorem kernel_norm_le (x : (s : S) → Ω s) : ‖C.conditionalLaw x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro o
  rw [Real.norm_eq_abs, abs_of_nonneg ((C.conditionalLaw_isTable x).1 o)]
  exact (C.conditionalLaw_isTable x).le_one o

def avg (μ : (s : S) → Measure (Ω s)) : Outcomes O → ℝ :=
  ∫ x, C.conditionalLaw x ∂Measure.pi μ

theorem avg_integrable (μ : (s : S) → Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)] :
    Integrable C.conditionalLaw (Measure.pi μ) :=
  (integrable_const (1 : ℝ)).mono' (kernel_measurable C).aestronglyMeasurable
    (ae_of_all _ (kernel_norm_le C))

theorem avg_apply (μ : (s : S) → Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)] (o : Outcomes O) :
    avg C μ o = ∫ x, C.conditionalLaw x o ∂Measure.pi μ :=
  eval_integral (fun i => (avg_integrable C μ).eval i) o

theorem avg_law : avg C C.sourceLaw = C.law := by
  letI : ∀ s, IsProbabilityMeasure (C.sourceLaw s) := C.sourceLaw_probability
  exact funext (avg_apply C C.sourceLaw)

def meanAt (μ : (s : S) → Measure (Ω s)) (s : S) (a : Ω s) : Outcomes O → ℝ :=
  ∫ x, C.conditionalLaw (Function.update x s a) ∂Measure.pi μ

theorem meanAt_measurable (μ : (s : S) → Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)] (s : S) :
    StronglyMeasurable (meanAt C μ s) :=
  ((kernel_measurable C).comp (measurePreserving_update μ s (μ s)).measurable).stronglyMeasurable.integral_prod_right'

private theorem update_integrable (μ : (s : S) → Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)]
    (s : S) (ν : Measure (Ω s)) [IsProbabilityMeasure ν] :
    Integrable (fun p : Ω s × ((i : S) → Ω i) => C.conditionalLaw (Function.update p.2 s p.1))
      (ν.prod (Measure.pi μ)) :=
  (integrable_const (1 : ℝ)).mono'
    ((kernel_measurable C).comp (measurePreserving_update μ s ν).measurable).aestronglyMeasurable
    (ae_of_all _ (fun p => kernel_norm_le C _))

theorem avg_update (μ : (s : S) → Measure (Ω s)) [∀ s, IsProbabilityMeasure (μ s)]
    (s : S) (ν : Measure (Ω s)) [IsProbabilityMeasure ν] :
    avg C (Function.update μ s ν) = ∫ a, meanAt C μ s a ∂ν := by
  let hp := measurePreserving_update μ s ν
  unfold avg
  rw [← hp.map_eq, integral_map hp.aemeasurable (kernel_measurable C).aestronglyMeasurable,
    integral_prod _ (update_integrable C μ s ν)]
  rfl

theorem avg_atoms (w : S → stdSimplex ℝ (Fin (N O))) (z : (s : S) → Fin (N O) → Ω s) :
    avg C (fun s => atom (w s) (z s)) ∈ boundedSet H O (N O) := by
  let ν := fun s => (weightPMF (w s)).toMeasure
  let p : Parameters H O (N O) :=
    (w,fun v x => ⟨C.response v (fun s => z s.1 (x s)), C.response_table v _⟩)
  let hp := measurePreserving_pi ν (fun s => atom (w s) (z s)) (f := z)
    (fun s => (⟨measurable_of_finite _,rfl⟩ : MeasurePreserving (z s) (ν s) (atom (w s) (z s))))
  refine ⟨p, ?_⟩
  funext o
  rw [avg_apply, ← hp.map_eq, integral_map hp.aemeasurable (C.conditionalLaw_measurable o).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite : Integrable (fun i : S → Fin (N O) =>
      C.conditionalLaw (fun s => z s (i s)) o) (Measure.pi ν))]
  unfold evaluate
  apply Finset.sum_congr rfl
  intro i _
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hm (s : S) : ν s {i s} = ENNReal.ofReal ((w s).val (i s)) :=
    (weightPMF (w s)).toMeasure_apply_singleton _ (.singleton _)
  simp only [hm, ENNReal.toReal_ofReal ((w _).property.1 _), smul_eq_mul]
  rfl

/-- Remove all unrestricted sources in t by induction. In the induction step
the candidate with one replaced source belongs to the *same closed set* for
every bounded atomic measure. The barycentre lemma then removes that source
without assuming pointwise finite support of the original measure. -/
theorem avg_mem_bounded (t : Finset S) (μ : (s : S) → Measure (Ω s))
    (hp : ∀ s, IsProbabilityMeasure (μ s)) (ha : ∀ s ∉ t,
      ∃ (w : stdSimplex ℝ (Fin (N O))) (z : Fin (N O) → Ω s), μ s = atom w z) :
    avg C μ ∈ boundedSet H O (N O) := by
  classical
  induction t using Finset.induction_on generalizing μ with
  | empty =>
    choose w z hz using (fun s => ha s (by simp))
    rw [show μ = fun s => atom (w s) (z s) from funext hz]
    exact avg_atoms C w z
  | insert s t hs ih =>
    letI := hp
    have hself : Function.update μ s (μ s) = μ := Function.update_eq_self s μ
    rw [← hself, avg_update C μ s (μ s)]
    apply integral_mem_of_combinations (μ s) (meanAt C μ s) (update_integrable C μ s (μ s)).integral_prod_left
      _ (isCompact_boundedSet H O (N O)).isClosed
    intro w z
    let ν := atom w z
    have hμ' (i : S) : IsProbabilityMeasure ((Function.update μ s ν) i) := by
      by_cases e : i = s
      · subst i; simpa using (inferInstance : IsProbabilityMeasure ν)
      · simpa [Function.update_of_ne e] using hp i
    have ha' (i : S) (hit : i ∉ t) : ∃ (w' : stdSimplex ℝ (Fin (N O))) (z' : Fin (N O) → Ω i),
        (Function.update μ s ν) i = atom w' z' := by
      by_cases e : i = s
      · subst i; exact ⟨w,z,Function.update_self ..⟩
      · simpa [Function.update_of_ne e] using ha i (by simp [e,hit])
    have hrec := ih (Function.update μ s ν) hμ' ha'
    rw [avg_update C μ s ν, integral_atom w z _ (meanAt_measurable C μ s)] at hrec
    exact hrec

theorem exact_finite_reduction : C.law ∈ boundedSet H O (N O) := by
  rw [← avg_law C]
  exact avg_mem_bounded C Finset.univ C.sourceLaw C.sourceLaw_probability (fun s hs => (hs (Finset.mem_univ _)).elim)

end Elimination
universe w
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
  (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)]

theorem CH_eq_boundedSet : CH.{w} H O = boundedSet H O (N O) := by
  apply Set.Subset.antisymm
  · rintro p ⟨Ω,m,C,rfl⟩
    letI := m
    exact exact_finite_reduction C
  · rintro p ⟨b,rfl⟩
    exact (asFinite H O (N O) b (Nat.zero_lt_succ _)).law_mem_CH

/-- Physical orthogonal encoding of all (not only already finite) classical
network strategies. -/
theorem CH_subset_QH : CH.{w} H O ⊆ QH H O := by
  rw [CH_eq_boundedSet]
  rintro p ⟨b,rfl⟩
  exact (asFinite H O (N O) b (Nat.zero_lt_succ _)).law_mem_QH

theorem CH_isCompact : IsCompact (CH.{w} H O) := by
  rw [CH_eq_boundedSet]
  exact isCompact_boundedSet H O (N O)

end BellEmbeddings.ClassicalBound
