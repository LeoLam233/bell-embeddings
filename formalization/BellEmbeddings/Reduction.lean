import BellEmbeddings.Readout
import Mathlib.MeasureTheory.Integral.Pi

/-! Private one-party sources may always be absorbed into the recipient's
stochastic response or POVM. This is needed even when the raw network contains
no source incident to that recipient. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexOrder
namespace BellEmbeddings

namespace Network
variable {V S : Type*} [DecidableEq V]

/-- Add one independent private source at every party, regardless of whether
the party was originally covered. -/
def withPrivate (H : Network V S) : Network V (S ⊕ V) where
  support := Sum.elim H.support (fun v => {v})

@[simp] theorem withPrivate_inl (H : Network V S) (s : S) :
    H.withPrivate.support (.inl s) = H.support s := rfl
@[simp] theorem withPrivate_inr (H : Network V S) (v : V) :
    H.withPrivate.support (.inr v) = {v} := rfl

theorem exists_route_from_reduced_withPrivate [Fintype S] [Fintype V] (H : Network V S) :
    ∃ f : H.ReducedSource → S ⊕ V, ∀ t, H.reduced.support t ⊆ H.withPrivate.support (f t) := by
  apply Classical.axiomOfChoice (r := fun (t : H.ReducedSource) (j : S ⊕ V) =>
    H.reduced.support t ⊆ H.withPrivate.support j)
  intro t
  rcases (H.mem_reducedSupports_iff _).mp t.2 with ⟨⟨s,hs⟩,_,_⟩ | ⟨v,_,hv⟩
  · exact ⟨.inl s, hs.symm.subset⟩
  · exact ⟨.inr v, hv.symm.subset⟩
end Network

namespace Reduction
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]
variable {Ω : S ⊕ V → Type*} [∀ s, MeasurableSpace (Ω s)]

/-- At a party v, only the new private coordinate v is visible. -/
def privateLocal (v : V) (x : (s : H.Incident v) → Ω (.inl s.1))
    (z : Ω (.inr v)) : (s : H.withPrivate.Incident v) → Ω s.1
  | ⟨.inl s,h⟩ => x ⟨s,h⟩
  | ⟨.inr w,h⟩ => (Finset.mem_singleton.mp (show v ∈ ({w} : Finset V) from h)) ▸ z

theorem privateLocal_measurable (v : V) :
    Measurable (fun p : ((s : H.Incident v) → Ω (.inl s.1)) × Ω (.inr v) =>
      privateLocal (H := H) v p.1 p.2) := by
  apply measurable_pi_iff.mpr
  rintro ⟨s,hs⟩
  cases s with
  | inl s => exact (measurable_pi_apply (⟨s,hs⟩ : H.Incident v)).comp measurable_fst
  | inr w =>
    have hw := Finset.mem_singleton.mp (show v ∈ ({w} : Finset V) from hs)
    subst w
    exact measurable_snd

theorem privateLocal_split (v : V) (x : (s : S) → Ω (.inl s)) (z : (v : V) → Ω (.inr v)) :
    privateLocal (H := H) v (fun s => x s.1) (z v) =
      fun s : H.withPrivate.Incident v => (Equiv.sumPiEquivProdPi Ω).symm (x,z) s.1 := by
  funext s
  rcases s with ⟨s,hs⟩
  cases s with
  | inl s => rfl
  | inr w =>
    have hw := Finset.mem_singleton.mp (show v ∈ ({w} : Finset V) from hs)
    subst w; rfl

variable (C : ClassicalModel H.withPrivate O Ω)

def privateResponse (v : V) (x : (s : H.Incident v) → Ω (.inl s.1)) (a : O v) : ℝ :=
  ∫ z, C.response v (privateLocal (H := H) v x z) a ∂C.sourceLaw (.inr v)

private theorem private_integrable (v : V) (x : (s : H.Incident v) → Ω (.inl s.1)) (a : O v) :
    Integrable (fun z => C.response v (privateLocal v x z) a) (C.sourceLaw (.inr v)) := by
  letI : IsProbabilityMeasure (C.sourceLaw (.inr v)) := C.sourceLaw_probability _
  have hm := ((C.response_measurable v a).comp (privateLocal_measurable (H := H) v)).comp
    (measurable_const.prodMk measurable_id : Measurable (fun z => (x,z)))
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro z
  change ‖C.response v (privateLocal v x z) a‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg ((C.response_table v _).1 a)]
  exact (C.response_table v (privateLocal v x z)).le_one a

/-- Integrate out each fresh private source at its only recipient. -/
def stripPrivateClassical : ClassicalModel H O (fun s => Ω (.inl s)) where
  sourceLaw s := C.sourceLaw (.inl s)
  sourceLaw_probability s := C.sourceLaw_probability _
  response := privateResponse C
  response_measurable v a := by
    letI : IsProbabilityMeasure (C.sourceLaw (.inr v)) := C.sourceLaw_probability _
    exact (((C.response_measurable v a).comp
      (privateLocal_measurable (H := H) v)).stronglyMeasurable.integral_prod_right'
        (ν := C.sourceLaw (.inr v))).measurable
  response_table v x := by
    letI : IsProbabilityMeasure (C.sourceLaw (.inr v)) := C.sourceLaw_probability _
    constructor
    · intro a; exact integral_nonneg fun z => (C.response_table v _).1 a
    · change (∑ a, ∫ z, C.response v (privateLocal v x z) a ∂C.sourceLaw (.inr v)) = 1
      rw [← integral_finsetSum Finset.univ (fun a _ => private_integrable C v x a)]
      simp [(fun z => (C.response_table v (privateLocal v x z)).2)]

/-- Rebracket the arbitrary product probability measure and then use finite
Fubini to verify the *entire observed joint law* of the stripped model. -/
theorem stripPrivateClassical_law (o : Outcomes O) : (stripPrivateClassical C).law o = C.law o := by
  letI : ∀ s, IsProbabilityMeasure (C.sourceLaw s) := C.sourceLaw_probability
  let e := (MeasurableEquiv.sumPiEquivProdPi Ω).symm
  let m := (Measure.pi fun s : S => C.sourceLaw (.inl s)).prod
    (Measure.pi fun v : V => C.sourceLaw (.inr v))
  have hp := measurePreserving_sumPiEquivProdPi_symm C.sourceLaw
  have hi : Integrable (fun p => C.conditionalLaw (e p) o) m :=
    (hp.integrable_comp_emb e.measurableEmbedding).mpr (C.conditionalLaw_integrable o)
  change _ = ∫ x, C.conditionalLaw x o ∂Measure.pi C.sourceLaw
  rw [← hp.integral_comp' (fun x => C.conditionalLaw x o)]
  change _ = ∫ p, C.conditionalLaw (e p) o ∂m
  rw [integral_prod _ hi]
  unfold ClassicalModel.law
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∏ v, ∫ z, C.response v (privateLocal v (fun s => x s.1) z) (o v)
    ∂C.sourceLaw (.inr v)) = _
  rw [← integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  apply Finset.prod_congr rfl
  intro v _
  rw [privateLocal_split]
  rfl

end Reduction

section
universe w
variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)]

theorem CH_withPrivate_eq : CH.{w} H.withPrivate O = CH.{w} H O := by
  apply Set.Subset.antisymm
  · rintro p ⟨Ω,m,C,rfl⟩
    letI := m
    exact ⟨_, inferInstance, Reduction.stripPrivateClassical C,
      funext (Reduction.stripPrivateClassical_law C)⟩
  · exact CH_subset_of_route Sum.inl fun _ => Finset.Subset.rfl

/-- Raw and reduced classical network sets agree without a coverage assumption,
including empty supports, duplicates and entirely isolated parties. -/
theorem CH_reduced_eq : CH.{w} H.reduced O = CH.{w} H O := by
  obtain ⟨f,hf⟩ := H.exists_route_from_reduced_withPrivate
  have hs := CH_subset_of_route.{w} (O := O) f hf
  rw [CH_withPrivate_eq] at hs
  exact Set.Subset.antisymm hs (CH_subset_reduced_all H O)
end
end BellEmbeddings
namespace BellEmbeddings.Reduction
open Matrix
open scoped Kronecker
section Quantum
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
variable {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]
variable (q : QuantumModel H.withPrivate O)

/-- A product with every off-diagonal index one-dimensional is its diagonal
coordinate, by an actual equivalence of bases. -/
def onlyCoordinate {W : Type*} [DecidableEq W] (k : W) (d : W → ℕ)
    (h : ∀ j, 0 < d j) (h1 : ∀ j ≠ k, d j = 1) : ((j : W) → Fin (d j)) ≃ Fin (d k) where
  toFun x := x k
  invFun a := Function.update (fun j => (⟨0,h j⟩ : Fin (d j))) k a
  left_inv x := by
    funext j
    by_cases e : j = k
    · subst j; simp
    · change Function.update (fun j => (⟨0,h j⟩ : Fin (d j))) k (x k) j = x j
      rw [Function.update_of_ne e]
      apply Fin.ext
      have hlt := (x j).isLt
      have hd := h1 j e
      change 0 = (x j).val
      omega
  right_inv a := Function.update_self ..

abbrev keptDim (s : S) (v : V) := q.dim (.inl s) v
abbrev auxBasis (v : V) := Fin (q.dim (.inr v) v)

def auxSource (v : V) : SourceBasis q.dim (.inr v) ≃ auxBasis q v :=
  onlyCoordinate v _ (q.dim_pos _) (fun w hw => q.dim_absent _ _
    (by simpa only [Network.withPrivate_inr, Finset.mem_singleton] using hw))

def auxParty (v : V) : ((w : V) → Fin (q.dim (.inr w) v)) ≃ auxBasis q v :=
  onlyCoordinate v _ (fun w => q.dim_pos _ _) (fun w hw => q.dim_absent _ _
    (by simpa only [Network.withPrivate_inr, Finset.mem_singleton] using Ne.symm hw))

def partySplit (v : V) : PartyBasis q.dim v ≃ PartyBasis (keptDim q) v × auxBasis q v :=
  (Equiv.sumPiEquivProdPi (fun s => Fin (q.dim s v))).trans
    ((Equiv.refl _).prodCongr (auxParty q v))

def globalSplit : GlobalBasis q.dim ≃ GlobalBasis (keptDim q) × ((v : V) → auxBasis q v) :=
  (Equiv.sumPiEquivProdPi (SourceBasis q.dim)).trans
    ((Equiv.refl _).prodCongr (Equiv.piCongrRight (auxSource q)))

def privateDensity (v : V) : DensityMatrix (auxBasis q v) where
  matrix := (q.state (.inr v)).matrix.submatrix (auxSource q v).symm (auxSource q v).symm
  positive := (q.state _).positive.submatrix _
  trace_one := by
    change (∑ i, (q.state (.inr v)).matrix ((auxSource q v).symm i) ((auxSource q v).symm i)) = 1
    rw [(auxSource q v).symm.sum_comp (fun i => (q.state (.inr v)).matrix i i)]
    exact (q.state _).trace_one

abbrev splitPOVM (v : V) : POVM (PartyBasis (keptDim q) v × auxBasis q v) (O v) :=
  Routing.reindexPOVM (q.measure v) (partySplit q v).symm

/-- An unnormalized matrix-unit test of the readout trace identity gives
its exact entry formula; no commutativity of the effect and source is used. -/
theorem effectReadout_entries {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (η : DensityMatrix J) (E : Matrix (I × J) (I × J) ℂ) (i j : I) :
    Readout.effectReadout η.matrix η.positive E j i =
      ∑ a, ∑ b, η.matrix a b * E (j,b) (i,a) := by
  have h := Readout.trace_mul_effectReadout (Matrix.single i j 1) η.matrix η.positive E
  rw [Matrix.trace_single_mul, one_smul] at h
  rw [h]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.single, ite_and]

def stripPrivateQuantum : QuantumModel H O where
  dim := keptDim q
  dim_pos s v := q.dim_pos (.inl s) v
  dim_absent s v hv := q.dim_absent (.inl s) v hv
  state s := q.state (.inl s)
  measure v := Readout.readoutPOVM (privateDensity q v) (splitPOVM q v)

theorem privateDensity_eval (v : V) (i j : GlobalBasis q.dim) :
    (privateDensity q v).matrix ((globalSplit q i).2 v) ((globalSplit q j).2 v) =
      (q.state (.inr v)).matrix (i (.inr v)) (j (.inr v)) := by
  change (q.state (.inr v)).matrix ((auxSource q v).symm (auxSource q v (i (.inr v))))
    ((auxSource q v).symm (auxSource q v (j (.inr v)))) = _
  simp

theorem splitPOVM_eval (v : V) (o : O v) (i j : GlobalBasis q.dim) :
    (splitPOVM q v).effect o ((fun s => (globalSplit q i).1 s v), (globalSplit q i).2 v)
      ((fun s => (globalSplit q j).1 s v), (globalSplit q j).2 v) =
      (q.measure v).effect o (fun s => i s v) (fun s => j s v) := by
  change (q.measure v).effect o
    ((partySplit q v).symm (partySplit q v (fun s => i s v)))
    ((partySplit q v).symm (partySplit q v (fun s => j s v))) = _
  simp

theorem prod_double_sum {D : V → Type*} [∀ v, Fintype (D v)]
    (F : (v : V) → D v → D v → ℂ) :
    (∏ v, ∑ a, ∑ b, F v a b) =
    ∑ a : (v : V) → D v, ∑ b : (v : V) → D v, ∏ v, F v (a v) (b v) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_sum]

theorem stripPrivateQuantum_law (o : Outcomes O) : (stripPrivateQuantum q).law o = q.law o := by
  let W := fun (i j : GlobalBasis (keptDim q)) => ∏ s, (q.state (.inl s)).matrix (i s) (j s)
  let F := fun (i j : GlobalBasis (keptDim q)) (v : V) (a b : auxBasis q v) =>
    (privateDensity q v).matrix a b *
      (splitPOVM q v).effect (o v) ((fun s => j s v),b) ((fun s => i s v),a)
  let D := (v : V) → auxBasis q v
  let G := GlobalBasis (keptDim q)
  have hfull : q.law o =
      (∑ i : G × D, ∑ j : G × D, W i.1 j.1 * ∏ v, F i.1 j.1 v (i.2 v) (j.2 v)).re := by
    rw [q.law_entries]
    congr 1
    apply Fintype.sum_equiv (globalSplit q)
    intro i
    apply Fintype.sum_equiv (globalSplit q)
    intro j
    dsimp only [F,W]
    simp_rw [Finset.prod_mul_distrib, privateDensity_eval, splitPOVM_eval]
    rw [Fintype.prod_sum_type, mul_assoc]
    rfl
  rw [hfull,(stripPrivateQuantum q).law_entries]
  congr 1
  change (∑ i : G, ∑ j : G, W i j *
    ∏ v, Readout.effectReadout ((privateDensity q v).matrix) (privateDensity q v).positive
      ((splitPOVM q v).effect (o v)) (fun s => j s v) (fun s => i s v)) = _
  simp_rw [effectReadout_entries (privateDensity q _) _ _ _]
  change (∑ i : G, ∑ j : G, W i j * ∏ v, ∑ a, ∑ b, F i j v a b) = _
  simp_rw [prod_double_sum, Finset.mul_sum]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset D))]

end Quantum
end BellEmbeddings.Reduction

namespace BellEmbeddings
variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
  (H : Network V S) (O : V → Type*) [∀ v, Fintype (O v)]

theorem QH_withPrivate_eq : QH H.withPrivate O = QH H O := by
  apply Set.Subset.antisymm
  · rintro p ⟨q,rfl⟩
    exact ⟨Reduction.stripPrivateQuantum q, funext (Reduction.stripPrivateQuantum_law q)⟩
  · exact QH_subset_of_route Sum.inl fun _ => Finset.Subset.rfl

/-- Reduction is also exact for quantum network laws, even at isolated parties. -/
theorem QH_reduced_eq : QH H.reduced O = QH H O := by
  obtain ⟨f,hf⟩ := H.exists_route_from_reduced_withPrivate
  have hs := QH_subset_of_route (O := O) f hf
  rw [QH_withPrivate_eq] at hs
  exact Set.Subset.antisymm hs (QH_subset_reduced_all H O)
end BellEmbeddings
