import BellEmbeddings.ClassificationStatement
import BellEmbeddings.FixedEncoding
import BellEmbeddings.ReadoutPaper
import BellEmbeddings.FourTriplesExample
import BellEmbeddings.ForestSharedSeed
import BellEmbeddings.DilationMulti

/-!
# Bell embeddings: publication roots

This entry point collects the paper's original proof. Sections 2–4, the
finite-output witnesses and Appendix A have no FMS hypothesis. The only
literature input to the classification below is the `Cqa` part of Fu–Miller–
Slofstra, *Communications in Mathematical Physics* 406 (2025), 96, Theorem 1.1
(DOI `10.1007/s00220-024-05229-7`), exactly as used in §5.3.

The principal unconditional roots are `Forest.raw_forest_simulation`,
`Readout.classical_paper_readout`, `Readout.quantum_paper_readout`,
`Crossing.robust_bell_embedding`, `NonclosureApplications.Frame.raw_image_iff`,
`Crossing.iota_mem_CH_iff`, `Crossing.quantum_distance_bounds`,
`Crossing.classical_distance_bounds`, `Classification.CHSH.raw_network_witness`,
`Classification.CHSH.laminar_iff_classical_separation`,
`Classification.CHSH.four_triples_example`, `Classification.CHSH.four_triples_plus_all`,
`NonclosureApplications.Frame.five_witness`, `NonclosureApplications.Frame.nine_witness`,
`QuantumCompactness.dimension_diverges`, `FiveLimit.explicit_missing_point`,
`FiveLimit.coordinates_exact`, and `ClassificationStatement.classification_proved_implications`.
`DilationMulti.Cqa_eq_closure_projective` identifies the finite mixed-POVM model's
closure with the pure projective convention of the cited Bell theorem.
No FMS, KMS, or Artin construction is imported by this entry point.
-/

namespace BellEmbeddings.PaperMain

open Classification FixedEncoding ClassificationStatement

/-- A rectangular Bell table index in the order (Alice setting, Bob setting,
Alice answer, Bob answer). All four cardinalities vary independently. -/
abbrev RectIndices (nx ny na nb : ℕ) := (Fin nx × Fin ny) × (Fin na × Fin nb)

def rectBehavior {nx ny na nb : ℕ} (p : RectIndices nx ny na nb → ℝ) :
    Behavior (Fin nx) (Fin ny) (Fin na) (Fin nb) :=
  fun x y a b => p ((x,y),(a,b))

/-- Promise of exact real algebraic entries and a nonnegative, normalized
conditional probability table, with no further promise about the table. -/
def FMSValid (nx ny na nb : ℕ) (c : Alphabet (RectIndices nx ny na nb)) : Prop :=
  ∃ p, Represents c p ∧ IsBehavior (rectBehavior p)

/-- Membership in the closure of genuine finite-dimensional Bell laws. -/
def FMSYes (nx ny na nb : ℕ) (c : Alphabet (RectIndices nx ny na nb)) : Prop :=
  ∃ p, Represents c p ∧ rectBehavior p ∈ Cqa (Fin nx) (Fin ny) (Fin na) (Fin nb)

/-- The `qa` conclusion of FMS Theorem 1.1, on exact real algebraic input
encoded by defining polynomials and rational isolating intervals. The one
universal threshold is chosen *before* the four fixed cardinalities, each of
which must strictly exceed it. This proposition is a literature parameter,
not an axiom or a proof of FMS. -/
def FMS1_1_Cqa : Prop :=
  ∃ threshold : ℕ, ∀ nx ny na nb : ℕ,
    threshold < nx → threshold < ny → threshold < na → threshold < nb →
    ¬ DecidesOn (FMSValid nx ny na nb) (FMSYes nx ny na nb)

/-- The crossing implication of §5.3 with one threshold for *all* original
finite networks, and one common alphabet of `m²` symbols at every party.
The exact-code reduction and closure membership preservation are proved in
FixedEncoding. -/
theorem original_networks_uniform (fms : FMS1_1_Cqa) :
    ∃ threshold : ℕ, ∀ (V Src : Type) [Fintype V] [DecidableEq V]
      [Fintype Src] [DecidableEq Src] (H : Network V Src), ¬ H.reduced.Laminar →
      ∀ m : ℕ, threshold < m →
        ¬ DecidesOn ValidNetwork (YesNetwork H (Common V m)) := by
  obtain ⟨threshold, hard⟩ := fms
  refine ⟨threshold, ?_⟩
  intro V Src _ _ _ _ H hn m hm D
  let : NeZero m := ⟨Nat.ne_of_gt ((Nat.zero_le threshold).trans_lt hm)⟩
  exact hard m m m m hm hm hm hm (decidesOn_fixed_pullback H hn m D)

section Network

universe w
variable {V Src : Type} [Fintype V] [DecidableEq V] [Fintype Src] [DecidableEq Src]

/-- The same fixed-alphabet conclusion for given party/source label types. -/
theorem fixed_crossing_undecidable (fms : FMS1_1_Cqa) :
    ∃ threshold : ℕ, ∀ (H : Network V Src), ¬ H.reduced.Laminar →
      ∀ m : ℕ, threshold < m →
        ¬ DecidesOn ValidNetwork (YesNetwork H (Common V m)) := by
  obtain ⟨threshold, hard⟩ := original_networks_uniform fms
  exact ⟨threshold, hard V Src⟩

/-- The decidability equivalence, using only the explicitly cited external
result for the nonlaminar direction. -/
theorem fixed_membership_iff_laminar (fms : FMS1_1_Cqa) (H : Network V Src) :
    H.reduced.Laminar ↔ FixedMembershipDecidable H := by
  constructor
  · exact (classification_proved_implications.{0} H).2.2
  · intro dec
    by_contra hn
    obtain ⟨threshold, hard⟩ := fixed_crossing_undecidable (V:=V) (Src:=Src) fms
    let m := threshold + 1
    let O := Common V m
    have neg := hard H hn m (Nat.lt_succ_self threshold)
    let : NeZero m := ⟨Nat.succ_ne_zero threshold⟩
    exact neg (dec O (Fintype.card (Outcomes O)) (Fintype.equivFin (Outcomes O)))

/-- The four-way Classification Theorem 1.1 of the Bell embeddings paper.
The hypotheses of the paper's other principal roots are unaffected. -/
theorem classification (fms : FMS1_1_Cqa) (H : Network V Src) :
    (H.reduced.Laminar ↔ ModelsEqual.{w} H) ∧
    (H.reduced.Laminar ↔ ModelsClosed H) ∧
    (H.reduced.Laminar ↔ FixedMembershipDecidable H) :=
  ⟨(classification_proved_implications.{w} H).1,
   (classification_proved_implications.{w} H).2.1,
   fixed_membership_iff_laminar fms H⟩

end Network

end BellEmbeddings.PaperMain
