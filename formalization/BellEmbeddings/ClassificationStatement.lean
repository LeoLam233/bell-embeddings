import BellEmbeddings.NonclosureApplications
import BellEmbeddings.Algebraic

/-! Exactly the currently proved implications of the classification theorem.
The remaining nonlaminar undecidability implication is deliberately *not*
stated as a theorem or introduced as a premise. -/
namespace BellEmbeddings.ClassificationStatement
noncomputable section
universe w
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Condition (ii): equality on every fixed family of finite nonempty alphabets. -/
def ModelsEqual (H : Network V S) : Prop :=
  ∀ (O : V → Type) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)],
    QH H O = CH.{w} H O

/-- Condition (iii): closedness in ordinary coordinate topology. -/
def ModelsClosed (H : Network V S) : Prop :=
  ∀ (O : V → Type) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)],
    IsClosed (QH H O)

/-- Condition (iv): one ordinary partial-recursive machine for each fixed
alphabet family and coordinate enumeration, on the promise of exact, valid,
real algebraic probability data (individual rational polynomial/interval
codes, not real-input bits from an oracle). -/
def FixedMembershipDecidable (H : Network V S) : Prop :=
  ∀ (O : V → Type) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)] [∀ v, Nonempty (O v)],
    ∀ (n : ℕ) (e : Outcomes O ≃ Fin n), Classification.DecidesOn
      (fun c : Algebraic.Raw.Input n => ∃ p, Algebraic.Raw.represents e c p ∧ IsTable p)
      (fun c => ∃ p, Algebraic.Raw.represents e c p ∧ p ∈ closure (QH H O))

/-- The proved portion of published Theorem 1.1 for every finite raw
hypergraph, including models on the original sources and parties. -/
theorem classification_proved_implications (H : Network V S) :
    (H.reduced.Laminar ↔ ModelsEqual.{w} H) ∧
    (H.reduced.Laminar ↔ ModelsClosed H) ∧
    (H.reduced.Laminar → FixedMembershipDecidable H) :=
  ⟨Classification.CHSH.laminar_iff_all_models_equal.{w} H,
    NonclosureApplications.laminar_iff_quantum_closed H,
    fun hl O _ _ _ _ e => Algebraic.Raw.laminar_closure_membership_decidesOn e H hl⟩
end
end BellEmbeddings.ClassificationStatement
