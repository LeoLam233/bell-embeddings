import BellEmbeddings.NetworkLimits
import BellEmbeddings.QuantumInverse
import BellEmbeddings.Classification
import BellEmbeddings.Reduction
import BellEmbeddings.Forest

/-! Raw-network nonclosedness in §5.2, for *all* networks whose reduced
incidence has a crossing, and classification (i) ↔ (iii). -/
namespace BellEmbeddings.NonclosureApplications
noncomputable section
open Crossing NetworkLimits QuantumCompactness Filter
open scoped Topology

variable {V Src : Type} [Fintype V] [Fintype Src] [DecidableEq V] [DecidableEq Src]

/-- The frame is literal crossing geometry in the *reduced* support set, not
a model interface. Its existence is proved below for every nonlaminar network. -/
structure Frame (H : Network V Src) where
  u : V
  v : V
  s : H.ReducedSource
  t : H.ReducedSource
  z : H.ReducedSource
  us : u ∈ s.val
  vs : v ∉ s.val
  vt : v ∈ t.val
  ut : u ∉ t.val
  uz : u ∈ z.val
  vz : v ∈ z.val

theorem frame_exists (H : Network V Src) (hn : ¬ H.reduced.Laminar) : Nonempty (Frame H) := by
  obtain ⟨u,v,hc⟩ := Classification.CHSH.exists_crossing_of_not_laminar H.reduced hn
  obtain ⟨s,t,z,hus,hvs,hvt,hut,huz,hvz⟩ := exists_source_roles H.reduced u v hc
  exact ⟨⟨u,v,s,t,z,hus,hvs,hvt,hut,huz,hvz⟩⟩

variable {H : Network V Src}
namespace Frame
abbrev out (F : Frame H) (X Y A B : Type) := fun w => Output F.s.val F.t.val F.u F.v w X Y A B
abbrev binary (F : Frame H) (n : ℕ) := F.out (Fin n) (Fin n) Bool Bool
abbrev encoded (F : Frame H) {n : ℕ} (p : Behavior (Fin n) (Fin n) Bool Bool) :=
  iota F.s.val F.t.val F.u F.v (uniform n) (uniform n) p

/-- Exact and closed image tested in the *original raw* network, not just its
maximal-support simplification. Both directions apply to every valid input
table, including those which are not quantum. -/
theorem raw_image_iff (F : Frame H) {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (hμpos : ∀ x, 0 < μ x) (hνpos : ∀ y, 0 < ν y) (p : Behavior X Y A B) (hp : IsBehavior p) :
    (iota F.s.val F.t.val F.u F.v μ ν p ∈ QH H (F.out X Y A B) ↔ p ∈ Cq X Y A B) ∧
    (iota F.s.val F.t.val F.u F.v μ ν p ∈ closure (QH H (F.out X Y A B)) ↔ p ∈ Cqa X Y A B) := by
  classical
  rw [← QH_reduced_eq H (F.out X Y A B)]
  have hs := Classification.CHSH.reduced_source_maximal H F.s
  have ht := Classification.CHSH.reduced_source_maximal H F.t
  exact ⟨iota_mem_QH_iff H.reduced F.u F.v F.s F.t F.z F.us F.vs F.vt F.ut F.uz F.vz hs ht
      μ ν hμ hν hμpos hνpos p hp,
    iota_mem_closure_QH_iff H.reduced F.u F.v F.s F.t F.z F.us F.vs F.vt F.ut F.uz F.vz hs ht
      μ ν hμ hν hμpos hνpos p hp⟩

/-- Combined quantitative topological assertion for one actual network law. -/
def MissesWithDivergence (F : Frame H) (n : ℕ) (p : Outcomes (F.binary n) → ℝ) : Prop :=
  p ∈ closure (QH H (F.binary n)) \ QH H (F.binary n) ∧
  (∃ q : ℕ → QuantumModel H (F.binary n), Tendsto (fun k => (q k).law) atTop (𝓝 p)) ∧
  ∀ q : ℕ → QuantumModel H (F.binary n), Tendsto (fun k => (q k).law) atTop (𝓝 p) →
    Tendsto (fun k => largestShare H (F.binary n) (q k)) atTop atTop

theorem transfer_missing (F : Frame H) {n : ℕ} [NeZero n] (p : Behavior (Fin n) (Fin n) Bool Bool)
    (hp : p ∈ Cqa (Fin n) (Fin n) Bool Bool \ Cq (Fin n) (Fin n) Bool Bool) :
    F.MissesWithDivergence n (F.encoded p) := by
  obtain ⟨he,hc⟩ := F.raw_image_iff _ _ (uniform_law n) (uniform_law n) (uniform_pos n) (uniform_pos n)
    p (isBehavior_of_mem_Cqa p hp.1)
  have hm : F.encoded p ∈ closure (QH H (F.binary n)) \ QH H (F.binary n) := ⟨hc.mpr hp.1,fun q => hp.2 (he.mp q)⟩
  exact ⟨hm,missing_approximants H (F.binary n) _ hm⟩

/-- The concrete 25-output missing point. It has the stated quadratic entries,
exactly ten outputs at each Bell party, and the divergence conclusion for
every possible realizing sequence in the original network. -/
theorem five_witness (F : Frame H) :
    F.MissesWithDivergence 5 (F.encoded (FiveLimit.table FiveLimit.endpoint)) ∧
    (∀ o, F.encoded (FiveLimit.table FiveLimit.endpoint) o ∈ Subfield.closure ({Real.sqrt 5} : Set ℝ)) ∧
    Fintype.card (F.binary 5 F.u) = 10 ∧ Fintype.card (F.binary 5 F.v) = 10 ∧
    ∀ w, w ≠ F.u → w ≠ F.v → Fintype.card (F.binary 5 w) ≤ 25 := by
  refine ⟨F.transfer_missing _ FiveLimit.explicit_missing_point,
    five_iota_mem_quadratic F.s.val F.t.val F.u F.v F.us F.vt,?_⟩
  exact binary_cards 5 F.s.val F.t.val F.u F.v F.us F.vs F.vt F.ut

/-- The sharper nine-output witness from the independently verified
three-setting binary Bell theorem. No algebraicity is claimed for this point. -/
theorem nine_witness (F : Frame H) :
    ∃ p ∈ Cqa (Fin 3) (Fin 3) Bool Bool \ Cq (Fin 3) (Fin 3) Bool Bool,
    F.MissesWithDivergence 3 (F.encoded p) ∧
    Fintype.card (F.binary 3 F.u) = 6 ∧ Fintype.card (F.binary 3 F.v) = 6 ∧
    ∀ w, w ≠ F.u → w ≠ F.v → Fintype.card (F.binary 3 w) ≤ 9 := by
  obtain ⟨p,hp⟩ := I3322Bridge.missing_point
  exact ⟨p,hp,F.transfer_missing p hp,binary_cards 3 F.s.val F.t.val F.u F.v F.us F.vs F.vt F.ut⟩

end Frame

/-- In particular, a nonlaminar raw network has a concrete fixed tuple of
nonempty alphabets of size at most nine for which QH is genuinely not closed. -/
theorem exists_nonclosed_nine (H : Network V Src) (hn : ¬ H.reduced.Laminar) :
    ∃ F : Frame H, (∀ w, Fintype.card (F.binary 3 w) ≤ 9) ∧ ¬ IsClosed (QH H (F.binary 3)) := by
  obtain ⟨F⟩ := frame_exists H hn
  obtain ⟨p,_,hm,hu,hv,hw⟩ := F.nine_witness
  refine ⟨F,?_,?_⟩
  · intro w
    by_cases h : w = F.u
    · subst w; omega
    by_cases h' : w = F.v
    · subst w; omega
    exact hw w h h'
  · exact fun hc => hm.1.2 (hc.closure_subset hm.1.1)

/-- Main classification equivalence (i) ↔ (iii), without uniform dimension,
output cardinal or source assumptions. The original raw H is used in QH. -/
theorem laminar_iff_quantum_closed (H : Network V Src) :
    H.reduced.Laminar ↔ ∀ (O : V → Type) [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]
        [∀ v, Nonempty (O v)], IsClosed (QH H O) := by
  constructor
  · exact fun hl O _ _ _ => Forest.raw_laminar_quantum_closed H hl O
  · intro hall
    by_contra hn
    obtain ⟨F,_,hF⟩ := exists_nonclosed_nine H hn
    exact hF (hall (F.binary 3))

end
end BellEmbeddings.NonclosureApplications
