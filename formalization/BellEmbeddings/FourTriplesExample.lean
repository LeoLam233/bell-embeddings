import BellEmbeddings.Classification
namespace BellEmbeddings.Classification.CHSH
open Crossing
universe w
/-- A,B,C,D are 0,1,2,3. Source i misses party i. Thus s=1 is ACD,
t=0 is BCD, z=3 is ABC, and the extra source 2 is ABD. -/
def fourTriples : Network (Fin 4) (Fin 4) := ⟨fun i=>Finset.univ.erase i⟩

/-- The paper's four-party example: all four triple sources are present in the
classical infimum, not only the three used to construct the quantum witness. -/
theorem four_triples_example :
    let H:=fourTriples
    let O:=fun w=>Output (H.support 1) (H.support 0) 0 1 w Bool Bool Bool Bool
    let p:=networkLaw H 1 0 0 1
    (∀w,Fintype.card (O w)=4) ∧ p∈QH H O ∧ p∉CH.{w} H O ∧ Forest.separationEquations H.row p ∧
    (Real.sqrt 2-1)/28≤distanceTo tv p (CH.{w} H O) := by
  dsimp only
  have hh:=network_witness.{w} fourTriples 0 1 1 0 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hcard (i:Fin 4) : (fourTriples.support i).card=3:=by simp [fourTriples,Finset.card_erase_of_mem]
  refine ⟨?_,?_⟩
  · intro v
    rw [NetworkLimits.output_card]
    fin_cases v <;> norm_num [fourTriples]
  · simpa only [hcard,Nat.cast_ofNat,show (4:ℝ)*(3+3+1)=28 by norm_num] using (show _ from hh)

section EveryTable
variable {V S:Type} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]
/-- In fact any physical source shared by all parties suffices to realise
every probability law, regardless of the other independent sources' supports. -/
theorem any_table_with_spanning_source (H:Network V S) (s:S) (hs:H.support s=Finset.univ)
    (O:V→Type) [∀v,Fintype (O v)] [∀v,DecidableEq (O v)] [∀v,Nonempty (O v)] (p:Outcomes O→ℝ) (hp:IsTable p) :
    p∈CH.{w} H O ∧ p∈QH H O := by
  have full (t:H.ReducedSource) : t.val=Finset.univ := by
    rcases (H.mem_reducedSupports_iff _).mp t.property with ht|⟨v,he,_⟩
    · exact (ht.2.2 s (by rw [hs]; exact Finset.subset_univ _)).trans hs
    · exact False.elim ((he s) (hs ▸ Finset.mem_univ v))
  have hr (v:V) : H.reduced.row v=Finset.univ:=by
    ext t
    simp [Network.mem_row,Network.reduced,full t]
  have hl:H.reduced.Laminar:=by intro a b; right; left; rw [hr a,hr b]
  have e:=Forest.raw_forest_simulation.{w} H hl O
  have sep:Forest.separationEquations H.row p:=by
    intro A W hw x
    by_cases ha:A=∅
    · simp [ha,hp.2]
    · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr ha
      have ew:W=∅:=by
        by_contra hn
        obtain ⟨j,hj⟩:=Finset.nonempty_iff_ne_empty.mpr hn
        exact (Finset.disjoint_left.mp (hw.2 v hv j hj)) ((H.mem_row).2 (hs ▸ Finset.mem_univ v))
          ((H.mem_row).2 (hs ▸ Finset.mem_univ j))
      simp [ew,hp.2]
  have hq:p∈QH H O:=by rw [e.2.2]; exact ⟨hp,sep⟩
  exact ⟨e.1 ▸ hq,hq⟩
end EveryTable

def fourTriplesPlusAll : Network (Fin 4) (Option (Fin 4)) := ⟨fun | none=>Finset.univ | some j=>fourTriples.support j⟩

theorem four_triples_plus_all (O : Fin 4→Type) [∀v,Fintype (O v)] [∀v,DecidableEq (O v)] [∀v,Nonempty (O v)]
    (p:Outcomes O→ℝ) (hp:IsTable p) : p∈CH.{w} fourTriplesPlusAll O ∧ p∈QH fourTriplesPlusAll O :=
  any_table_with_spanning_source _ none rfl O p hp
end BellEmbeddings.Classification.CHSH
