import BellEmbeddings.Crossing

namespace BellEmbeddings.Crossing
open Finset
noncomputable section
variable {I J U V X Y A B : Type*}

section RawClassicalInverse
open MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]

/-- A full nuisance profile with just the indicated source replaced by a fresh draw. -/
def refresh (s : S) (p : (∀ s, Ω s) × (∀ s, Ω s)) : ∀ s, Ω s :=
  Function.update p.1 s (p.2 s)

theorem refresh_preserving (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (s : S) :
    MeasurePreserving (refresh (Ω:=Ω) s) ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have h := (Readout.measurePreserving_selectClassical μ (fun t => decide (t = s))).comp
    (Readout.measurePreserving_zipCopies μ)
  convert h using 1
  funext p i
  by_cases hi : i = s
  · subst i; simp [refresh, Function.comp_def, Readout.selectClassical]
  · simp [refresh, Function.comp_def, Readout.selectClassical, hi]

/-- Two fresh setting-source profiles can be sampled independently of a single
common nuisance draw without changing the entire original product law. -/
theorem refresh_twice_preserving (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s t : S) :
    let P := Measure.pi μ
    MeasurePreserving (fun p : (∀ i, Ω i) × ((∀ i, Ω i) × (∀ i, Ω i)) =>
      refresh t (refresh s (p.1,p.2.1),p.2.2)) (P.prod (P.prod P)) P := by
  dsimp only
  let P := Measure.pi μ
  exact (refresh_preserving μ t).comp
    (((refresh_preserving μ s).prod (MeasurePreserving.id P)).comp
      ((measurePreserving_prodAssoc P P P).symm MeasurableEquiv.prodAssoc))

theorem integrate_preserving {D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
    {f : D → E} {m : Measure D} {n : Measure E} (hf : MeasurePreserving f m n)
    (g : E → ℝ) (hg : Measurable g) : (∫ x, g (f x) ∂m) = ∫ y, g y ∂n := by
  simpa only [hf.map_eq] using (integral_map hf.aemeasurable
    (hg.aestronglyMeasurable : AEStronglyMeasurable g (m.map f))).symm

variable [Fintype V] [DecidableEq V] {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

/-- A directly measurable coarse-graining of one party's *original* response. -/
def answerAt [DecidableEq A] (C : ClassicalModel H O Ω) (u : V) (a : O u → A)
    (z : ∀ s, Ω s) := push a (C.response u (fun h => z h.1))

theorem answerAt_table [DecidableEq A] [Fintype A] (C : ClassicalModel H O Ω)
    (u : V) (a : O u → A) (z : ∀ s, Ω s) : IsTable (answerAt C u a z) :=
  finitePush_isTable _ _ (C.response_table u _)

theorem answerAt_measurable [DecidableEq A] (C : ClassicalModel H O Ω)
    (u : V) (a : O u → A) (i : A) : Measurable (fun z => answerAt C u a z i) := by
  unfold answerAt push
  apply Finset.measurable_fun_sum
  intro o _
  by_cases h : a o = i
  · simp only [h, ite_true]
    exact (C.response_measurable u o).comp (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1)
  · simp [h]

theorem answerAt_local [DecidableEq A] (C : ClassicalModel H O Ω) (u : V) (a : O u → A)
    {x y : ∀ t, Ω t} (h : ∀ i : H.Incident u, x i.1 = y i.1) :
    answerAt C u a x = answerAt C u a y := by
  unfold answerAt
  rw [show (fun i : H.Incident u => x i.1) = (fun i : H.Incident u => y i.1) from funext h]

/-- The two source-only reporters, simultaneously sampled from the actual arbitrary
hidden-variable network, determine *one* Bell local behavior on all input rows.
The two endpoint parties keep their original stochastic answer responses.
No finite hidden-space assumption or regular disintegration is used. -/
theorem raw_independent_readout_Cloc [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    (C : ClassicalModel H O Ω) (u v : V) (s t : S)
    (hst : s ≠ t) (hut : u ∉ H.support t) (hvs : v ∉ H.support s)
    (a : O u → A) (b : O v → B) (d : X → Ω s → ℝ) (g : Y → Ω t → ℝ)
    (hd : ∀ x, Measurable (d x)) (hg : ∀ y, Measurable (g y))
    (hd₁ : ∀ ξ, IsTable (fun x => d x ξ)) (hg₁ : ∀ η, IsTable (fun y => g y η)) :
    ∃ Q ∈ Cloc X Y A B, ∀ x y i j,
      (∫ z : (∀ h, Ω h), (d x (z s) * answerAt C u a z i) *
        (g y (z t) * answerAt C v b z j) ∂(Measure.pi C.sourceLaw)) =
      (∫ ξ, d x ξ ∂(C.sourceLaw s)) * (∫ η, g y η ∂(C.sourceLaw t)) * Q x y i j := by
  letI := C.sourceLaw_probability
  let P := Measure.pi C.sourceLaw
  let K (zu : (∀ h, Ω h) × (∀ h, Ω h)) := answerAt C u a (refresh s zu)
  let L (zv : (∀ h, Ω h) × (∀ h, Ω h)) := answerAt C v b (refresh t zv)
  obtain ⟨Q,hQ,hrows⟩ := independent_readout_Cloc P P P
    (fun x ξ => d x (ξ s)) (fun y η => g y (η t))
    (fun x => (hd x).comp (measurable_pi_apply s)) (fun y => (hg y).comp (measurable_pi_apply t))
    (fun x ξ => ⟨(hd₁ (ξ s)).1 x,(hd₁ (ξ s)).le_one x⟩)
    (fun y η => ⟨(hg₁ (η t)).1 y,(hg₁ (η t)).le_one y⟩)
    K L
    (fun i => (answerAt_measurable C u a i).comp (refresh_preserving C.sourceLaw s).measurable)
    (fun j => (answerAt_measurable C v b j).comp (refresh_preserving C.sourceLaw t).measurable)
    (fun p => answerAt_table C u a _) (fun p => answerAt_table C v b _)
  refine ⟨Q,hQ,?_⟩
  intro x y i j
  let F (z : ∀ h, Ω h) := (d x (z s) * answerAt C u a z i) * (g y (z t) * answerAt C v b z j)
  let R (p : (∀ h, Ω h) × ((∀ h, Ω h) × (∀ h, Ω h))) :=
    refresh t (refresh s (p.1,p.2.1),p.2.2)
  have hR : MeasurePreserving R (P.prod (P.prod P)) P := refresh_twice_preserving C.sourceLaw s t
  have hF : Measurable F := (((hd x).comp (measurable_pi_apply s)).mul
    (answerAt_measurable C u a i)).mul (((hg y).comp (measurable_pi_apply t)).mul
    (answerAt_measurable C v b j))
  have rng (z : ∀ h, Ω h) : 0 ≤ F z ∧ F z ≤ 1 := by
    have q := answerAt_table C u a z
    have r := answerAt_table C v b z
    have hl := mul_le_one₀ ((hd₁ (z s)).le_one x) (q.1 i) (q.le_one i)
    have hr := mul_le_one₀ ((hg₁ (z t)).le_one y) (r.1 j) (r.le_one j)
    have nl := mul_nonneg ((hd₁ (z s)).1 x) (q.1 i)
    have nr := mul_nonneg ((hg₁ (z t)).1 y) (r.1 j)
    exact ⟨mul_nonneg nl nr, mul_le_one₀ hl nr hr⟩
  have hi : Integrable (fun p => F (R p)) (P.prod (P.prod P)) := by
    apply (integrable_const (1:ℝ)).mono' (hF.comp hR.measurable).aestronglyMeasurable
    exact ae_of_all _ fun p => by simpa [Real.norm_eq_abs, abs_of_nonneg (rng _).1] using (rng (R p)).2
  have Rform (z ξ η : ∀ h, Ω h) : F (R (z,(ξ,η))) =
      (d x (ξ s) * K (z,ξ) i) * (g y (η t) * L (z,η) j) := by
    have ha : answerAt C u a (R (z,(ξ,η))) = K (z,ξ) := by
      apply answerAt_local
      intro h
      exact Function.update_of_ne (fun e : h.1 = t => hut (e ▸ h.2)) _ _
    have hb : answerAt C v b (R (z,(ξ,η))) = L (z,η) := by
      apply answerAt_local
      intro h
      by_cases h' : h.1 = t
      · obtain ⟨i,hi⟩ := h
        change i = t at h'
        subst i
        simp [R,refresh]
      · change Function.update (Function.update z s (ξ s)) t (η t) h.1 =
          Function.update z t (η t) h.1
        simp [Function.update_of_ne h', Function.update_of_ne (fun e : h.1 = s => hvs (e ▸ h.2))]
    simp only [F, ha, hb]
    simp [R, refresh, Function.update_of_ne hst]
  have eqrows := hrows x y i j
  have ex := integrate_preserving (measurePreserving_eval C.sourceLaw s) (d x) (hd x)
  have ey := integrate_preserving (measurePreserving_eval C.sourceLaw t) (g y) (hg y)
  change (∫ z, F z ∂P) = _
  rw [← integrate_preserving hR F hF, integral_prod _ hi]
  calc
    _ = ∫ z, ∫ p : (∀ h, Ω h) × (∀ h, Ω h),
          (d x (p.1 s) * K (z,p.1) i) * (g y (p.2 t) * L (z,p.2) j)
          ∂(P.prod P) ∂P := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun p => Rform z p.1 p.2)
    _ = _ := by rw [eqrows]; exact congrArg (fun r => r * Q x y i j) (congrArg₂ (· * ·) ex ey)

end RawClassicalInverse

section CouplingAssembly
variable [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem first_joint [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → ℝ) (K : I → J → ℝ) (h : ∀ i, ∑ j, K i j = 1) :
    push Prod.fst (joint p K) = p := by
  classical
  funext i
  simp only [push, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i]
  · simp [joint, ← Finset.mul_sum, h]
  · intro j hj; simp [hj]

theorem bellJoint_table (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P) : IsTable (bellJoint μ ν P) := by
  classical
  constructor
  · intro z
    exact mul_nonneg (mul_nonneg (hμ.1 _) (hν.1 _)) ((hP _ _).1 _)
  · rw [← sum_push (fun z : (X×Y)×(A×B) => z.1) (bellJoint μ ν P)]
    change ∑ xy, push Prod.fst (joint (prodLaw μ ν) (fun (s : X×Y) (a : A×B) => P s.1 s.2 a.1 a.2)) xy = 1
    rw [first_joint _ _ (fun s => (hP _ _).2), Fintype.sum_prod_type]
    simp [prodLaw, ← Finset.mul_sum,hν.2,hμ.2]

theorem decode_iota (S T : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ T)
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (μ : X → ℝ) (ν : Y → ℝ) (P : Behavior X Y A B) :
    push (decodeTuple S T u v hu hv) (iota S T u v μ ν P) = bellJoint μ ν P := by
  classical
  unfold iota
  rw [push_comp, show (decodeTuple S T u v hu hv ∘ encodeTuple (X:=X) (Y:=Y) (A:=A) (B:=B) S T u v)
      = id from funext (decode_encode S T u v hu hv), push_id]

theorem encoded_priorX (S T : Finset V) (u v r : V) (hr : r ∈ S)
    [DecidableEq X] (μ : X → ℝ) (ν : Y → ℝ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    push (fun o : Outcomes (fun w => Output S T u v w X Y A B) => (o r).1.1 hr)
      (iota S T u v μ ν P) = μ := by
  classical
  unfold iota
  rw [push_comp]
  change push ((Prod.fst : X × Y → X) ∘ Prod.fst) (bellJoint μ ν P) = μ
  rw [← push_comp]
  change push _ (push Prod.fst (joint (prodLaw μ ν) _)) = μ
  rw [first_joint _ _ (fun s => (hP _ _).2)]
  exact first_joint μ (fun _ => ν) (fun _ => hν.2)

theorem encoded_priorY (S T : Finset V) (u v r : V) (hr : r ∈ T)
    [DecidableEq Y] (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    push (fun o : Outcomes (fun w => Output S T u v w X Y A B) => (o r).1.2 hr)
      (iota S T u v μ ν P) = ν := by
  classical
  unfold iota
  rw [push_comp]
  change push ((Prod.snd : X × Y → Y) ∘ Prod.fst) (bellJoint μ ν P) = ν
  rw [← push_comp]
  change push _ (push Prod.fst (joint (prodLaw μ ν) _)) = ν
  rw [first_joint _ _ (fun s => (hP _ _).2)]
  funext y
  simp [push,prodLaw,Fintype.sum_prod_type,← Finset.sum_mul,hμ.2]

/-- A zero-probability event on every encoded outcome costs at most the *single*
network TV error, regardless of the number of parties in the event. -/
theorem impossible_event_le [Fintype I] [Fintype J] [DecidableEq J] (c : I → J)
    (p : I → ℝ) (R : J → ℝ) (hp : IsTable p) (hR : IsTable R)
    (g : J → Bool) (hg : ∀ i, g (c i) = false) : push g R true ≤ tv R (push c p) := by
  have e := event_le_tv g R (push c p) (by simp only [sum_push,hp.2,hR.2])
  rw [push_comp] at e
  have hz : push (g ∘ c) p true = 0 := by simp [push, Function.comp_def, hg]
  rw [hz,sub_zero] at e
  exact (le_abs_self _).trans e

/-- Quantitative assembly for either model, *once an actual physical experiment
has furnished its finite observed joint*. The only replacements in a coupled
outcome are the two setting labels. The original Bell-party marginal, each
preserved reporter marginal, and each discrepancy are counted exactly once. -/
theorem robust_of_joint_coupling {D : Type*} [Fintype D]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (S T : Finset V) (u v r t : V) (hu : u ∈ S) (hv : v ∈ T) (hr : r ∈ S) (ht : t ∈ T)
    (μ μ' : X → ℝ) (ν ν' : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν) (hm : IsTable μ')
    (P Q : Behavior X Y A B) (hP : IsBehavior P) (hQ : IsBehavior Q)
    (R : Outcomes (fun w => Output S T u v w X Y A B) → ℝ) (ε : ℝ) (n m : ℕ)
    (herr : tv R (iota S T u v μ ν P) ≤ ε)
    (w : D → ℝ) (hn : ∀ d, 0 ≤ w d) (x x' : D → X) (y y' : D → Y) (ab : D → A×B)
    (hobs : push (fun d => ((x d,y d),ab d)) w = push (decodeTuple S T u v hu hv) R)
    (hnew : push (fun d => ((x' d,y' d),ab d)) w = bellJoint μ' ν' Q)
    (hμ' : μ' = push (fun o : Outcomes (fun w => Output S T u v w X Y A B) => (o r).1.1 hr) R)
    (hν' : ν' = push (fun o : Outcomes (fun w => Output S T u v w X Y A B) => (o t).1.2 ht) R)
    (hx : (∑ d, if x d = x' d then 0 else w d) ≤ (n:ℝ) * ε)
    (hy : (∑ d, if y d = y' d then 0 else w d) ≤ (m:ℝ) * ε) :
    dPi μ ν P Q ≤ ((n:ℝ) + m + 3) * ε := by
  classical
  let E := iota S T u v μ ν P
  have hext := tv_push_le (decodeTuple S T u v hu hv) R E
  rw [show push (decodeTuple S T u v hu hv) E = bellJoint μ ν P from decode_iota _ _ _ _ _ _ _ _ _] at hext
  have hset := tv_two_settings x x' y y' ab w hn
  rw [hobs,hnew,tv_comm] at hset
  have tr := tv_triangle (bellJoint μ' ν' Q) (push (decodeTuple S T u v hu hv) R) (bellJoint μ ν P)
  have hactual : tv (bellJoint μ' ν' Q) (bellJoint μ ν P) ≤ ((n+1:ℕ):ℝ) * ε + (m:ℝ)*ε := by
    dsimp only [E] at hext
    push_cast
    linarith
  have hmx : tv μ μ' ≤ ε := by
    rw [tv_comm,hμ',← encoded_priorX S T u v r hr μ ν hν P hP]
    exact (tv_push_le _ _ _).trans herr
  have hny : tv ν ν' ≤ ε := by
    rw [tv_comm,hν',← encoded_priorY S T u v t ht μ ν hμ P hP]
    exact (tv_push_le _ _ _).trans herr
  have result := robust_reweight μ μ' ν ν' (fun s a => P s.1 s.2 a.1 a.2)
    (fun s a => Q s.1 s.2 a.1 a.2) ε (n+1) (m+1) hm.1 hm.2 hν.1 hν.2
    (fun s => (hQ _ _).1) (fun s => (hQ _ _).2) hmx hny (by
      change tv (bellJoint μ' ν' Q) (bellJoint μ ν P) ≤ _
      push_cast at hactual ⊢
      linarith)
  change tv (bellJoint μ ν P) (bellJoint μ ν Q) ≤ _
  change tv (bellJoint μ ν P) (bellJoint μ ν Q) ≤ _ at result
  push_cast at result
  linarith

end CouplingAssembly

section IndependentExperiments
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

def probabilityMixture (m : Measure Ω) (k : Ω → I → ℝ) : I → ℝ :=
  fun i => ∫ z, k z i ∂m

theorem kernel_integrable [Fintype I] (m : Measure Ω) [IsProbabilityMeasure m]
    (k : Ω → I → ℝ) (h : ∀ z, IsTable (k z)) (hm : ∀ i, Measurable (fun z => k z i))
    (i : I) : Integrable (fun z => k z i) m := by
  apply (integrable_const (1:ℝ)).mono' (hm i).aestronglyMeasurable
  exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg ((h _).1 _)] using (h z).le_one i

theorem probabilityMixture_table [Fintype I] (m : Measure Ω) [IsProbabilityMeasure m]
    (k : Ω → I → ℝ) (h : ∀ z, IsTable (k z)) (hm : ∀ i, Measurable (fun z => k z i)) :
    IsTable (probabilityMixture m k) := by
  constructor
  · intro i; exact integral_nonneg fun z => (h z).1 i
  · unfold probabilityMixture
    rw [← integral_finsetSum Finset.univ (fun i _ => kernel_integrable m k h hm i)]
    simp [(fun z => (h z).2)]

theorem push_measurable [Fintype I] [DecidableEq J] (p : Ω → I → ℝ)
    (hm : ∀ i, Measurable (fun z => p z i)) (f : I → J) (j : J) :
    Measurable (fun z => push f (p z) j) := by
  unfold push
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h : f i = j <;> simp [h,hm]

theorem push_probabilityMixture [Fintype I] [DecidableEq J]
    (m : Measure Ω) [IsProbabilityMeasure m] (k : Ω → I → ℝ)
    (h : ∀ z, IsTable (k z)) (hm : ∀ i, Measurable (fun z => k z i)) (f : I → J) :
    push f (probabilityMixture m k) = probabilityMixture m (fun z => push f (k z)) := by
  classical
  funext j
  unfold push probabilityMixture
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i = j <;> simp [hi]
  · intro i _
    by_cases hi : f i = j <;> simp [hi,kernel_integrable m k h hm i]

theorem prodLaw_table [Fintype I] [Fintype J] (p : I → ℝ) (q : J → ℝ)
    (hp : IsTable p) (hq : IsTable q) : IsTable (prodLaw p q) := by
  exact ⟨fun i => mul_nonneg (hp.1 _) (hq.1 _), by
    simp [prodLaw,Fintype.sum_prod_type,← Finset.mul_sum,hq.2,hp.2]⟩

theorem push_prodMap {K L : Type*} [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq L]
    (f : I → K) (g : J → L) (p : I → ℝ) (q : J → ℝ) :
    push (Prod.map f g) (prodLaw p q) = prodLaw (push f p) (push g q) := by
  classical
  funext ⟨k,l⟩
  simp only [push,prodLaw,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (j : J) (i : I) => (if f i = k then p i else 0) * (if g j = l then q j else 0))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hf : f i = k <;> by_cases hg : g j = l <;> simp [hf,hg]

theorem push_fst_prod [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → ℝ) (q : J → ℝ) (hq : IsTable q) : push Prod.fst (prodLaw p q) = p :=
  first_joint p (fun _ => q) (fun _ => hq.2)

theorem push_snd_prod [Fintype I] [Fintype J] [DecidableEq J]
    (p : I → ℝ) (q : J → ℝ) (hp : IsTable p) : push Prod.snd (prodLaw p q) = q := by
  classical
  funext j
  simp [push,prodLaw,Fintype.sum_prod_type,← Finset.sum_mul,hp.2]

theorem push_swap_prod [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : I → ℝ) (q : J → ℝ) : push Prod.swap (prodLaw p q) = prodLaw q p := by
  classical
  funext ⟨j,i⟩
  unfold push
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i, Fintype.sum_eq_single j]
  · simp [prodLaw,mul_comm]
  · intro k hk; simp [hk]
  · intro k hk; simp [hk]

end IndependentExperiments

section ClassicalCoupling
open MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]
variable [Fintype V] [DecidableEq V] {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

/-- The *actual pair of observed outputs* under an arbitrary network model is a
mixture of products of the two original local responses, including every nuisance
source. This follows from product measures and rectangular output events. -/
theorem raw_classical_pair (C : ClassicalModel H O Ω) (u v : V) (hne : u ≠ v)
    [∀ l, DecidableEq (O l)] :
    push (fun o : Outcomes O => (o u,o v)) C.law = probabilityMixture (Measure.pi C.sourceLaw)
      (fun z => prodLaw (C.response u (fun h => z h.1)) (C.response v (fun h => z h.1))) := by
  classical
  funext ⟨i,j⟩
  let F : ∀ w, Finset (O w) := Function.update (Function.update (fun _ => Finset.univ) u {i}) v {j}
  have hu : F u = {i} := by simp [F,Function.update_of_ne hne]
  have hv : F v = {j} := by simp [F]
  have ho : ∀ w, w ≠ u → w ≠ v → F w = Finset.univ := by
    intro w hwu hwv; simp [F,Function.update_of_ne hwv,Function.update_of_ne hwu]
  have hset : Fintype.piFinset F = Finset.univ.filter (fun o : Outcomes O => (o u,o v) = (i,j)) := by
    ext o
    simp only [Fintype.mem_piFinset,mem_filter,mem_univ,true_and,Prod.mk.injEq]
    constructor
    · intro h; exact ⟨by simpa [hu] using h u, by simpa [hv] using h v⟩
    · intro ⟨hi,hj⟩ w
      by_cases wu : w = u
      · subst w; simpa [hu] using hi
      · by_cases wv : w = v
        · subst w; simpa [hv] using hj
        · simp [ho w wu wv]
  have e := Readout.classical_pair_rectangle C u v hne F ho
  rw [hu,hv,hset,Finset.sum_filter] at e
  simpa only [Finset.sum_singleton, push,probabilityMixture,prodLaw] using e

/-- Conditional law of an actual full response pair and two independently run
source-only readouts. In the classical model a common reporter is permissible:
the two fresh local sampling coins are independent even then. -/
def coupledK [Fintype X] [Fintype Y] (C : ClassicalModel H O Ω) (u v : V) (s t : S)
    (d : Ω s → X → ℝ) (g : Ω t → Y → ℝ) (z : ∀ h, Ω h) :
    ((O u × O v) × (X × Y)) → ℝ :=
  prodLaw (prodLaw (C.response u fun h => z h.1) (C.response v fun h => z h.1))
    (prodLaw (d (z s)) (g (z t)))

theorem coupledK_table [Fintype X] [Fintype Y] (C : ClassicalModel H O Ω) (u v : V) (s t : S)
    (d : Ω s → X → ℝ) (g : Ω t → Y → ℝ)
    (hd : ∀ ξ, IsTable (d ξ)) (hg : ∀ η, IsTable (g η)) (z : ∀ h, Ω h) :
    IsTable (coupledK C u v s t d g z) :=
  prodLaw_table _ _ (prodLaw_table _ _ (C.response_table u _) (C.response_table v _))
    (prodLaw_table _ _ (hd _) (hg _))

theorem coupledK_measurable [Fintype X] [Fintype Y] (C : ClassicalModel H O Ω) (u v : V) (s t : S)
    (d : Ω s → X → ℝ) (g : Ω t → Y → ℝ)
    (hd : ∀ x, Measurable (fun ξ => d ξ x)) (hg : ∀ y, Measurable (fun η => g η y))
    (p : (O u × O v) × (X × Y)) : Measurable (fun z => coupledK C u v s t d g z p) :=
  (((C.response_measurable u p.1.1).comp (measurable_pi_iff.mpr fun h => measurable_pi_apply h.1)).mul
   ((C.response_measurable v p.1.2).comp (measurable_pi_iff.mpr fun h => measurable_pi_apply h.1))).mul
   (((hd p.2.1).comp (measurable_pi_apply s)).mul ((hg p.2.2).comp (measurable_pi_apply t)))

/-- Coarse-grained observable label of a reporter's physical source-only kernel. -/
def readKernel [DecidableEq X] (C : ClassicalModel H O Ω) (s : S) (r : V)
    (f : O r → X) (ξ : Ω s) : X → ℝ := push f (fun o => Readout.classicalReadout C s r o ξ)

theorem readKernel_table [DecidableEq X] [Fintype X] (C : ClassicalModel H O Ω) (s : S) (r : V)
    (f : O r → X) (ξ : Ω s) : IsTable (readKernel C s r f ξ) :=
  finitePush_isTable _ _ (Readout.classicalReadout_table C s r ξ)

theorem readKernel_measurable [DecidableEq X] (C : ClassicalModel H O Ω) (s : S) (r : V)
    (f : O r → X) (x : X) : Measurable (fun ξ => readKernel C s r f ξ x) :=
  push_measurable _ (fun o => Readout.classicalReadout_measurable C s r o) f x

def coupledLaw [Fintype X] [Fintype Y] (C : ClassicalModel H O Ω) (u v : V) (s t : S)
    (d : Ω s → X → ℝ) (g : Ω t → Y → ℝ) :=
  probabilityMixture (Measure.pi C.sourceLaw) (coupledK C u v s t d g)

variable [Fintype X] [Fintype Y]
variable (C : ClassicalModel H O Ω) (u v : V) (s t : S)
variable (d : Ω s → X → ℝ) (g : Ω t → Y → ℝ)
variable (hd : ∀ ξ, IsTable (d ξ)) (hg : ∀ η, IsTable (g η))
variable (md : ∀ x, Measurable (fun ξ => d ξ x)) (mg : ∀ y, Measurable (fun η => g η y))

include hd hg md mg in
theorem coupledLaw_table : IsTable (coupledLaw C u v s t d g) := by
  letI := C.sourceLaw_probability
  exact probabilityMixture_table _ _ (coupledK_table C u v s t d g hd hg)
    (coupledK_measurable C u v s t d g md mg)

include hd hg md mg in
theorem coupled_original [∀ l, DecidableEq (O l)] (hne : u ≠ v) :
    push Prod.fst (coupledLaw C u v s t d g) = push (fun o : Outcomes O => (o u,o v)) C.law := by
  letI := C.sourceLaw_probability
  unfold coupledLaw
  rw [push_probabilityMixture _ _ (coupledK_table C u v s t d g hd hg)
    (coupledK_measurable C u v s t d g md mg), raw_classical_pair C u v hne]
  congr 1
  funext z
  exact first_joint _ (fun _ : O u × O v => prodLaw (d (z s)) (g (z t)))
    (fun _ => (prodLaw_table _ _ (hd _) (hg _)).2)

include hd hg md mg in
theorem coupled_first [DecidableEq X] [∀ l, DecidableEq (O l)] (f : O u → X) :
    push (fun i : (O u × O v) × (X × Y) => (f i.1.1,i.2.1))
      (coupledLaw C u v s t d g) =
    probabilityMixture (Measure.pi C.sourceLaw)
      (fun z => prodLaw (answerAt C u f z) (d (z s))) := by
  letI := C.sourceLaw_probability
  unfold coupledLaw
  rw [push_probabilityMixture _ _ (coupledK_table C u v s t d g hd hg)
    (coupledK_measurable C u v s t d g md mg)]
  congr 1
  funext z
  unfold coupledK
  rw [show (fun i : (O u × O v) × (X × Y) => (f i.1.1,i.2.1)) =
    Prod.map (f ∘ Prod.fst) Prod.fst from rfl, push_prodMap, ← push_comp,
    push_fst_prod _ _ (C.response_table v _), push_fst_prod _ _ (hg _)]
  rfl

include hd hg md mg in
theorem coupled_second [DecidableEq Y] [∀ l, DecidableEq (O l)] (f : O v → Y) :
    push (fun i : (O u × O v) × (X × Y) => (f i.1.2,i.2.2))
      (coupledLaw C u v s t d g) =
    probabilityMixture (Measure.pi C.sourceLaw)
      (fun z => prodLaw (answerAt C v f z) (g (z t))) := by
  letI := C.sourceLaw_probability
  unfold coupledLaw
  rw [push_probabilityMixture _ _ (coupledK_table C u v s t d g hd hg)
    (coupledK_measurable C u v s t d g md mg)]
  congr 1
  funext z
  unfold coupledK
  rw [show (fun i : (O u × O v) × (X × Y) => (f i.1.2,i.2.2)) =
    Prod.map (f ∘ Prod.snd) Prod.snd from rfl, push_prodMap, ← push_comp,
    push_snd_prod _ _ (C.response_table u _), push_snd_prod _ _ (hd _)]
  rfl

/-- The physical pair consisting of the Bell party and a reporter using only
its s share is exactly the corresponding observed marginal of the joint coupling.
This statement is about the raw network law of the actual replacement model. -/
theorem physicalReadout_pair [DecidableEq X] [∀ l, DecidableEq (O l)]
    (r : V) (hur : u ≠ r) (hr : r ∈ H.support s) (f : O u → X) (fr : O r → X) :
    push (fun o : Outcomes O => (f (o u),fr (o r))) (Readout.readoutClassicalModel C s r hr).law =
    probabilityMixture (Measure.pi C.sourceLaw)
      (fun z => prodLaw (answerAt C u f z) (readKernel C s r fr (z s))) := by
  letI := C.sourceLaw_probability
  let D := Readout.readoutClassicalModel C s r hr
  let k (z : ∀ h, Ω h) := prodLaw (D.response u fun h => z h.1) (D.response r fun h => z h.1)
  have hk (z : ∀ h, Ω h) : IsTable (k z) := prodLaw_table _ _ (D.response_table u _) (D.response_table r _)
  have hm (o : O u × O r) : Measurable (fun z => k z o) :=
    ((D.response_measurable u o.1).comp (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1)).mul
      ((D.response_measurable r o.2).comp (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1))
  change push (Prod.map f fr ∘ (fun o : Outcomes O => (o u,o r))) D.law = _
  rw [← push_comp, raw_classical_pair D u r hur]
  change push (Prod.map f fr) (probabilityMixture (Measure.pi C.sourceLaw) k) = _
  rw [push_probabilityMixture _ k hk hm]
  congr 1
  funext z
  rw [show k z = prodLaw (D.response u fun h => z h.1) (D.response r fun h => z h.1) from rfl,
    push_prodMap]
  simp [D, Readout.readoutClassicalModel, hur, answerAt,readKernel]

include hd hg md mg in
theorem coupled_new_Bell [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [∀ l, DecidableEq (O l)]
    (hst : s ≠ t) (hut : u ∉ H.support t) (hvs : v ∉ H.support s)
    (a : O u → A) (b : O v → B) :
    ∃ Q ∈ Cloc X Y A B,
      push (fun i : (O u × O v) × (X × Y) => (i.2,(a i.1.1,b i.1.2)))
        (coupledLaw C u v s t d g) =
      bellJoint (probabilityMixture (C.sourceLaw s) d) (probabilityMixture (C.sourceLaw t) g) Q := by
  letI := C.sourceLaw_probability
  obtain ⟨Q,hQ,he⟩ := raw_independent_readout_Cloc C u v s t hst hut hvs a b
    (fun x ξ => d ξ x) (fun y η => g η y) md mg hd hg
  refine ⟨Q,hQ,?_⟩
  unfold coupledLaw
  rw [push_probabilityMixture _ _ (coupledK_table C u v s t d g hd hg)
    (coupledK_measurable C u v s t d g md mg)]
  let F := fun i : (O u × O v) × (X×Y) => (i.2,(a i.1.1,b i.1.2))
  have hrow (z : ∀ h, Ω h) : push F (coupledK C u v s t d g z) =
      prodLaw (prodLaw (d (z s)) (g (z t))) (prodLaw (answerAt C u a z) (answerAt C v b z)) := by
    change push (Prod.swap ∘ Prod.map (Prod.map a b) id) (prodLaw _ _) = _
    rw [← push_comp,push_prodMap,push_prodMap,push_id,push_swap_prod]
    rfl
  change probabilityMixture _ (fun z => push F _) = _
  simp_rw [hrow]
  funext ⟨⟨x,y⟩,i,j⟩
  calc
    _ = ∫ z, (d (z s) x * answerAt C u a z i) * (g (z t) y * answerAt C v b z j)
        ∂(Measure.pi C.sourceLaw) := by
          apply integral_congr_ae
          apply ae_of_all
          intro z
          change (d _ _ * g _ _) * (_ * _) = _
          ring
    _ = _ := he x y i j

end ClassicalCoupling

section PathNoise
open MeasureTheory

theorem average_indicator [Fintype I] [DecidableEq X] (p : I → ℝ) (f : I → X) (x : X) :
    Readout.average p (fun i => if f i = x then 1 else 0) = push f p x := by
  simp [Readout.average,push,mul_ite]

theorem mismatch_to_pair [Fintype I] [Fintype X] [DecidableEq X]
    (w : I → ℝ) (f g : I → X) :
    (∑ i, if f i = g i then 0 else w i) =
    Readout.average (push (fun i => (f i,g i)) w) (fun xy => Readout.mismatch xy.1 xy.2) := by
  change _ = Readout.average (Readout.pushMass w (fun i => (f i,g i))) _
  rw [← Readout.average_pushMass w (fun i => (f i,g i)) (fun xy => Readout.mismatch xy.1 xy.2)]
  simp [Readout.average,Readout.mismatch,mul_ite]

theorem zero_encoded_discord [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J] (r : J → ℝ)
    (hr : IsTable r) (c : I → J) (p : I → ℝ) (hp : IsTable p)
    (f : J → ℕ → X) (n : ℕ) (hc : ∀ i k, k ≤ n → f (c i) k = f (c i) 0) :
    Readout.average r (fun j => Readout.discord (f j) n) ≤ tv r (push c p) := by
  classical
  let bad (j : J) := decide (¬ ∀ k ≤ n, f j k = f j 0)
  have no (i : I) : bad (c i) = false := by simpa [bad] using hc i
  have h := impossible_event_le c p r hp hr bad no
  convert h using 1
  unfold Readout.average push
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : ∀ k ≤ n, f j k = f j 0
  · have hb : bad j = false := decide_eq_false_iff_not.mpr (fun he => he h)
    simp only [Readout.discord,if_pos h,hb,mul_zero,Bool.false_eq_true,ite_false]
  · have hb : bad j = true := decide_eq_true h
    simp only [Readout.discord,if_neg h,hb,mul_one,ite_true]

variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)]
variable [Fintype V] [DecidableEq V] {H : Network V S} {O : V → Type*} [∀ v, Fintype (O v)]

set_option maxHeartbeats 1500000 in
theorem physicalReadout_prior [Fintype X] [DecidableEq X] [∀ v, DecidableEq (O v)]
    (C : ClassicalModel H O Ω) (s : S) (u r : V) (hne : u ≠ r) (hr : r ∈ H.support s)
    (f : O u → X) (g : O r → X) :
    push (fun o : Outcomes O => g (o r)) (Readout.readoutClassicalModel C s r hr).law =
    probabilityMixture (C.sourceLaw s) (readKernel C s r g) := by
  letI := C.sourceLaw_probability
  have t (z : ∀ h, Ω h) : IsTable (prodLaw (answerAt C u f z) (readKernel C s r g (z s))) :=
    prodLaw_table _ _ (answerAt_table _ _ _ _) (readKernel_table _ _ _ _ _)
  have m (i : X × X) : Measurable (fun z => prodLaw (answerAt C u f z) (readKernel C s r g (z s)) i) :=
    (answerAt_measurable _ _ _ _).mul ((readKernel_measurable _ _ _ _ _).comp (measurable_pi_apply s))
  change push (Prod.snd ∘ (fun o : Outcomes O => (f (o u),g (o r)))) _ = _
  rw [← push_comp, physicalReadout_pair C u s r hne hr f g, push_probabilityMixture _ _ t m]
  have hpush (z : ∀ h, Ω h) : push Prod.snd (prodLaw (answerAt C u f z) (readKernel C s r g (z s))) = readKernel C s r g (z s) := push_snd_prod _ _ (answerAt_table C u f z)
  simp_rw [hpush]
  funext x
  exact integrate_preserving (measurePreserving_eval C.sourceLaw s) _ (readKernel_measurable C s r g x)

/-- The one-share lemma and an actual pair marginal of the simultaneous experiment
give both the total mismatch bound and the precisely preserved label prior. -/
theorem source_coupling_guarantees [Fintype X] [DecidableEq X] [∀ v, DecidableEq (O v)]
    {D Z : Type*} [Fintype D] [Fintype Z] (C : ClassicalModel H O Ω) (s : S)
    (maximal : ∀ t ≠ s, ¬ H.support s ⊆ H.support t) {n : ℕ} (hn : 0 < n)
    (e : Fin (n+1) ≃ H.support s) (F : ∀ l, O l → X)
    (c : Z → Outcomes O) (p : Z → ℝ) (hp : IsTable p)
    (he : ∀ z k, k ≤ n → F (Readout.pathVertex e k) (c z (Readout.pathVertex e k)) =
      F (Readout.pathVertex e 0) (c z (Readout.pathVertex e 0)))
    (w : D → ℝ) (x x' : D → X)
    (hpair : push (fun d => (x d,x' d)) w =
      push (fun o : Outcomes O =>
        (F (Readout.pathVertex e 0) (o (Readout.pathVertex e 0)),
         F (Readout.pathVertex e n) (o (Readout.pathVertex e n))))
      (Readout.readoutClassicalModel C s (Readout.pathVertex e n) (Readout.pathVertex_mem e n)).law) :
    (∑ d, if x d = x' d then 0 else w d) ≤ (n:ℝ) * tv C.law (push c p) ∧
    probabilityMixture (C.sourceLaw s)
      (readKernel C s (Readout.pathVertex e n) (F (Readout.pathVertex e n))) =
      push (fun o : Outcomes O => F (Readout.pathVertex e n) (o (Readout.pathVertex e n))) C.law := by
  classical
  let path := Readout.pathVertex e
  let L := fun (o : Outcomes O) k => F (path k) (o (path k))
  let meas := Readout.readoutClassicalModel C s (path n) (Readout.pathVertex_mem e n)
  have hs := Readout.classical_singleShare_readout C s maximal hn e F
  dsimp only at hs
  obtain ⟨prior,chain,tailBound⟩ := hs
  have hends : path 0 ≠ path n := by
    intro e'
    have h := congrArg (Readout.pathPos e) e'
    change Readout.pathPos e (Readout.pathVertex e 0) = Readout.pathPos e (Readout.pathVertex e n) at h
    rw [Readout.pos_pathVertex _ _ (by omega),Readout.pos_pathVertex _ _ (by omega)] at h
    omega
  constructor
  · rw [mismatch_to_pair,hpair]
    have ht := Readout.average_pushMass meas.law (fun o => (L o 0,L o n))
      (fun xy => Readout.mismatch xy.1 xy.2)
    apply ht.ge.trans
    exact (chain.trans tailBound).trans <|
      mul_le_mul_of_nonneg_left (zero_encoded_discord C.law C.law_isTable c p hp L n he) (by positivity)
  · rw [← physicalReadout_prior C s (path 0) (path n) hends (Readout.pathVertex_mem e n) (F _) (F _)]
    funext b
    simpa only [average_indicator] using prior b

theorem exists_path_at (T : Finset V) (u : V) (hu : u ∈ T) (hcard : 2 ≤ T.card) :
    ∃ n : ℕ, ∃ e : Fin (n+1) ≃ T, n+1 = T.card ∧ 0 < n ∧ Readout.pathVertex e 0 = u := by
  classical
  let n := T.card-1
  have hc : n + 1 = T.card := by dsimp [n]; omega
  let e0 := Fintype.equivOfCardEq (α:=Fin (n+1)) (β:=T) (by simpa using hc)
  let e := (Equiv.swap (0 : Fin (n+1)) (e0.symm ⟨u,hu⟩)).trans e0
  refine ⟨n,e,hc,by dsimp [n]; omega,?_⟩
  change (e (0 : Fin (n+1))).val = u
  simp [e]

end PathNoise

section ClassicalRoot
open MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

theorem push_irrel (i i' : Fintype I) (d d' : DecidableEq J) (f : I → J) (w : I → ℝ) :
    @push I J i d f w = @push I J i' d' f w := by
  cases Subsingleton.elim i i'
  cases Subsingleton.elim d d'
  rfl

theorem path_ends_ne {n : ℕ} (T : Finset V) (e : Fin (n+1) ≃ T) (hn : 0 < n) :
    Readout.pathVertex e 0 ≠ Readout.pathVertex e n := by
  intro he
  have hh := congrArg (Readout.pathPos e) he
  rw [Readout.pos_pathVertex _ _ (by omega),Readout.pos_pathVertex _ _ (by omega)] at hh
  omega

set_option maxHeartbeats 2400000 in
/-- Classical half of the Robust Bell Embedding Theorem, for the paper's full raw
classical-model semantics with arbitrary independent measurable source spaces.
A single local Bell behavior acts on *every* input, including unsupported readouts,
and the target P may be signalling. The constant is exactly |S|+|T|+1. -/
theorem robust_classical_model (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P)
    {Ω : S → Type*} [∀ h, MeasurableSpace (Ω h)]
    (C : ClassicalModel H (fun w => Output (H.support s) (H.support t) u v w X Y A B) Ω) :
    ∃ Q ∈ Cloc X Y A B, dPi μ ν P Q ≤
      ((H.support s).card + (H.support t).card + 1 : ℝ) *
      tv C.law (iota (H.support s) (H.support t) u v μ ν P) := by
  classical
  letI := C.sourceLaw_probability
  let O := fun w => Output (H.support s) (H.support t) u v w X Y A B
  have hne : u ≠ v := fun e => hvs (e ▸ hus)
  have hst : s ≠ t := fun e => hut (e ▸ hus)
  have hzS : z ≠ s := fun e => hvs (e ▸ hvz)
  have hzT : z ≠ t := fun e => hut (e ▸ huz)
  obtain ⟨r₀,hrs,hrz⟩ := Finset.not_subset.mp (hsmax z hzS)
  obtain ⟨w₀,hwt,hwz⟩ := Finset.not_subset.mp (htmax z hzT)
  have ks : 2 ≤ (H.support s).card := Finset.one_lt_card.mpr ⟨r₀,hrs,u,hus,fun h => hrz (h ▸ huz)⟩
  have kt : 2 ≤ (H.support t).card := Finset.one_lt_card.mpr ⟨w₀,hwt,v,hvt,fun h => hwz (h ▸ hvz)⟩
  obtain ⟨n,e,en,posN,start⟩ := exists_path_at _ u hus ks
  obtain ⟨m,j,jm,posM,start'⟩ := exists_path_at _ v hvt kt
  let r := Readout.pathVertex e n
  let w := Readout.pathVertex j m
  have hr : r ∈ H.support s := Readout.pathVertex_mem e n
  have hw : w ∈ H.support t := Readout.pathVertex_mem j m
  have ur : u ≠ r := start ▸ path_ends_ne _ e posN
  have vw : v ≠ w := start' ▸ path_ends_ne _ j posM
  let fx (l : V) (o : O l) : X := if h : l ∈ H.support s then o.1.1 h else Classical.choice inferInstance
  let gy (l : V) (o : O l) : Y := if h : l ∈ H.support t then o.1.2 h else Classical.choice inferInstance
  let a (o : O u) : A := o.2.1 rfl
  let b (o : O v) : B := o.2.2 rfl
  let d := readKernel C s r (fx r)
  let g := readKernel C t w (gy w)
  let hd := readKernel_table C s r (fx r)
  let hg := readKernel_table C t w (gy w)
  let md := readKernel_measurable C s r (fx r)
  let mg := readKernel_measurable C t w (gy w)
  let D := (O u × O v) × (X×Y)
  let p : D → ℝ := coupledLaw C u v s t d g
  let outX (k : D) := fx u k.1.1
  let outY (k : D) := gy v k.1.2
  let qX (k : D) := k.2.1
  let qY (k : D) := k.2.2
  let answer (k : D) := (a k.1.1,b k.1.2)
  let enc := encodeTuple (X:=X) (Y:=Y) (A:=A) (B:=B) (H.support s) (H.support t) u v
  let wP := bellJoint μ ν P
  let eTV := tv C.law (iota (H.support s) (H.support t) u v μ ν P)
  have xpair := (coupled_first C u v s t d g hd hg md mg (fx u)).trans
    (physicalReadout_pair C u s r ur hr (fx u) (fx r)).symm
  have ypair := (coupled_second C u v s t d g hd hg md mg (gy v)).trans
    (physicalReadout_pair C v t w vw hw (gy v) (gy w)).symm
  have xsource := source_coupling_guarantees C s hsmax posN e fx enc wP
    (bellJoint_table μ ν hμ hν P hP) (fun w k _ => by
      simp only [enc,fx,Readout.pathVertex_mem e k,Readout.pathVertex_mem e 0,
        dite_true,encodeTuple]) p outX qX (by rw [start]; exact xpair)
  have ysource := source_coupling_guarantees C t htmax posM j gy enc wP
    (bellJoint_table μ ν hμ hν P hP) (fun w k _ => by
      simp only [enc,gy,Readout.pathVertex_mem j k,Readout.pathVertex_mem j 0,
        dite_true,encodeTuple]) p outY qY (by rw [start']; exact ypair)
  obtain ⟨Q,hlocal,hnew⟩ := coupled_new_Bell C u v s t d g hd hg md mg hst hut hvs a b
  have original := coupled_original C u v s t d g hd hg md mg hne
  have hobs : push (fun i => ((outX i,outY i),answer i)) p =
      push (decodeTuple (H.support s) (H.support t) u v hus hvt) C.law := by
    let tag (i : O u × O v) := ((fx u i.1,gy v i.2),(a i.1,b i.2))
    change push (tag ∘ Prod.fst) p = _
    have hor : push Prod.fst p = push (fun o : Outcomes O => (o u,o v)) C.law := by
      convert original using 1 <;> apply push_irrel
    rw [← push_comp,hor,push_comp]
    congr 1
    funext o
    simp [tag,Function.comp_def,fx,gy,hus,hvt,a,b,decodeTuple]
  have hm := probabilityMixture_table (C.sourceLaw s) d hd md
  have cp := coupledLaw_table C u v s t d g hd hg md mg
  have hmx := xsource.2
  change probabilityMixture (C.sourceLaw s) d = push (fun o : Outcomes O => fx r (o r)) C.law at hmx
  have hmy := ysource.2
  change probabilityMixture (C.sourceLaw t) g = push (fun o : Outcomes O => gy w (o w)) C.law at hmy
  have hroot := robust_of_joint_coupling (H.support s) (H.support t) u v r w hus hvt hr hw
    μ (probabilityMixture (C.sourceLaw s) d) ν (probabilityMixture (C.sourceLaw t) g)
    hμ hν hm P Q hP (cloc_isBehavior hlocal) C.law eTV n m (le_refl _)
    p cp.1 outX qX outY qY answer hobs hnew
    (by rw [hmx]; congr 1; funext o; exact dif_pos hr)
    (by rw [hmy]; congr 1; funext o; exact dif_pos hw)
    (by refine xsource.1.trans_eq ?_; exact congrArg (fun q => (n:ℝ) * tv C.law q) (push_irrel _ _ _ _ enc wP))
    (by refine ysource.1.trans_eq ?_; exact congrArg (fun q => (m:ℝ) * tv C.law q) (push_irrel _ _ _ _ enc wP))
  refine ⟨Q,hlocal,?_⟩
  change dPi μ ν P Q ≤ _ * eTV
  rw [← en,← jm]
  push_cast
  linarith

universe w
/-- Set-level form, uniformly over the hidden-variable universe. -/
theorem robust_classical (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P)
    (R : Outcomes (fun w => Output (H.support s) (H.support t) u v w X Y A B) → ℝ)
    (hR : R ∈ CH.{w} H _) :
    ∃ Q ∈ Cloc X Y A B, dPi μ ν P Q ≤
      ((H.support s).card + (H.support t).card + 1 : ℝ) *
      tv R (iota (H.support s) (H.support t) u v μ ν P) := by
  rcases hR with ⟨Ω,m,C,rfl⟩
  letI := m
  exact robust_classical_model H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP C

/-- Corollary 4.2, first exact-image equality, without a finite-source
restriction in the antecedent. -/
theorem iota_mem_CH_iff (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (mfull : ∀ x, 0 < μ x) (nfull : ∀ y, 0 < ν y)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    iota (H.support s) (H.support t) u v μ ν P ∈ CH.{w} H _ ↔ P ∈ Cloc X Y A B := by
  constructor
  · intro h
    obtain ⟨Q,hq,hb⟩ := robust_classical H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP _ h
    have hz : dPi μ ν P Q = 0 := le_antisymm (by simpa using hb) (tv_nonneg _ _)
    exact (dPi_eq_zero_iff μ ν mfull nfull P Q).mp hz ▸ hq
  · exact iota_mem_CH_of_Cloc H u v s t z hus hvt huz hvz μ ν hμ hν P

theorem classical_bell_nonempty : (Cloc X Y A B).Nonempty := by
  classical
  let f : (X→A)×(Y→B) := (fun _ => Classical.choice inferInstance, fun _ => Classical.choice inferInstance)
  let w (g : (X→A)×(Y→B)) : ℝ := if f = g then 1 else 0
  exact ⟨_,w,⟨fun g => by dsimp only [w]; split <;> norm_num,by simp [w]⟩,fun _ _ _ _ => rfl⟩

/-- Corollary 4.2, both infimal-distance inequalities on the classical model sets. -/
theorem classical_distance_bounds (H : Network V S) (u v : V) (s t z : S)
    (hus : u ∈ H.support s) (hvs : v ∉ H.support s)
    (hvt : v ∈ H.support t) (hut : u ∉ H.support t)
    (huz : u ∈ H.support z) (hvz : v ∈ H.support z)
    (hsmax : ∀ h ≠ s, ¬ H.support s ⊆ H.support h)
    (htmax : ∀ h ≠ t, ¬ H.support t ⊆ H.support h)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : IsTable μ) (hν : IsTable ν)
    (P : Behavior X Y A B) (hP : IsBehavior P) :
    let κ : ℝ := (H.support s).card + (H.support t).card + 1
    let enc := iota (H.support s) (H.support t) u v μ ν
    κ⁻¹ * distanceTo (dPi μ ν) P (Cloc X Y A B) ≤ distanceTo tv (enc P) (CH.{w} H _) ∧
      distanceTo tv (enc P) (CH.{w} H _) ≤ distanceTo (dPi μ ν) P (Cloc X Y A B) := by
  dsimp only
  apply distance_sandwich _ _ (fun p q => tv_nonneg _ _) tv_nonneg _ _ _ _ _ (by positivity)
    classical_bell_nonempty
  · intro q hq
    exact iota_mem_CH_of_Cloc H u v s t z hus hvt huz hvz μ ν hμ hν q hq
  · intro q _
    exact iota_isometry _ _ _ _ hus hvt _ _ _ _
  · intro R hr
    obtain ⟨q,hq,h⟩ := robust_classical H u v s t z hus hvs hvt hut huz hvz hsmax htmax μ ν hμ hν P hP R hr
    exact ⟨q,hq,by rwa [tv_comm] at h⟩

end ClassicalRoot

end

end BellEmbeddings.Crossing
