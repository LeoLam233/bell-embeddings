import BellEmbeddings.Algebraic
import BellEmbeddings.NonclosureApplications

/-! Fixed finite encoding in §5.3 on genuine primitive-recursive codes for
isolated real algebraic coordinates. No exact-real oracle is used. -/
namespace BellEmbeddings.FixedEncoding
open BellEmbeddings.Algebraic BellEmbeddings.Algebraic.Raw
open Polynomial
open scoped Polynomial BigOperators
open BellEmbeddings.NonclosureApplications BellEmbeddings.NetworkLimits BellEmbeddings.Crossing

private theorem word_cons (a : Q) (l : Poly) : word (a::l) = val a :: word l := rfl

/-- Coefficients of P(kX), in the original Horner (lowest-coefficient first)
encoding. A finite fold suffices; no polynomial factorization or root query. -/
def scalePoly (k : Q) (l : Poly) : Poly :=
  l.foldr (fun a t => a :: t.map (mul k)) []

private theorem center_coefficients (k : Q) (l : Poly) (x : ℝ) :
    WordPoly.center x (word (l.map (mul k))) = (val k : ℝ) * WordPoly.center x (word l) := by
  induction l with
  | nil => simp [word,WordPoly.center]
  | cons a t ih =>
    simp only [List.map_cons, word_cons, WordPoly.center, val_mul, Rat.cast_mul, ih]
    ring

theorem scalePoly_eval (k : Q) (l : Poly) (x : ℝ) :
    Polynomial.aeval x (expr (scalePoly k l)) = Polynomial.aeval ((val k : ℝ) * x) (expr l) := by
  change Polynomial.aeval x (WordPoly.expression _) = Polynomial.aeval _ (WordPoly.expression _)
  simp only [← WordPoly.center_aeval]
  induction l with
  | nil => simp [scalePoly,word,WordPoly.center]
  | cons a t ih =>
    change WordPoly.center x (word (a :: (scalePoly k t).map (mul k))) = _
    simp only [word_cons, WordPoly.center, center_coefficients, ih]
    ring

private theorem prim_map_mul (k : Q) : Primrec (List.map (mul k)) :=
  Primrec.list_map Primrec.id ((prim_mul (Primrec.const k) Primrec.snd).to₂)

theorem prim_scalePoly (k : Q) : Primrec (scalePoly k) :=
  Primrec.list_foldr Primrec.id (Primrec.const [])
    ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      ((prim_map_mul k).comp (Primrec.snd.comp Primrec.snd))).to₂)

def reciprocal (n : ℕ) : Q := ((1,0), n-1)
theorem val_reciprocal (n : ℕ) (hn : 0 < n) : val (reciprocal n) = (n:ℚ)⁻¹ := by
  simp [val,reciprocal,pos,neg,den,Nat.sub_add_cancel hn,one_div]

def zeroEntry : Entry := ([zero,fromNat 1],opp (fromNat 1),fromNat 1)

/-- Exactly zero is itself a valid degree-one isolated-coordinate input. -/
theorem zeroEntry_rep : (decodeEntry zeroEntry).rep 0 := by
  simp [zeroEntry, decodeEntry, Isolated.rep, expr, word, WordPoly.expression]

def scaleEntry (k : ℕ) (e : Entry) : Entry :=
  (scalePoly (fromNat k) e.1,mul (reciprocal k) e.2.1,mul (reciprocal k) e.2.2)

theorem prim_scaleEntry (k : ℕ) : Primrec (scaleEntry k) :=
  ((prim_scalePoly (fromNat k)).comp Primrec.fst).pair
    ((prim_mul (Primrec.const _) (Primrec.fst.comp Primrec.snd)).pair
      (prim_mul (Primrec.const _) (Primrec.snd.comp Primrec.snd)))

/-- The rescaled interval still isolates exactly one root of the rescaled
polynomial; exponent growth in coefficients never changes the represented
number or enlarges the permitted promise. -/
theorem scaleEntry_rep (k : ℕ) (hk : 0 < k) (e : Entry) (x : ℝ) (hx : (decodeEntry e).rep x) :
    (decodeEntry (scaleEntry k e)).rep (x / (k:ℝ)) := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl : ((decodeEntry (scaleEntry k e)).lo : ℝ) = ((decodeEntry e).lo : ℝ) / (k:ℝ) := by
    simp [decodeEntry,scaleEntry,val_reciprocal k hk,div_eq_mul_inv,mul_comm]
  have hu : ((decodeEntry (scaleEntry k e)).hi : ℝ) = ((decodeEntry e).hi : ℝ) / (k:ℝ) := by
    simp [decodeEntry,scaleEntry,val_reciprocal k hk,div_eq_mul_inv,mul_comm]
  have hpoly (y : ℝ) : Polynomial.aeval y (decodeEntry (scaleEntry k e)).poly =
      Polynomial.aeval ((k:ℝ)*y) (decodeEntry e).poly := by
    simpa [decodeEntry,scaleEntry] using scalePoly_eval (fromNat k) e.1 y
  obtain ⟨hxl,hxu,hxz,huniq⟩ := hx
  refine ⟨hl ▸ (div_lt_div_iff_of_pos_right hkR).mpr hxl,hu ▸ (div_lt_div_iff_of_pos_right hkR).mpr hxu,?_,?_⟩
  · rw [hpoly, mul_div_cancel₀ _ hkR.ne']
    exact hxz
  · intro y hyl hyu hyz
    rw [hl] at hyl
    rw [hu] at hyu
    rw [hpoly] at hyz
    have hy := huniq ((k:ℝ)*y) (by simpa [mul_comm] using (div_lt_iff₀ hkR).mp hyl)
      (by simpa [mul_comm] using (lt_div_iff₀ hkR).mp hyu) hyz
    exact (eq_div_iff hkR.ne').mpr (by simpa [mul_comm] using hy)

/-- A single effective finite coordinate assignment: each output coordinate
has an input index to copy-and-divide, or is an invalid codeword assigned zero.
The lookup is fixed once the network and alphabets are fixed. -/
def mapCodes {n m : ℕ} (k : ℕ) (lookup : Fin m → Option (Fin n)) (c : Input n) : Input m :=
  fun j => match lookup j with | none => zeroEntry | some i => scaleEntry k (c i)

theorem prim_mapCodes {n m : ℕ} (k : ℕ) (lookup : Fin m → Option (Fin n)) :
    Primrec (mapCodes k lookup) := by
  apply Primrec.fin_curry.mpr
  apply Primrec₂.swap
  apply Primrec.fin_curry₁.mpr
  intro j
  cases h : lookup j with
  | none => simpa [mapCodes,h] using (Primrec.const (α:=Input n) zeroEntry)
  | some i =>
    simpa [mapCodes,h] using (prim_scaleEntry k).comp (Primrec.fin_app.comp Primrec.id (Primrec.const i))

abbrev Alphabet (I : Type*) [Fintype I] := Input (Fintype.card I)

def Represents {I : Type*} [Fintype I] (c : Alphabet I) (p : I → ℝ) : Prop :=
  ∀ i, (decodeEntry (c (Fintype.equivFin I i))).rep (p i)

theorem Represents.unique {I : Type*} [Fintype I] {c : Alphabet I} {p q : I → ℝ}
    (hp : Represents c p) (hq : Represents c q) : q = p :=
  funext fun i => Isolated.rep_unique (hp i) (hq i)

noncomputable def fiber {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (enc : I → J) (dec : J → I) (j : Fin (Fintype.card J)) : Option (Fin (Fintype.card I)) :=
  let b := (Fintype.equivFin J).symm j
  if enc (dec b) = b then some (Fintype.equivFin I (dec b)) else none

/-- Compose a fixed lookup with the scaling routine. The resulting program is
primitive recursive for *every* fixed finite lookup; symbol comparisons are
on fixed finite alphabets, not on a code's real root. -/
noncomputable def encodeInput {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (k : ℕ) (enc : I → J) (dec : J → I) : Alphabet I → Alphabet J :=
  mapCodes k (fiber enc dec)

theorem prim_encodeInput {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (k : ℕ) (enc : I → J) (dec : J → I) : Primrec (encodeInput k enc dec) :=
  prim_mapCodes k _

theorem rep_encodeInput {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (k : ℕ) (hk : 0 < k) (enc : I → J) (dec : J → I) (c : Alphabet I) (p : I → ℝ) (hp : Represents c p) :
    Represents (encodeInput k enc dec c) (fun b => if enc (dec b) = b then p (dec b)/(k:ℝ) else 0) := by
  intro b
  by_cases h : enc (dec b) = b
  · simpa [encodeInput,mapCodes,fiber,h] using scaleEntry_rep k hk _ (p (dec b)) (hp (dec b))
  · simpa [encodeInput,mapCodes,fiber,h] using zeroEntry_rep

abbrev BellIndices (m : ℕ) := (Fin m × Fin m) × (Fin m × Fin m)
def asBehavior {m : ℕ} (p : BellIndices m → ℝ) : Behavior (Fin m) (Fin m) (Fin m) (Fin m) :=
  fun x y a b => p ((x,y),(a,b))

/-- Promise of a genuine conditional algebraic probability table given by
isolating data, with no yes-instance or nonsignaling restriction on validity. -/
def ValidBell (m : ℕ) (c : Alphabet (BellIndices m)) : Prop :=
  ∃ p, Represents c p ∧ IsBehavior (asBehavior p)

def YesBell (m : ℕ) (c : Alphabet (BellIndices m)) : Prop :=
  ∃ p, Represents c p ∧ asBehavior p ∈ Cqa (Fin m) (Fin m) (Fin m) (Fin m)

def ValidNetwork {J : Type*} [Fintype J] (c : Alphabet J) : Prop :=
  ∃ r, Represents c r ∧ IsTable r

def YesNetwork {V Src : Type} [Fintype V] [Fintype Src] [DecidableEq V] [DecidableEq Src]
    (H : Network V Src) (O : V → Type) [∀ v, Fintype (O v)] (c : Alphabet (Outcomes O)) : Prop :=
  ∃ r, Represents c r ∧ r ∈ closure (QH H O)

section Geometry
variable {V Src : Type} [Fintype V] [Fintype Src] [DecidableEq V] [DecidableEq Src]
variable {H : Network V Src}

private abbrev Slots (F : Frame H) (m : ℕ) := F.out (Fin m) (Fin m) (Fin m) (Fin m)
abbrev Common (V : Type) (m : ℕ) := fun _ : V => Fin (m*m)

private abbrev letterEncoder (F : Frame H) (m : ℕ) (e : ∀ w, Slots F m w → Fin (m*m)) :
    BellIndices m → Outcomes (Common V m) :=
  tupleMap e ∘ encodeTuple F.s.val F.t.val F.u F.v

private abbrev letterDecoder (F : Frame H) (m : ℕ) (d : ∀ w, Fin (m*m) → Slots F m w) :
    Outcomes (Common V m) → BellIndices m :=
  decodeTuple F.s.val F.t.val F.u F.v F.us F.vt ∘ tupleMap d

private noncomputable abbrev tableMap (F : Frame H) (m : ℕ) (e : ∀ w, Slots F m w → Fin (m*m))
    (p : BellIndices m → ℝ) : Outcomes (Common V m) → ℝ :=
  pushLocal e (iota F.s.val F.t.val F.u F.v (uniform m) (uniform m) (asBehavior p))

private theorem table_entry (F : Frame H) (m : ℕ) (e : ∀ w, Slots F m w → Fin (m*m))
    (d : ∀ w, Fin (m*m) → Slots F m w) (hd : ∀ w, Function.LeftInverse (d w) (e w))
    (p : BellIndices m → ℝ) (b : Outcomes (Common V m)) :
    tableMap F m e p b =
      if letterEncoder F m e (letterDecoder F m d b) = b then p (letterDecoder F m d b)/(↑(m*m):ℝ) else 0 := by
  classical
  let E := tupleMap e
  let D := tupleMap d
  let j := encodeTuple (X:=Fin m) (Y:=Fin m) (A:=Fin m) (B:=Fin m) F.s.val F.t.val F.u F.v
  let k := decodeTuple (X:=Fin m) (Y:=Fin m) (A:=Fin m) (B:=Fin m) F.s.val F.t.val F.u F.v F.us F.vt
  have hl (a : Outcomes (Slots F m)) : D (E a) = a := funext fun v => hd v (a v)
  have hi : E (j (k (D b))) = b ↔ (E (D b) = b ∧ j (k (D b)) = D b) := by
    constructor
    · intro h
      have hh := (hl _).symm.trans (congrArg D h)
      exact ⟨(congrArg E hh).symm.trans h, hh⟩
    · rintro ⟨h₁,h₂⟩
      exact (congrArg E h₂).trans h₁
  unfold tableMap
  rw [pushLocal_entry e d hd]
  unfold exactPadding
  rw [uniform_iota_entry m _ _ _ _ F.us F.vt]
  by_cases h₁ : E (D b) = b
  · by_cases h₂ : j (k (D b)) = D b
    · have hh : letterEncoder F m e (letterDecoder F m d b) = b := hi.mpr ⟨h₁,h₂⟩
      rw [if_pos h₁,if_pos h₂,if_pos hh]
      rw [Nat.cast_mul,pow_two]
      rfl
    · have hh : letterEncoder F m e (letterDecoder F m d b) ≠ b := fun t => h₂ (hi.mp t).2
      rw [if_pos h₁,if_neg h₂,if_neg hh]
  · have hh : letterEncoder F m e (letterDecoder F m d b) ≠ b := fun t => h₁ (hi.mp t).1
    rw [if_neg h₁,if_neg hh]

private theorem valid_tableMap (F : Frame H) (m : ℕ) [NeZero m]
    (e : ∀ w, Slots F m w → Fin (m*m)) (p : BellIndices m → ℝ) (hp : IsBehavior (asBehavior p)) :
    IsTable (tableMap F m e p) := by
  classical
  unfold tableMap pushLocal
  have hraw := iota_isTable F.s.val F.t.val F.u F.v (uniform m) (uniform m)
    (uniform_law m) (uniform_law m) (asBehavior p) hp
  have hpushed (de : DecidableEq (Outcomes (Common V m))) :
      IsTable (@push _ _ _ de (tupleMap e) (iota F.s.val F.t.val F.u F.v (uniform m) (uniform m) (asBehavior p))) :=
    @finitePush_isTable _ _ _ _ de (tupleMap e) _ hraw
  exact hpushed _

private theorem exact_tableMap (F : Frame H) (m : ℕ) [NeZero m]
    (e : ∀ w, Slots F m w → Fin (m*m)) (d : ∀ w, Fin (m*m) → Slots F m w)
    (hd : ∀ w, Function.LeftInverse (d w) (e w)) (p : BellIndices m → ℝ) (hp : IsBehavior (asBehavior p)) :
    tableMap F m e p ∈ closure (QH H (Common V m)) ↔ asBehavior p ∈ Cqa (Fin m) (Fin m) (Fin m) (Fin m) :=
  ((pad_QH_iff H e d hd _).2).trans ((F.raw_image_iff _ _ (uniform_law m) (uniform_law m)
    (uniform_pos m) (uniform_pos m) _ hp).2)

/-- Fully effective many-one reduction on valid real-algebraic input codes, for
each raw nonlaminar H and each fixed positive m. The actual homogeneous target
alphabet is Fin(m²) at every party, including originally unused symbols. This
is the network half of §5.3 and does not assert FMS fixed-Bell hardness. -/
theorem fixed_crossing_reduction (H : Network V Src) (hn : ¬ H.reduced.Laminar) (m : ℕ) [NeZero m] :
    ∃ f : Alphabet (BellIndices m) → Alphabet (Outcomes (Common V m)),
      Primrec f ∧ (∀ c, ValidBell m c → ValidNetwork (f c)) ∧
      ∀ c, ValidBell m c → (YesBell m c ↔ YesNetwork H (Common V m) (f c)) := by
  classical
  obtain ⟨F⟩ := frame_exists H hn
  obtain ⟨e,d,hd,_⟩ := square_uniform_padding H m F.s.val F.t.val F.u F.v F.us F.vs F.vt F.ut
  let enc := letterEncoder F m e
  let dec := letterDecoder F m d
  let f := encodeInput (m*m) enc dec
  have hm : 0 < m*m := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne m))
  have hrep (c : Alphabet (BellIndices m)) (p : BellIndices m → ℝ) (hp : Represents c p) :
      Represents (f c) (tableMap F m e p) := by
    have hh := rep_encodeInput (m*m) hm enc dec c p hp
    change Represents (f c) _ at hh
    have ht : tableMap F m e p = (fun b => if enc (dec b) = b then p (dec b)/((m*m:ℕ):ℝ) else 0) :=
      funext (table_entry F m e d hd p)
    exact ht ▸ hh
  refine ⟨f,prim_encodeInput _ _ _,?_,?_⟩
  · rintro c ⟨p,hp,hb⟩
    exact ⟨tableMap F m e p,hrep c p hp,valid_tableMap F m e p hb⟩
  · rintro c ⟨p,hp,hb⟩
    have hm' := exact_tableMap F m e d hd p hb
    constructor
    · rintro ⟨p',h',hy⟩
      have hpp := hp.unique h'
      subst p'
      exact ⟨_,hrep c p hp,hm'.mpr hy⟩
    · rintro ⟨p',h',hy⟩
      have hpp := (hrep c p hp).unique h'
      subst p'
      exact ⟨p,hp,hm'.mp hy⟩

/-- Any promised network decision procedure pulls back to one for the fixed
Bell problem on the actual exact representations, without supplying an oracle. -/
theorem decidesOn_fixed_pullback (H : Network V Src) (hn : ¬ H.reduced.Laminar) (m : ℕ) [NeZero m] :
    Classification.DecidesOn ValidNetwork (YesNetwork H (Common V m)) →
    Classification.DecidesOn (ValidBell m) (YesBell m) := by
  obtain ⟨f,hf,hv,he⟩ := fixed_crossing_reduction H hn m
  exact Classification.decidesOn_pullback hf.to_comp hv he

end Geometry

end BellEmbeddings.FixedEncoding
