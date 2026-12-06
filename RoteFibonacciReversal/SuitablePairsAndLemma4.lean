/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoteFibonacciReversal.RoteFibonacciWord

/-!
# Suitable Pairs, All 37 Symbolic Certificates of Currie–Rampersad Lemma 4, and Lemma 10

This module formalizes the complete algebraic engine behind factor-language rigidity:

1. Two-letter alphabet `SL` (`S`, `L`), morphisms `Phi` (`S ↦ SL, L ↦ SLL`) and `theta`
   (`S ↦ Sigma`, `L ↦ Lambda`), conjugation word `cWord = SLSL`, and the exact conjugation
   identity `iterMorph Phi 3 u ++ cWord = cWord ++ applyMorph theta u`.
2. Suitable pairs `(l, m, p)` (`SuitablePair`), block map `blk`, and alternating-phase
   transducer `H sp ph u`, with full algebraic laws (`H_append`, `H_comp`, `H_reverse`).
3. The reversal pattern `ContainsXXXR` (`x x x^R` with `x ≠ []`) and its invariance under
   bitwise complement.
4. **Free monoid with two involutions (`SymAtom`) and all 37 symbolic certificates of
   Currie–Rampersad Lemma 4** (`B_set`, `lem4Certs`, `checkSymCert_sound`, verified in pure
   kernel via `decide +kernel` without compiler-trusted boolean reduction):
   `∀ sp : SuitablePair, ∀ b ∈ B_set, ∀ ph : Bool, ContainsXXXR (H sp ph b)`.
5. **Currie–Rampersad Lemma 10 (`nextPair`, `levelPair`)**:
   explicit construction of `(lhat, mhat, phat)` proving `blk (nextPair sp) S = H sp false Sigma`,
   `blk (nextPair sp) L = H sp false Lambda`, `H (nextPair sp) ph u = H sp ph (applyMorph theta u)`,
   and exponential block-length growth `5 * 2 ^ i ≤ (blk (levelPair i) SL.S).length`.
-/

@[expose] public section

namespace RoteFibonacciReversal

/-! ## Section 1: Alphabet `SL`, `Phi`, `theta`, and `c = SLSL` Conjugation -/

/-- Block-type alphabet `{S, L}` (short and long blocks). -/
inductive SL : Type
  | S : SL
  | L : SL
  deriving DecidableEq, Repr, BEq

instance : LawfulBEq SL where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> rfl

/-- Currie–Rampersad morphism `Φ : S ↦ SL, L ↦ SLL`. -/
def Phi : SL → List SL
  | SL.S => [SL.S, SL.L]
  | SL.L => [SL.S, SL.L, SL.L]

theorem Phi_prolongable : Prolongable Phi SL.S := by
  refine ⟨?_, [SL.L], by decide, rfl⟩
  intro a; cases a <;> decide

/-- Conjugation word `c = SLSL`. -/
def cWord : List SL := [SL.S, SL.L, SL.S, SL.L]

/-- Palindromic level-up word `Σ = LSLSLLSLLSLSL` (length 13). -/
def SigmaWord : List SL :=
  [SL.L, SL.S, SL.L, SL.S, SL.L, SL.L, SL.S, SL.L, SL.L, SL.S, SL.L, SL.S, SL.L]

/-- Palindromic level-up word `Λ = LSLSLLSLLSLSLLSLLSLSL` (length 21). -/
def LambdaWord : List SL :=
  [SL.L, SL.S, SL.L, SL.S, SL.L, SL.L, SL.S, SL.L, SL.L, SL.S, SL.L,
   SL.S, SL.L, SL.L, SL.S, SL.L, SL.L, SL.S, SL.L, SL.S, SL.L]

/-- Conjugated third iterate `θ : S ↦ Σ, L ↦ Λ`. -/
def theta : SL → List SL
  | SL.S => SigmaWord
  | SL.L => LambdaWord

theorem Phi_three_S_conj : iterMorph Phi 3 [SL.S] ++ cWord = cWord ++ SigmaWord := by decide
theorem Phi_three_L_conj : iterMorph Phi 3 [SL.L] ++ cWord = cWord ++ LambdaWord := by decide

theorem Phi_three_letter_conj (a : SL) :
    iterMorph Phi 3 [a] ++ cWord = cWord ++ theta a := by
  cases a
  · exact Phi_three_S_conj
  · exact Phi_three_L_conj

theorem Phi_three_starts_with_cWord (a : SL) :
    cWord <+: iterMorph Phi 3 [a] := by
  cases a
  · exact ⟨(iterMorph Phi 3 [SL.S]).drop 4, by decide⟩
  · exact ⟨(iterMorph Phi 3 [SL.L]).drop 4, by decide⟩

theorem iterMorph_Phi_three_conj (u : List SL) :
    iterMorph Phi 3 u ++ cWord = cWord ++ applyMorph theta u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have hsplit : iterMorph Phi 3 (a :: u) = iterMorph Phi 3 [a] ++ iterMorph Phi 3 u := by
      simp
    rw [hsplit, List.append_assoc, ih, ← List.append_assoc, Phi_three_letter_conj,
        List.append_assoc, applyMorph_cons]

theorem theta_length_odd (a : SL) : (theta a).length % 2 = 1 := by
  cases a <;> decide

theorem SigmaWord_reverse : SigmaWord.reverse = SigmaWord := by decide
theorem LambdaWord_reverse : LambdaWord.reverse = LambdaWord := by decide

/-! ## Section 2: Suitable Pairs and Alternating-Phase Block Map `H` -/

/-- A Currie–Rampersad suitable pair `(l, m, p)` of nonempty binary words satisfying
`l m = m^R l^R` (so `blk(S) = l m` is a palindrome) and `l l^R = l m comp(m^R) p`. -/
structure SuitablePair where
  l : List Bool
  m : List Bool
  p : List Bool
  hl : l ≠ []
  hm : m ≠ []
  hp : p ≠ []
  hpal : l ++ m = m.reverse ++ l.reverse
  hdecomp : l ++ l.reverse = l ++ m ++ compWord m.reverse ++ p

/-- Block image of a single `SL` letter under a suitable pair:
`blk(S) = l m`, `blk(L) = l l^R`. -/
def blk (sp : SuitablePair) : SL → List Bool
  | SL.S => sp.l ++ sp.m
  | SL.L => sp.l ++ sp.l.reverse

theorem blk_reverse (sp : SuitablePair) (a : SL) : (blk sp a).reverse = blk sp a := by
  cases a with
  | S =>
    simp only [blk, List.reverse_append]
    exact sp.hpal.symm
  | L =>
    simp [blk]

theorem blk_ne_nil (sp : SuitablePair) (a : SL) : blk sp a ≠ [] := by
  cases a with
  | S => simp [blk, sp.hl]
  | L => simp [blk, sp.hl]

theorem blk_S_length_le (sp : SuitablePair) (a : SL) :
    (blk sp SL.S).length ≤ (blk sp a).length := by
  cases a with
  | S => exact le_refl _
  | L =>
    simp only [blk]
    rw [sp.hdecomp]
    simp only [List.length_append]
    omega

/-- Conditional bitwise complement controlled by a Boolean phase. -/
def applyPhase (ph : Bool) (w : List Bool) : List Bool :=
  if ph then compWord w else w

@[simp] theorem applyPhase_false (w : List Bool) : applyPhase false w = w := rfl
@[simp] theorem applyPhase_true (w : List Bool) : applyPhase true w = compWord w := rfl

theorem applyPhase_not (ph : Bool) (w : List Bool) :
    applyPhase (!ph) w = compWord (applyPhase ph w) := by
  cases ph <;> simp

theorem applyPhase_append (ph : Bool) (u v : List Bool) :
    applyPhase ph (u ++ v) = applyPhase ph u ++ applyPhase ph v := by
  cases ph <;> simp

theorem applyPhase_reverse (ph : Bool) (w : List Bool) :
    (applyPhase ph w).reverse = applyPhase ph w.reverse := by
  cases ph <;> simp

theorem applyPhase_length (ph : Bool) (w : List Bool) :
    (applyPhase ph w).length = w.length := by
  cases ph <;> simp

/-- Flip a phase `ph` according to the parity of `n`. -/
def flipParity (ph : Bool) (n : ℕ) : Bool :=
  if n % 2 = 1 then !ph else ph

@[simp] theorem flipParity_zero (ph : Bool) : flipParity ph 0 = ph := rfl

theorem flipParity_succ (ph : Bool) (n : ℕ) :
    flipParity ph (n + 1) = flipParity (!ph) n := by
  unfold flipParity
  by_cases h : n % 2 = 1
  · have h' : (n + 1) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (n + 1) % 2 = 1 := by omega
    simp [h, h']

theorem flipParity_not (ph : Bool) (n : ℕ) :
    flipParity (!ph) n = !(flipParity ph n) := by
  unfold flipParity
  split <;> simp

theorem flipParity_add (ph : Bool) (m n : ℕ) :
    flipParity (flipParity ph m) n = flipParity ph (m + n) := by
  induction m generalizing ph with
  | zero => simp
  | succ m ih =>
    rw [flipParity_succ, ih, Nat.succ_add, flipParity_succ]

/-- Alternating-phase block image `H sp ph u` of a finite word `u : List SL`. -/
def H (sp : SuitablePair) : Bool → List SL → List Bool
  | _, [] => []
  | ph, a :: u => applyPhase ph (blk sp a) ++ H sp (!ph) u

@[simp] theorem H_nil (sp : SuitablePair) (ph : Bool) : H sp ph [] = [] := rfl
@[simp] theorem H_cons (sp : SuitablePair) (ph : Bool) (a : SL) (u : List SL) :
    H sp ph (a :: u) = applyPhase ph (blk sp a) ++ H sp (!ph) u := rfl
@[simp] theorem H_singleton (sp : SuitablePair) (ph : Bool) (a : SL) :
    H sp ph [a] = applyPhase ph (blk sp a) := by simp [H]

theorem H_append (sp : SuitablePair) (ph : Bool) (u v : List SL) :
    H sp ph (u ++ v) = H sp ph u ++ H sp (flipParity ph u.length) v := by
  induction u generalizing ph with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, H_cons, ih, List.append_assoc, List.length_cons]
    rw [flipParity_succ]

theorem H_comp (sp : SuitablePair) (ph : Bool) (u : List SL) :
    H sp (!ph) u = compWord (H sp ph u) := by
  induction u generalizing ph with
  | nil => simp
  | cons a u ih =>
    simp only [H_cons, compWord_append, applyPhase_not, ih]

theorem H_reverse (sp : SuitablePair) (ph : Bool) (u : List SL) :
    (H sp ph u).reverse = H sp (flipParity ph (u.length + 1)) u.reverse := by
  induction u generalizing ph with
  | nil => simp
  | cons a u ih =>
    simp only [H_cons, List.reverse_append, ih, applyPhase_reverse, blk_reverse,
               List.reverse_cons, H_append, List.length_cons, List.length_reverse]
    rw [flipParity_succ ph (u.length + 1)]
    congr 1
    simp only [H_nil, List.append_nil]
    rw [flipParity_add]
    congr 1
    unfold flipParity
    have hodd : (u.length + 1 + u.length) % 2 = 1 := by omega
    simp [hodd]

theorem H_length_ge (sp : SuitablePair) (ph : Bool) (u : List SL) :
    u.length * (blk sp SL.S).length ≤ (H sp ph u).length := by
  induction u generalizing ph with
  | nil => simp
  | cons a u ih =>
    simp only [H_cons, List.length_append, applyPhase_length, List.length_cons]
    have ha := blk_S_length_le sp a
    have hih := ih (!ph)
    nlinarith

/-! ## Section 3: The Reversal Pattern `x x x^R` -/

/-- A binary word `w` contains a nonempty factor of the form `x x x^R`. -/
def ContainsXXXR (w : List Bool) : Prop :=
  ∃ pre x suf : List Bool, x ≠ [] ∧ w = pre ++ x ++ x ++ x.reverse ++ suf

theorem containsXXXR_comp {w : List Bool} (h : ContainsXXXR w) :
    ContainsXXXR (compWord w) := by
  rcases h with ⟨pre, x, suf, hx, rfl⟩
  refine ⟨compWord pre, compWord x, compWord suf, ?_, ?_⟩
  · intro hc
    apply hx
    have := congrArg List.length hc
    simp at this
    exact this
  · simp [List.append_assoc]

theorem containsXXXR_of_infix {u v : List Bool} (huv : u <:+: v) (hu : ContainsXXXR u) :
    ContainsXXXR v := by
  rcases huv with ⟨p1, s1, rfl⟩
  rcases hu with ⟨p2, x, s2, hx, rfl⟩
  refine ⟨p1 ++ p2, x, s2 ++ s1, hx, ?_⟩
  simp [List.append_assoc]

/-! ## Section 4: Free Monoid with Involutions & All 37 Certificates of Currie–Rampersad Lemma 4 -/

/-- Generators of the free monoid with reversal and complement: `l, m, p`. -/
inductive SymGen : Type
  | l : SymGen
  | m : SymGen
  | p : SymGen
  deriving DecidableEq, Repr, BEq

instance : LawfulBEq SymGen where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> rfl

/-- A symbolic atom `(gen, rev, bar)` representing `comp^bar(rev^rev(gen))`. -/
structure SymAtom where
  gen : SymGen
  rev : Bool
  bar : Bool
  deriving DecidableEq, Repr

instance : BEq SymAtom where
  beq a b := a.gen == b.gen && a.rev == b.rev && a.bar == b.bar

instance : LawfulBEq SymAtom where
  eq_of_beq {a b} h := by
    rcases a with ⟨g1, r1, b1⟩
    rcases b with ⟨g2, r2, b2⟩
    change (g1 == g2 && r1 == r2 && b1 == b2) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    rfl
  rfl {a} := by
    rcases a with ⟨g, r, b⟩
    change (g == g && r == r && b == b) = true
    simp

/-- Reversal involution on symbolic atoms. -/
def revAtom (a : SymAtom) : SymAtom := { a with rev := !a.rev }

/-- Complement involution on symbolic atoms. -/
def barAtom (a : SymAtom) : SymAtom := { a with bar := !a.bar }

/-- Reversal on symbolic words. -/
def revSym (w : List SymAtom) : List SymAtom := w.reverse.map revAtom

/-- Complement on symbolic words. -/
def barSym (w : List SymAtom) : List SymAtom := w.map barAtom

/-- Evaluate a symbolic atom in a concrete suitable pair `sp`. -/
def evalAtom (sp : SuitablePair) (a : SymAtom) : List Bool :=
  let base := match a.gen with
    | SymGen.l => sp.l
    | SymGen.m => sp.m
    | SymGen.p => sp.p
  let r := if a.rev then base.reverse else base
  if a.bar then compWord r else r

/-- Evaluate a symbolic word in a concrete suitable pair `sp`. -/
def evalSym (sp : SuitablePair) (w : List SymAtom) : List Bool :=
  w.flatMap (evalAtom sp)

@[simp] theorem evalSym_nil (sp : SuitablePair) : evalSym sp [] = [] := rfl
@[simp] theorem evalSym_cons (sp : SuitablePair) (a : SymAtom) (w : List SymAtom) :
    evalSym sp (a :: w) = evalAtom sp a ++ evalSym sp w := rfl
@[simp] theorem evalSym_append (sp : SuitablePair) (u v : List SymAtom) :
    evalSym sp (u ++ v) = evalSym sp u ++ evalSym sp v := List.flatMap_append

theorem evalAtom_ne_nil (sp : SuitablePair) (a : SymAtom) : evalAtom sp a ≠ [] := by
  rcases a with ⟨g, r, b⟩
  cases g <;> cases r <;> cases b <;>
    simp [evalAtom, compWord, sp.hl, sp.hm, sp.hp]

theorem evalSym_ne_nil (sp : SuitablePair) {w : List SymAtom} (hw : w ≠ []) :
    evalSym sp w ≠ [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    simp only [evalSym_cons, ne_eq, List.append_eq_nil_iff, not_and]
    intro h
    exact absurd h (evalAtom_ne_nil sp a)

theorem evalAtom_revAtom (sp : SuitablePair) (a : SymAtom) :
    evalAtom sp (revAtom a) = (evalAtom sp a).reverse := by
  rcases a with ⟨g, r, b⟩
  cases g <;> cases r <;> cases b <;> simp [evalAtom, revAtom]

theorem evalAtom_barAtom (sp : SuitablePair) (a : SymAtom) :
    evalAtom sp (barAtom a) = compWord (evalAtom sp a) := by
  rcases a with ⟨g, r, b⟩
  cases g <;> cases r <;> cases b <;> simp [evalAtom, barAtom]

theorem evalSym_revSym (sp : SuitablePair) (w : List SymAtom) :
    evalSym sp (revSym w) = (evalSym sp w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [revSym, List.reverse_cons, List.map_append, List.map_singleton,
               evalSym_append, evalSym_cons, evalSym_nil, List.append_nil,
               List.reverse_append, evalAtom_revAtom]
    exact congrArg (· ++ (evalAtom sp a).reverse) ih

theorem evalSym_barSym (sp : SuitablePair) (w : List SymAtom) :
    evalSym sp (barSym w) = compWord (evalSym sp w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [barSym, List.map_cons, evalSym_cons, compWord_append, evalAtom_barAtom]
    exact congrArg (compWord (evalAtom sp a) ++ ·) ih

/-- Symbolic representations of `blk(S)` (2 forms) and `blk(L)` (5 forms) at phase 0. -/
def rep0 (a : SL) (idx : Nat) : List SymAtom :=
  let L0 : SymAtom := ⟨SymGen.l, false, false⟩
  let LR : SymAtom := ⟨SymGen.l, true, false⟩
  let M0 : SymAtom := ⟨SymGen.m, false, false⟩
  let MR : SymAtom := ⟨SymGen.m, true, false⟩
  let Mb : SymAtom := ⟨SymGen.m, false, true⟩
  let MRb : SymAtom := ⟨SymGen.m, true, true⟩
  let P0 : SymAtom := ⟨SymGen.p, false, false⟩
  let PR : SymAtom := ⟨SymGen.p, true, false⟩
  match a with
  | SL.S =>
    match idx with
    | 0 => [L0, M0]
    | _ => [MR, LR]
  | SL.L =>
    match idx with
    | 0 => [L0, LR]
    | 1 => [L0, M0, MRb, P0]
    | 2 => [PR, Mb, MR, LR]
    | 3 => [MR, LR, MRb, P0]
    | _ => [PR, Mb, L0, M0]

/-- Symbolic representation of `applyPhase ph (blk sp a)` indexed by `idx`. -/
def repOf (a : SL) (ph : Bool) (idx : Nat) : List SymAtom :=
  if ph then barSym (rep0 a idx) else rep0 a idx

theorem evalSym_rep0 (sp : SuitablePair) (a : SL) (idx : Nat) :
    evalSym sp (rep0 a idx) = blk sp a := by
  have hrev_decomp : sp.l ++ sp.l.reverse = sp.p.reverse ++ compWord sp.m ++ sp.m.reverse ++ sp.l.reverse := by
    have h1 := congrArg List.reverse sp.hdecomp
    simp only [List.reverse_append, List.reverse_reverse, compWord_reverse, List.append_assoc] at h1
    simpa [List.append_assoc] using h1
  cases a with
  | S =>
    cases idx with
    | zero => simp [rep0, evalSym, evalAtom, blk]
    | succ _ =>
      simp only [rep0, evalSym_cons, evalSym_nil, List.append_nil, evalAtom, blk,
                 Bool.false_eq_true, ↓reduceIte]
      exact sp.hpal.symm
  | L =>
    match idx with
    | 0 => simp [rep0, evalSym, evalAtom, blk]
    | 1 =>
      simp only [rep0, evalSym_cons, evalSym_nil, List.append_nil, evalAtom, blk,
                 Bool.false_eq_true, ↓reduceIte]
      simpa [List.append_assoc] using sp.hdecomp.symm
    | 2 =>
      simp only [rep0, evalSym_cons, evalSym_nil, List.append_nil, evalAtom, blk,
                 Bool.false_eq_true, ↓reduceIte]
      simpa [List.append_assoc] using hrev_decomp.symm
    | 3 =>
      simp only [rep0, evalSym_cons, evalSym_nil, List.append_nil, evalAtom, blk,
                 Bool.false_eq_true, ↓reduceIte]
      calc
        sp.m.reverse ++ (sp.l.reverse ++ (compWord sp.m.reverse ++ sp.p))
            = (sp.m.reverse ++ sp.l.reverse) ++ compWord sp.m.reverse ++ sp.p := by
                simp [List.append_assoc]
        _ = (sp.l ++ sp.m) ++ compWord sp.m.reverse ++ sp.p := by rw [sp.hpal]
        _ = sp.l ++ sp.l.reverse := sp.hdecomp.symm
    | _ + 4 =>
      simp only [rep0, evalSym_cons, evalSym_nil, List.append_nil, evalAtom, blk,
                 Bool.false_eq_true, ↓reduceIte]
      calc
        sp.p.reverse ++ (compWord sp.m ++ (sp.l ++ sp.m))
            = sp.p.reverse ++ compWord sp.m ++ (sp.l ++ sp.m) := by simp [List.append_assoc]
        _ = sp.p.reverse ++ compWord sp.m ++ (sp.m.reverse ++ sp.l.reverse) := by rw [sp.hpal]
        _ = sp.l ++ sp.l.reverse := by simpa [List.append_assoc] using hrev_decomp.symm

theorem evalSym_repOf (sp : SuitablePair) (a : SL) (ph : Bool) (idx : Nat) :
    evalSym sp (repOf a ph idx) = applyPhase ph (blk sp a) := by
  cases ph with
  | false => simp [repOf, evalSym_rep0]
  | true => simp [repOf, evalSym_barSym, evalSym_rep0]

/-- Expand a word `u : List SL` into a symbolic word using representation choices `choices`. -/
def expandWord : List SL → List Nat → Bool → List SymAtom
  | [], _, _ => []
  | a :: u, [], ph => repOf a ph 0 ++ expandWord u [] (!ph)
  | a :: u, c :: cs, ph => repOf a ph c ++ expandWord u cs (!ph)

theorem evalSym_expandWord (sp : SuitablePair) (u : List SL) (choices : List Nat) (ph : Bool) :
    evalSym sp (expandWord u choices ph) = H sp ph u := by
  induction u generalizing choices ph with
  | nil => rfl
  | cons a u ih =>
    cases choices with
    | nil => simp [expandWord, evalSym_repOf, ih]
    | cons c cs => simp [expandWord, evalSym_repOf, ih]

/-- A symbolic `x x x^R` certificate for a word `word : List SL` in the free monoid with involutions. -/
structure SymCert where
  word : List SL
  choices : List Nat
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Pure Boolean verifier checking that `expandWord cert.word cert.choices false` contains
three consecutive symbolic slices `p1, p2, p3` with `p1 ≠ []`, `p1 = p2`, and `p3 = revSym p1`. -/
def checkSymCert (cert : SymCert) : Bool :=
  let syms := expandWord cert.word cert.choices false
  let p1 := (syms.drop cert.start).take cert.len
  let p2 := (syms.drop (cert.start + cert.len)).take cert.len
  let p3 := (syms.drop (cert.start + 2 * cert.len)).take cert.len
  decide (0 < cert.len) &&
  decide (cert.start + 3 * cert.len ≤ syms.length) &&
  (p1 == p2) &&
  (p3 == revSym p1)

theorem list_split_three_slices {α : Type*} (l : List α) (s k : ℕ) :
    l = l.take s ++ (l.drop s).take k ++ (l.drop (s + k)).take k ++
        (l.drop (s + 2 * k)).take k ++ l.drop (s + 3 * k) := by
  have hstep : ∀ a b : ℕ, l.drop a = (l.drop a).take b ++ l.drop (a + b) := by
    intro a b
    have hdd : (l.drop a).drop b = l.drop (a + b) := List.drop_drop
    rw [← hdd, List.take_append_drop]
  have h1 : l = l.take s ++ l.drop s := (List.take_append_drop s l).symm
  have h2 : l.drop s = (l.drop s).take k ++ l.drop (s + k) := hstep s k
  have h3 : l.drop (s + k) = (l.drop (s + k)).take k ++ l.drop (s + 2 * k) := by
    simpa [show s + k + k = s + 2 * k by omega] using hstep (s + k) k
  have h4 : l.drop (s + 2 * k) = (l.drop (s + 2 * k)).take k ++ l.drop (s + 3 * k) := by
    simpa [show s + 2 * k + k = s + 3 * k by omega] using hstep (s + 2 * k) k
  conv_lhs => rw [h1, h2, h3, h4]
  simp [List.append_assoc]

/-- Soundness of `checkSymCert`: any passing symbolic certificate yields a nonempty `x x x^R`
in `H sp false cert.word` for EVERY suitable pair `sp`. -/
theorem checkSymCert_sound (cert : SymCert) (h : checkSymCert cert = true) (sp : SuitablePair) :
    ContainsXXXR (H sp false cert.word) := by
  unfold checkSymCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hlen, hbound⟩, hp12⟩, hp3⟩
  set syms := expandWord cert.word cert.choices false
  set p1 := (syms.drop cert.start).take cert.len
  set p2 := (syms.drop (cert.start + cert.len)).take cert.len
  set p3 := (syms.drop (cert.start + 2 * cert.len)).take cert.len
  have hsplit : syms = syms.take cert.start ++ p1 ++ p2 ++ p3 ++
      syms.drop (cert.start + 3 * cert.len) :=
    list_split_three_slices syms cert.start cert.len
  have hp1_ne : p1 ≠ [] := by
    intro hemp
    have hlen_p1 : p1.length = cert.len := by
      dsimp [p1]
      rw [List.length_take, List.length_drop]
      omega
    rw [hemp] at hlen_p1
    simp at hlen_p1
    omega
  refine ⟨evalSym sp (syms.take cert.start), evalSym sp p1,
          evalSym sp (syms.drop (cert.start + 3 * cert.len)),
          evalSym_ne_nil sp hp1_ne, ?_⟩
  rw [← evalSym_expandWord sp cert.word cert.choices false]
  change evalSym sp syms = _
  conv_lhs => rw [hsplit]
  simp only [evalSym_append, ← hp12, hp3, evalSym_revSym]

/-- Currie–Rampersad's 37-word forbidden set `B` (families `F1`–`F9`), constructed directly from
their defining formulas using `Phi`. -/
def B_set : List (List SL) :=
  let sl : List (List SL) := [[SL.S], [SL.L]]
  let tail : List (List SL) := [[SL.L], [SL.S, SL.S], [SL.S, SL.L]]
  let f1 := sl.flatMap (fun a => tail.map (fun t => a ++ [SL.S, SL.S, SL.S, SL.L] ++ t))
  let f2 := tail.map (fun t => [SL.L, SL.S, SL.S, SL.L] ++ t)
  let f3 := sl.flatMap (fun a => sl.map (fun c => a ++ [SL.L, SL.L, SL.L, SL.L, SL.L] ++ c))
  let f4 := sl.flatMap (fun a => sl.map (fun c => a ++ [SL.L, SL.S, SL.L, SL.L, SL.L] ++ c))
  let f5 := sl.flatMap (fun a => sl.map (fun c => applyMorph Phi (a ++ [SL.S, SL.S] ++ c)))
  let f6 := sl.flatMap (fun a => tail.map (fun t =>
      applyMorph Phi (a ++ [SL.L, SL.L, SL.L, SL.S, SL.L] ++ t)))
  let f7 := sl.map (fun c => iterMorph Phi 2 ([SL.L, SL.L, SL.L] ++ c))
  let f8 := sl.flatMap (fun a => sl.map (fun c =>
      iterMorph Phi 2 (a ++ [SL.L, SL.S, SL.S] ++ c)))
  let f9 := sl.flatMap (fun a => sl.map (fun c =>
      iterMorph Phi 2 (a ++ [SL.S, SL.S, SL.S, SL.S, SL.S] ++ c)))
  f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6 ++ f7 ++ f8 ++ f9

theorem B_set_length : B_set.length = 37 := by decide

open SL in
/-- All 37 symbolic free-monoid-with-involutions certificates for Currie–Rampersad Lemma 4. -/
def lem4Certs : List SymCert :=
  [ -- F1 (S+L)SSSL(L+SS+SL)
    ⟨[S, S, S, S, L, L], [0, 1, 0, 1, 0, 1], 1, 4⟩,
    ⟨[S, S, S, S, L, S, S], [0, 0, 0, 0, 0, 1, 1], 1, 4⟩,
    ⟨[S, S, S, S, L, S, L], [0, 0, 0, 0, 0, 1, 3], 1, 4⟩,
    ⟨[L, S, S, S, L, L], [4, 1, 0, 1, 0, 1], 3, 4⟩,
    ⟨[L, S, S, S, L, S, S], [4, 0, 0, 0, 0, 1, 1], 3, 4⟩,
    ⟨[L, S, S, S, L, S, L], [4, 0, 0, 0, 0, 1, 3], 3, 4⟩,
    -- F2 LSSL(L+SS+SL)
    ⟨[L, S, S, L, L], [2, 0, 1, 0, 1], 1, 4⟩,
    ⟨[L, S, S, L, S, S], [2, 0, 1, 0, 0, 1], 1, 4⟩,
    ⟨[L, S, S, L, S, L], [2, 0, 1, 0, 0, 3], 1, 4⟩,
    -- F3 (S+L)LLLLL(S+L)
    ⟨[S, L, L, L, L, L, S], [1, 0, 0, 0, 0, 0, 0], 1, 4⟩,
    ⟨[S, L, L, L, L, L, L], [1, 0, 0, 0, 0, 0, 0], 1, 4⟩,
    ⟨[L, L, L, L, L, L, S], [0, 0, 0, 0, 0, 0, 0], 1, 4⟩,
    ⟨[L, L, L, L, L, L, L], [0, 0, 0, 0, 0, 0, 0], 1, 4⟩,
    -- F4 (S+L)LSLLL(S+L)
    ⟨[S, L, S, L, L, L, S], [0, 0, 0, 0, 0, 0, 1], 1, 4⟩,
    ⟨[S, L, S, L, L, L, L], [0, 0, 0, 0, 0, 0, 3], 1, 4⟩,
    ⟨[L, L, S, L, L, L, S], [4, 0, 0, 0, 0, 0, 1], 3, 4⟩,
    ⟨[L, L, S, L, L, L, L], [4, 0, 0, 0, 0, 0, 3], 3, 4⟩,
    -- F5 Phi((S+L)SS(S+L))
    ⟨[S, L, S, L, S, L, S, L], [0, 0, 0, 0, 0, 0, 1, 0], 3, 4⟩,
    ⟨[S, L, S, L, S, L, S, L, L], [0, 0, 0, 0, 0, 0, 1, 0, 0], 3, 4⟩,
    ⟨[S, L, L, S, L, S, L, S, L], [0, 0, 0, 0, 0, 0, 0, 1, 0], 5, 4⟩,
    ⟨[S, L, L, S, L, S, L, S, L, L], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], 5, 4⟩,
    -- F6 Phi((S+L)LLLSL(L+SS+SL))
    ⟨[S, L, S, L, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], 1, 12⟩,
    ⟨[S, L, S, L, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], 1, 12⟩,
    ⟨[S, L, S, L, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], 1, 12⟩,
    ⟨[S, L, L, S, L, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], 3, 12⟩,
    ⟨[S, L, L, S, L, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], 3, 12⟩,
    ⟨[S, L, L, S, L, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], 3, 12⟩,
    -- F7 Phi2(LLL(S+L))
    ⟨[S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
      3, 16⟩,
    ⟨[S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      3, 16⟩,
    -- F8 Phi2((S+L)LSS(S+L))
    ⟨[S, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
      7, 16⟩,
    ⟨[S, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
      7, 16⟩,
    ⟨[S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
      13, 16⟩,
    ⟨[S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
      13, 16⟩,
    -- F9 Phi2((S+L)SSSSS(S+L))
    ⟨[S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
      3, 20⟩,
    ⟨[S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      3, 20⟩,
    ⟨[S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
      9, 20⟩,
    ⟨[S, L, S, L, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, S, L, L, S, L, L],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      9, 20⟩ ]

theorem lem4Certs_words_eq : lem4Certs.map SymCert.word = B_set := by decide +kernel

theorem lem4Certs_all_valid : lem4Certs.all checkSymCert = true := by decide +kernel

/-- **Currie–Rampersad Lemma 4 (proved unconditionally for EVERY suitable pair in pure kernel):**
For every suitable pair `sp`, every word `b ∈ B_set`, and either phase `ph : Bool`,
`H sp ph b` contains a nonempty factor `x x x^R`. -/
theorem currie_rampersad_lemma4 (sp : SuitablePair) (b : List SL) (hb : b ∈ B_set) (ph : Bool) :
    ContainsXXXR (H sp ph b) := by
  have hb' : b ∈ lem4Certs.map SymCert.word := by rwa [lem4Certs_words_eq]
  rcases List.mem_map.mp hb' with ⟨cert, hcert, rfl⟩
  have hvalid : checkSymCert cert = true := List.all_eq_true.mp lem4Certs_all_valid cert hcert
  have h0 : ContainsXXXR (H sp false cert.word) := checkSymCert_sound cert hvalid sp
  cases ph with
  | false => exact h0
  | true =>
    have hcomp := containsXXXR_comp h0
    rwa [← H_comp sp false cert.word] at hcomp

/-! ## Section 5: Level 0 Suitable Pair and Currie–Rampersad Lemma 10 (`nextPair`, `levelPair`) -/

/-- Level 0 suitable pair: `l = 0010`, `m = 0`, `p = 00` (`blk(S) = 00100`, `blk(L) = 00100100`). -/
def level0Pair : SuitablePair where
  l := [false, false, true, false]
  m := [false]
  p := [false, false]
  hl := by decide
  hm := by decide
  hp := by decide
  hpal := by decide
  hdecomp := by decide

theorem level0Pair_blk_S : blk level0Pair SL.S = [false, false, true, false, false] := rfl
theorem level0Pair_blk_L :
    blk level0Pair SL.L = [false, false, true, false, false, true, false, false] := rfl

/-- Left prefix of `SigmaWord` and `LambdaWord` of length 10: `LSLSLLSLLS`. -/
def leftPrefix10 : List SL :=
  [SL.L, SL.S, SL.L, SL.S, SL.L, SL.L, SL.S, SL.L, SL.L, SL.S]

/-- Right suffix of `LambdaWord` of length 10: `SLLSLLSLSL = leftPrefix10.reverse`. -/
def rightSuffix10 : List SL :=
  [SL.S, SL.L, SL.L, SL.S, SL.L, SL.L, SL.S, SL.L, SL.S, SL.L]

theorem SigmaWord_split :
    SigmaWord = leftPrefix10 ++ [SL.L] ++ [SL.S, SL.L] := by decide

theorem LambdaWord_split :
    LambdaWord = leftPrefix10 ++ [SL.L] ++ rightSuffix10 := by decide

theorem leftPrefix10_reverse : leftPrefix10.reverse = rightSuffix10 := by decide

theorem rightSuffix10_split :
    rightSuffix10 = [SL.S, SL.L] ++ [SL.L, SL.S] ++ [SL.L] ++ [SL.L, SL.S, SL.L, SL.S, SL.L] := by
  decide

/-- Currie–Rampersad Lemma 10: lifting any suitable pair `sp` to the next suitable pair
whose blocks are `H sp false SigmaWord` and `H sp false LambdaWord`. -/
def nextPair (sp : SuitablePair) : SuitablePair where
  l := H sp false leftPrefix10 ++ sp.l
  m := sp.l.reverse ++ H sp true [SL.S, SL.L]
  p := compWord sp.l.reverse ++ H sp false [SL.L, SL.S, SL.L, SL.S, SL.L]
  hl := by
    intro h
    have := (List.append_eq_nil_iff.mp h).2
    exact sp.hl this
  hm := by
    intro h
    have := (List.append_eq_nil_iff.mp h).1
    exact sp.hl (List.reverse_eq_nil_iff.mp this)
  hp := by
    intro h
    have h1 := (List.append_eq_nil_iff.mp h).1
    have hlen : (compWord sp.l.reverse).length = 0 := by rw [h1]; rfl
    simp only [compWord_length, List.length_reverse] at hlen
    exact sp.hl (List.eq_nil_of_length_eq_zero hlen)
  hpal := by
    have hSig : (H sp false leftPrefix10 ++ sp.l) ++ (sp.l.reverse ++ H sp true [SL.S, SL.L]) =
        H sp false SigmaWord := by
      rw [SigmaWord_split, H_append, H_append]
      have h10 : flipParity false leftPrefix10.length = false := rfl
      have h11 : flipParity false (leftPrefix10 ++ [SL.L]).length = true := rfl
      rw [h10, h11, H_singleton, applyPhase_false, blk]
      simp [List.append_assoc]
    have hrev : (H sp false SigmaWord).reverse = H sp false SigmaWord := by
      rw [H_reverse, SigmaWord_reverse]
      rfl
    have h2 := congrArg List.reverse hSig
    rw [List.reverse_append, hrev] at h2
    rw [hSig, ← h2]
  hdecomp := by
    have hlrev : (H sp false leftPrefix10 ++ sp.l).reverse =
        sp.l.reverse ++ H sp true rightSuffix10 := by
      rw [List.reverse_append, H_reverse, leftPrefix10_reverse]
      rfl
    have hright : H sp true rightSuffix10 =
        H sp true [SL.S, SL.L] ++ H sp true [SL.L, SL.S] ++
        (compWord sp.l ++ compWord sp.l.reverse) ++ H sp false [SL.L, SL.S, SL.L, SL.S, SL.L] := by
      rw [rightSuffix10_split, H_append, H_append, H_append]
      have h2 : flipParity true [SL.S, SL.L].length = true := rfl
      have h4 : flipParity true ([SL.S, SL.L] ++ [SL.L, SL.S]).length = true := rfl
      have h5 : flipParity true ([SL.S, SL.L] ++ [SL.L, SL.S] ++ [SL.L]).length = false := rfl
      rw [h2, h4, h5, H_singleton, applyPhase_true, blk, compWord_append]
    have hmrev : compWord (sp.l.reverse ++ H sp true [SL.S, SL.L]).reverse =
        H sp true [SL.L, SL.S] ++ compWord sp.l := by
      rw [List.reverse_append, List.reverse_reverse, H_reverse]
      have hrev2 : ([SL.S, SL.L] : List SL).reverse = [SL.L, SL.S] := rfl
      have hfp : flipParity true ([SL.S, SL.L].length + 1) = false := rfl
      rw [hrev2, hfp, compWord_append, ← H_comp sp false [SL.L, SL.S]]
      rfl
    rw [hlrev, hright, hmrev]
    simp [List.append_assoc]

theorem nextPair_blk_S (sp : SuitablePair) :
    blk (nextPair sp) SL.S = H sp false SigmaWord := by
  simp only [blk, nextPair]
  rw [SigmaWord_split, H_append, H_append]
  have h10 : flipParity false leftPrefix10.length = false := rfl
  have h11 : flipParity false (leftPrefix10 ++ [SL.L]).length = true := rfl
  rw [h10, h11, H_singleton, applyPhase_false, blk]
  simp [List.append_assoc]

theorem nextPair_blk_L (sp : SuitablePair) :
    blk (nextPair sp) SL.L = H sp false LambdaWord := by
  simp only [blk, nextPair]
  have hlrev : (H sp false leftPrefix10 ++ sp.l).reverse =
      sp.l.reverse ++ H sp true rightSuffix10 := by
    rw [List.reverse_append, H_reverse, leftPrefix10_reverse]
    rfl
  rw [hlrev, LambdaWord_split, H_append, H_append]
  have h10 : flipParity false leftPrefix10.length = false := rfl
  have h11 : flipParity false (leftPrefix10 ++ [SL.L]).length = true := rfl
  rw [h10, h11, H_singleton, applyPhase_false, blk]
  simp [List.append_assoc]

theorem nextPair_blk (sp : SuitablePair) (a : SL) :
    blk (nextPair sp) a = H sp false (theta a) := by
  cases a
  · exact nextPair_blk_S sp
  · exact nextPair_blk_L sp

/-- Functoriality of `H` under Lemma 10: `H (nextPair sp) ph u = H sp ph (theta u)`. -/
theorem H_nextPair (sp : SuitablePair) (ph : Bool) (u : List SL) :
    H (nextPair sp) ph u = H sp ph (applyMorph theta u) := by
  induction u generalizing ph with
  | nil => rfl
  | cons a u ih =>
    simp only [H_cons, applyMorph_cons, H_append, nextPair_blk]
    have hph : applyPhase ph (H sp false (theta a)) = H sp ph (theta a) := by
      cases ph with
      | false => rfl
      | true => simpa using (H_comp sp false (theta a)).symm
    have hfp : flipParity ph (theta a).length = !ph := by
      unfold flipParity
      simp [theta_length_odd a]
    rw [hph, hfp, ih]

/-- Infinite hierarchy of suitable pairs: `levelPair 0 = level0Pair`,
`levelPair (i + 1) = nextPair (levelPair i)`. -/
def levelPair : ℕ → SuitablePair
  | 0 => level0Pair
  | i + 1 => nextPair (levelPair i)

theorem levelPair_blk_S_length_step (sp : SuitablePair) :
    13 * (blk sp SL.S).length ≤ (blk (nextPair sp) SL.S).length := by
  rw [nextPair_blk_S]
  have h := H_length_ge sp false SigmaWord
  simpa [SigmaWord] using h

theorem levelPair_blk_S_length_ge (i : ℕ) :
    5 * 2 ^ i ≤ (blk (levelPair i) SL.S).length := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hstep := levelPair_blk_S_length_step (levelPair i)
    change 13 * (blk (levelPair i) SL.S).length ≤ (blk (levelPair (i + 1)) SL.S).length at hstep
    have hpow : 5 * 2 ^ (i + 1) = 2 * (5 * 2 ^ i) := by ring
    omega

end RoteFibonacciReversal
