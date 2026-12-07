/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.OfFn
import RoteFibonacciReversal.RoteFibonacciWord
import RoteFibonacciReversal.SuitablePairsAndLemma4
import RoteFibonacciReversal.Level0AndPhiParsing
import RoteFibonacciReversal.MainRigidity

/-!
# Palomar Challenge Bridge for `RoteFibonacciReversal`

Proves the 6 self-contained, proof-free specification theorems in
`RoteFibonacciReversal.Challenge` directly from the `RoteFibonacciReversal`
library so that Palomar Comparator sees byte-identical kernel terms.
-/

@[expose] public section

namespace RoteFibonacciReversal.Challenge

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- Bitwise complement of a binary word. -/
def compWord (w : List Bool) : List Bool := w.map (!·)

/-- Contiguous length-`n` slice of a one-sided infinite word starting at `i`. -/
def sliceOne {α : Type*} (x : ℕ → α) (i n : ℕ) : List α :=
  List.ofFn (fun k : Fin n => x (i + k.val))

/-- Length-`n` prefix of a one-sided infinite word. -/
def prefixOf {α : Type*} (x : ℕ → α) (n : ℕ) : List α := sliceOne x 0 n

/-- Finite word `w` occurs as a contiguous factor in the one-sided word `x`. -/
def IsFactorOne {α : Type*} (x : ℕ → α) (w : List α) : Prop :=
  ∃ i : ℕ, sliceOne x i w.length = w

/-- Two one-sided words have identical factor sets. -/
def HasSameFactorsOne {α : Type*} (x y : ℕ → α) : Prop :=
  ∀ w : List α, IsFactorOne x w ↔ IsFactorOne y w

/-- Strict periodicity of a one-sided infinite word. -/
def PeriodicOne {α : Type*} (x : ℕ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, x (n + p) = x n

/-- Apply a morphism letter-by-letter to a finite word. -/
def applyMorph {α β : Type*} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

/-- Iterate an endomorphism `f` `n` times on a finite word. -/
def iterMorph {α : Type*} (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

/-- The Rote–Fibonacci word `r`: `r[n] = (1 + ⌊(n + 2) / φ⌋) mod 2`
(represented in `Bool` as `decide (⌊(n + 2) / φ⌋ % 2 = 0)`). -/
noncomputable def roteFib (n : ℕ) : Bool :=
  decide (⌊((n + 2 : ℕ) : ℝ) / φ⌋ % 2 = 0)

/-- Badkobeh–Ochem's 5-letter morphism `f_5 : 0↦01, 1↦23, 2↦4, 3↦21, 4↦0`. -/
def f5 : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [0, 1]
  | ⟨1, _⟩ => [2, 3]
  | ⟨2, _⟩ => [4]
  | ⟨3, _⟩ => [2, 1]
  | ⟨4, _⟩ => [0]

/-- Badkobeh–Ochem's infinite 5-letter fixed point `b_5 = f_5^∞(0)`. -/
def b5 (n : ℕ) : Fin 5 := (iterMorph f5 n [0]).getD n 0

/-- Badkobeh–Ochem's erasing binary morphism `g_rf : 0↦01, 1↦10, 2↦ε, 3↦11, 4↦00`. -/
def gRf : Fin 5 → List Bool
  | ⟨0, _⟩ => [false, true]
  | ⟨1, _⟩ => [true, false]
  | ⟨2, _⟩ => []
  | ⟨3, _⟩ => [true, true]
  | ⟨4, _⟩ => [false, false]

/-- The infinite binary word `w = g_rf(b_5)`. -/
def wGrf (n : ℕ) : Bool := (applyMorph gRf (prefixOf b5 (n + 1))).getD n false

/-- A finite word `w` has period `p` (`1 ≤ p`, `w[i + p] = w[i]` whenever `i + p < w.length`). -/
def IsPeriod {α : Type*} (w : List α) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ i : ℕ, i + p < w.length → w[i + p]? = w[i]?

/-- Block-type alphabet `{S, L}` (short and long blocks). -/
inductive SL : Type
  | S : SL
  | L : SL
  deriving DecidableEq, Repr

/-- Currie–Rampersad morphism `Φ : S ↦ SL, L ↦ SLL`. -/
def Phi : SL → List SL
  | SL.S => [SL.S, SL.L]
  | SL.L => [SL.S, SL.L, SL.L]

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

/-- Conditional bitwise complement controlled by a Boolean phase. -/
def applyPhase (ph : Bool) (w : List Bool) : List Bool :=
  if ph then compWord w else w

/-- Alternating-phase block image `H sp ph u` of a finite word `u : List SL`. -/
def H (sp : SuitablePair) : Bool → List SL → List Bool
  | _, [] => []
  | ph, a :: u => applyPhase ph (blk sp a) ++ H sp (!ph) u

/-- A binary word `w` contains a nonempty factor of the form `x x x^R`. -/
def ContainsXXXR (w : List Bool) : Prop :=
  ∃ pre x suf : List Bool, x ≠ [] ∧ w = pre ++ x ++ x ++ x.reverse ++ suf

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

/-- Contiguous length-`n` slice of a two-sided infinite word `x : ℤ → α` starting at `i : ℤ`. -/
def sliceTwo {α : Type*} (x : ℤ → α) (i : ℤ) (n : ℕ) : List α :=
  List.ofFn (fun k : Fin n => x (i + (k.val : ℤ)))

/-- Finite word `w` occurs as a contiguous factor of the two-sided word `x`. -/
def IsFactorTwo {α : Type*} (x : ℤ → α) (w : List α) : Prop :=
  ∃ i : ℤ, sliceTwo x i w.length = w

/-- One-sided recurrence: every finite factor occurs at least twice. -/
def RecurrentOne {α : Type*} (x : ℕ → α) : Prop :=
  ∀ w : List α, IsFactorOne x w →
    ∃ i j : ℕ, i < j ∧ sliceOne x i w.length = w ∧ sliceOne x j w.length = w

/-- Two-sided recurrence: every finite factor occurs at least twice. -/
def RecurrentTwo {α : Type*} (x : ℤ → α) : Prop :=
  ∀ w : List α, IsFactorTwo x w →
    ∃ i j : ℤ, i < j ∧ sliceTwo x i w.length = w ∧ sliceTwo x j w.length = w

/-- Two-sided periodicity with positive period `p`. -/
def PeriodicTwo {α : Type*} (x : ℤ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, x (n + (p : ℤ)) = x n

/-- One-sided word `x` avoids all nonempty factors of the form `u u u^R`. -/
def AvoidsXXXROne (x : ℕ → Bool) : Prop :=
  ∀ w : List Bool, IsFactorOne x w → ¬ ContainsXXXR w

/-- Two-sided word `x` avoids all nonempty factors of the form `u u u^R`. -/
def AvoidsXXXRTwo (x : ℤ → Bool) : Prop :=
  ∀ w : List Bool, IsFactorTwo x w → ¬ ContainsXXXR w

/-- Extended-real critical exponent of an infinite binary word `w : ℕ → Bool`:
the supremum in `EReal` of `|u| / p` over all nonempty factors `u` of `w` and periods `p ≥ 1`. -/
noncomputable def critExpEReal (w : ℕ → Bool) : EReal :=
  sSup { e : EReal | ∃ (u : List Bool) (p : ℕ), u ≠ [] ∧ 1 ≤ p ∧
    IsFactorOne w u ∧ IsPeriod u p ∧ e = (((u.length : ℝ) / (p : ℝ) : ℝ) : EReal) }

/-! ### Private translation lemmas to `RoteFibonacciReversal` -/

private theorem iterMorph_eq {α : Type*} (f : α → List α) :
    ∀ (n : ℕ) (w : List α), iterMorph f n w = RoteFibonacciReversal.iterMorph f n w
  | 0, _ => rfl
  | n + 1, w => congrArg (RoteFibonacciReversal.applyMorph f) (iterMorph_eq f n w)

private theorem f5_eq : f5 = RoteFibonacciReversal.f5 := by
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

private theorem gRf_eq : gRf = RoteFibonacciReversal.gRf := by
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

private theorem list_getD_eq {α : Type*} :
    ∀ (l : List α) (n : ℕ) (d : α) (h : n < l.length), l.getD n d = l[n]'h
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, n + 1, d, h => list_getD_eq t n d (Nat.lt_of_succ_lt_succ h)

private theorem b5_eq : b5 = RoteFibonacciReversal.b5 := by
  funext n
  change (iterMorph f5 n [0]).getD n 0 =
    (RoteFibonacciReversal.iterMorph RoteFibonacciReversal.f5 n [0])[n]'(
      RoteFibonacciReversal.lt_iterMorph_length RoteFibonacciReversal.f5_prolongable n)
  rw [f5_eq, iterMorph_eq]
  exact list_getD_eq _ n 0
    (RoteFibonacciReversal.lt_iterMorph_length RoteFibonacciReversal.f5_prolongable n)

private theorem wGrf_eq : wGrf = RoteFibonacciReversal.wGrf := by
  funext n
  have hlen : n < (RoteFibonacciReversal.applyMorph RoteFibonacciReversal.gRf
      (RoteFibonacciReversal.prefixOf RoteFibonacciReversal.b5 (n + 1))).length := by
    have h := RoteFibonacciReversal.gRfLen_ge (n + 1)
    unfold RoteFibonacciReversal.gRfLen at h
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) h
  change (applyMorph gRf (prefixOf b5 (n + 1))).getD n false =
    (RoteFibonacciReversal.applyMorph RoteFibonacciReversal.gRf
      (RoteFibonacciReversal.prefixOf RoteFibonacciReversal.b5 (n + 1)))[n]'hlen
  rw [gRf_eq, b5_eq]
  exact list_getD_eq _ n false hlen

private theorem isPeriod_iff {α : Type*} (w : List α) (p : ℕ) :
    IsPeriod w p ↔ RoteFibonacciReversal.IsPeriod w p := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i hi => ?_⟩
    have hi0 : i < w.length := Nat.lt_of_le_of_lt (Nat.le_add_right i p) hi
    have hq := h i hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi0] at hq
    exact Option.some.inj hq
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i hi => ?_⟩
    have hi0 : i < w.length := Nat.lt_of_le_of_lt (Nat.le_add_right i p) hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi0]
    exact congrArg some (h i hi)

private def slToLib : SL → RoteFibonacciReversal.SL
  | SL.S => RoteFibonacciReversal.SL.S
  | SL.L => RoteFibonacciReversal.SL.L

private def spToLib (sp : SuitablePair) : RoteFibonacciReversal.SuitablePair :=
  { l := sp.l, m := sp.m, p := sp.p, hl := sp.hl, hm := sp.hm, hp := sp.hp,
    hpal := sp.hpal, hdecomp := sp.hdecomp }

private theorem blk_eq (sp : SuitablePair) (a : SL) :
    blk sp a = RoteFibonacciReversal.blk (spToLib sp) (slToLib a) := by
  cases a <;> rfl

private theorem H_eq (sp : SuitablePair) :
    ∀ (ph : Bool) (u : List SL),
      H sp ph u = RoteFibonacciReversal.H (spToLib sp) ph (u.map slToLib)
  | _, [] => rfl
  | ph, a :: u => by
    change applyPhase ph (blk sp a) ++ H sp (!ph) u =
      RoteFibonacciReversal.applyPhase ph (RoteFibonacciReversal.blk (spToLib sp) (slToLib a)) ++
        RoteFibonacciReversal.H (spToLib sp) (!ph) (u.map slToLib)
    rw [blk_eq, H_eq sp (!ph) u]
    rfl

private theorem B_set_map_eq :
    B_set.map (List.map slToLib) = RoteFibonacciReversal.B_set := by
  decide

private def bMapLib (b : List SL) : List RoteFibonacciReversal.SL :=
  b.map slToLib

private theorem memBMap {b : List SL} (hb : b ∈ B_set) :
    bMapLib b ∈ RoteFibonacciReversal.B_set := by
  unfold bMapLib
  rw [← B_set_map_eq]
  exact List.mem_map_of_mem hb

private theorem H_eq_map (sp : SuitablePair) (ph : Bool) (u : List SL) :
    H sp ph u = RoteFibonacciReversal.H (spToLib sp) ph (bMapLib u) :=
  H_eq sp ph u

private theorem critExpEReal_eq (w : ℕ → Bool) :
    critExpEReal w = RoteFibonacciReversal.critExpEReal w := by
  unfold critExpEReal RoteFibonacciReversal.critExpEReal
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, p, hu, hp, hf, hper, rfl⟩
    exact ⟨u, p, hu, hp, hf, (isPeriod_iff u p).mp hper, rfl⟩
  · rintro ⟨u, p, hu, hp, hf, hper, rfl⟩
    exact ⟨u, p, hu, hp, hf, (isPeriod_iff u p).mpr hper, rfl⟩

/-! ### Compared main results (6 of 6 main results) -/

/-- **Factor language of `g_rf(b_5)`:**
`g_rf(b_5)` and the Rote–Fibonacci word `r` have the exact same set of finite factors. -/
theorem wGrf_hasSameFactors_roteFib : HasSameFactorsOne wGrf roteFib := by
  rw [wGrf_eq]
  exact RoteFibonacciReversal.wGrf_hasSameFactors_roteFib

/-- **Currie–Rampersad Lemma 4, for every suitable pair:**
For every suitable pair `sp`, every word `b ∈ B_set`, and either phase `ph : Bool`,
`H sp ph b` contains a nonempty factor `x x x^R`. -/
theorem currie_rampersad_lemma4 (sp : SuitablePair) (b : List SL) (hb : b ∈ B_set) (ph : Bool) :
    ContainsXXXR (H sp ph b) := by
  rw [H_eq_map]
  exact RoteFibonacciReversal.currie_rampersad_lemma4 (spToLib sp) (bMapLib b) (memBMap hb) ph

/-- **Two-sided rigidity:**
Every two-sided recurrent binary word `x : ℤ → Bool` avoiding `x x x^R` is either periodic
or has the exact same set of finite factors as the Rote–Fibonacci word `r`. -/
theorem rote_fib_rigidity_two_sided {x : ℤ → Bool} (hrec : RecurrentTwo x) (hav : AvoidsXXXRTwo x) :
    PeriodicTwo x ∨ ∀ u : List Bool, IsFactorTwo x u ↔ IsFactorOne roteFib u :=
  RoteFibonacciReversal.rote_fib_rigidity_two_sided hrec hav

/-- **One-sided rigidity:**
Every one-sided recurrent binary word `x : ℕ → Bool` avoiding `x x x^R` is either strictly
periodic or has the exact same set of finite factors as the Rote–Fibonacci word `r`. -/
theorem rote_fib_rigidity_one_sided {x : ℕ → Bool} (hrec : RecurrentOne x) (hav : AvoidsXXXROne x) :
    PeriodicOne x ∨ HasSameFactorsOne x roteFib :=
  RoteFibonacciReversal.rote_fib_rigidity_one_sided hrec hav

/-- **Rigidity relative to Badkobeh–Ochem's `g_rf(b_5)`:**
Every one-sided recurrent binary word avoiding `x x x^R` is either strictly periodic or has
the exact same set of finite factors as `g_rf(b_5)`. -/
theorem rote_fib_rigidity_grf_b5 {x : ℕ → Bool} (hrec : RecurrentOne x) (hav : AvoidsXXXROne x) :
    PeriodicOne x ∨ HasSameFactorsOne x wGrf := by
  rw [wGrf_eq]
  exact RoteFibonacciReversal.rote_fib_rigidity_grf_b5 hrec hav

/-- **Critical exponent at least `2 + φ` (`EReal` form):**
Every infinite binary word `w : ℕ → Bool` avoiding `x x x^R` has critical exponent
`critExpEReal w ≥ 2 + φ`. -/
theorem arbitrary_avoider_critExpEReal_ge_two_add_phi {w : ℕ → Bool} (hav : AvoidsXXXROne w) :
    ((2 + φ : ℝ) : EReal) ≤ critExpEReal w := by
  rw [critExpEReal_eq]
  exact RoteFibonacciReversal.arbitrary_avoider_critExpEReal_ge_two_add_phi hav

end RoteFibonacciReversal.Challenge
