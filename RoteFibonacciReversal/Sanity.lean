/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Literal-Mode Statement-Fidelity Sanity Checks for `RoteFibonacciReversal.Challenge`
Concrete affirmative and negative tests covering all definitions in `Challenge.lean`
and non-vacuity witnesses for all 5 quantified compared theorems (the 6th,
`wGrf_hasSameFactors_roteFib`, has 0 leading binders).
-/

@[expose] public section

namespace RoteFibSanity

open RoteFibonacciReversal.Challenge

/-! ## Concrete Helpers (`sp0`, `altOne`, `altTwo`, and `ContainsXXXR` obstruction) -/

def sp0 : SuitablePair where
  l := [false, false, true, false]
  m := [false]
  p := [false, false]
  hl := by decide
  hm := by decide
  hp := by decide
  hpal := by decide
  hdecomp := by decide

def altOne (n : ℕ) : Bool := decide (n % 2 = 0)
def altTwo (n : ℤ) : Bool := decide (n % 2 = 0)

theorem not_containsXXXR_of_adj_ne (w : List Bool)
    (hadj : ∀ k : ℕ, k + 1 < w.length → w[k]? ≠ w[k + 1]?) : ¬ ContainsXXXR w := by
  rintro ⟨pre, x, suf, hx, rfl⟩
  set a : Bool := x.getLast hx
  have hsplit : x = x.dropLast ++ [a] := (List.dropLast_append_getLast hx).symm
  have hrev : x.reverse = a :: x.dropLast.reverse := by
    conv_lhs => rw [hsplit]
    simp
  set p1 : List Bool := pre ++ x ++ x.dropLast
  set p2 : List Bool := x.dropLast.reverse ++ suf
  have hrew : pre ++ x ++ x ++ x.reverse ++ suf = p1 ++ a :: a :: p2 := by
    calc pre ++ x ++ x ++ x.reverse ++ suf
        = pre ++ x ++ (x.dropLast ++ [a]) ++ (a :: x.dropLast.reverse) ++ suf := by
            conv_lhs => rw [hrev]; arg 1; arg 1; arg 2; rw [hsplit]
      _ = p1 ++ a :: a :: p2 := by simp [p1, p2, List.append_assoc]
  rw [hrew] at hadj
  have hlt : p1.length + 1 < (p1 ++ a :: a :: p2).length := by simp
  have hneq := hadj p1.length hlt
  have h0 : (p1 ++ a :: a :: p2)[p1.length]? = some a := by simp
  have h1 : (p1 ++ a :: a :: p2)[p1.length + 1]? = some a := by
    rw [List.getElem?_append_right (Nat.le_succ _)]
    simp
  exact hneq (h0.trans h1.symm)

/-! ## Positive and Negative Definition Tests -/

theorem phi_pos : (3 / 2 : ℝ) < φ := by
  unfold φ
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem phi_neg : φ ≠ 2 := by
  unfold φ
  have hsqrt : Real.sqrt 5 < (3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem compWord_pos : compWord [false, true] = [true, false] := by decide
theorem compWord_neg : compWord [false, true] ≠ [false, true] := by decide

theorem sliceOne_pos : sliceOne altOne 1 3 = [false, true, false] := by decide
theorem sliceOne_neg : sliceOne altOne 1 3 ≠ [true, false, true] := by decide

theorem prefixOf_pos : prefixOf altOne 3 = [true, false, true] := by decide
theorem prefixOf_neg : prefixOf altOne 3 ≠ [false, true, false] := by decide

theorem IsFactorOne_pos : IsFactorOne altOne [false, true] := ⟨1, by decide⟩
theorem IsFactorOne_neg : ¬ IsFactorOne altOne [true, true] := by
  rintro ⟨i, hi⟩
  have h0 := congr_arg (fun l => l[0]?) hi
  have h1 := congr_arg (fun l => l[1]?) hi
  simp [sliceOne, altOne] at h0 h1
  omega

theorem HasSameFactorsOne_pos : HasSameFactorsOne altOne altOne := fun _ => Iff.rfl
theorem HasSameFactorsOne_neg : ¬ HasSameFactorsOne altOne (fun _ => true) := by
  intro h
  have hmem : IsFactorOne (fun _ : ℕ => true) [true, true] := ⟨0, by decide⟩
  exact IsFactorOne_neg ((h [true, true]).mpr hmem)

theorem PeriodicOne_pos : PeriodicOne altOne := by
  refine ⟨2, by decide, fun n => ?_⟩
  unfold altOne
  simp only [decide_eq_decide]
  omega

theorem PeriodicOne_neg : ¬ PeriodicOne (fun n : ℕ => decide (n = 0)) := by
  rintro ⟨p, hp, hper⟩
  have h0 := hper 0
  simp only [Nat.zero_add, decide_true, decide_eq_true_eq] at h0
  omega

theorem applyMorph_pos : applyMorph f5 [0, 2] = [0, 1, 4] := by decide
theorem applyMorph_neg : applyMorph f5 [0, 2] ≠ [0, 2] := by decide

theorem iterMorph_pos : iterMorph f5 2 [0] = [0, 1, 2, 3] := by decide
theorem iterMorph_neg : iterMorph f5 2 [0] ≠ [0, 1] := by decide

theorem roteFib_pos : roteFib 2 = true := by
  unfold roteFib
  have hlo : (3 / 2 : ℝ) < φ := phi_pos
  have hhi : φ < 2 := by
    unfold φ
    have hsqrt : Real.sqrt 5 < (3 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hfl : ⌊(4 : ℝ) / φ⌋ = 2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  simp only [Nat.reduceAdd, Nat.cast_ofNat, hfl]
  decide

theorem roteFib_neg : roteFib 0 ≠ true := by
  unfold roteFib
  have hlo : (3 / 2 : ℝ) < φ := phi_pos
  have hhi : φ < 2 := by
    unfold φ
    have hsqrt : Real.sqrt 5 < (3 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hfl : ⌊(2 : ℝ) / φ⌋ = 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  simp only [Nat.reduceAdd, Nat.cast_ofNat, hfl]
  decide

theorem f5_pos : f5 0 = [0, 1] := by decide
theorem f5_neg : f5 0 ≠ [1, 0] := by decide

theorem b5_pos : b5 1 = 1 := by decide
theorem b5_neg : b5 1 ≠ 0 := by decide

theorem gRf_pos : gRf 0 = [false, true] := by decide
theorem gRf_neg : gRf 2 ≠ [false] := by decide

theorem wGrf_pos : wGrf 0 = false := by decide
theorem wGrf_neg : wGrf 1 ≠ false := by decide

theorem IsPeriod_pos : IsPeriod [true, false, true, false] 2 := by
  refine ⟨by decide, fun i hi => ?_⟩
  simp at hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => omega

theorem IsPeriod_neg : ¬ IsPeriod [true, false] 1 := by
  rintro ⟨_, h⟩
  have h0 := h 0 (by decide)
  cases h0

theorem SL_pos : SL.S = SL.S := rfl
theorem SL_neg : SL.S ≠ SL.L := by decide

theorem Phi_pos : Phi SL.S = [SL.S, SL.L] := by decide
theorem Phi_neg : Phi SL.L ≠ [SL.S, SL.L] := by decide

theorem SuitablePair_pos : Nonempty SuitablePair := ⟨sp0⟩
theorem SuitablePair_neg : ¬ ∃ sp : SuitablePair, sp.l = [] := by
  rintro ⟨sp, h⟩
  exact sp.hl h

theorem blk_pos : blk sp0 SL.S = [false, false, true, false, false] := by decide
theorem blk_neg : blk sp0 SL.L ≠ [false, false, true, false, false] := by decide

theorem applyPhase_pos : applyPhase true [false, true] = [true, false] := by decide
theorem applyPhase_neg : applyPhase false [false, true] ≠ [true, false] := by decide

theorem H_pos : H sp0 false [SL.S] = [false, false, true, false, false] := by decide
theorem H_neg : H sp0 true [SL.S] ≠ [false, false, true, false, false] := by decide

theorem ContainsXXXR_pos : ContainsXXXR [false, false, false] :=
  ⟨[], [false], [], by decide, by decide⟩

theorem ContainsXXXR_neg : ¬ ContainsXXXR [false, true] := by
  rintro ⟨pre, x, suf, hx, h⟩
  have hlen := congr_arg List.length h
  have hxpos : 1 ≤ x.length := List.length_pos_iff.mpr hx
  simp at hlen
  omega

theorem B_set_pos : [SL.S, SL.S, SL.S, SL.S, SL.L, SL.L] ∈ B_set := by decide
theorem B_set_neg : ([] : List SL) ∉ B_set := by decide

theorem sliceTwo_pos : sliceTwo altTwo (-1) 3 = [false, true, false] := by decide
theorem sliceTwo_neg : sliceTwo altTwo (-1) 3 ≠ [true, false, true] := by decide

theorem IsFactorTwo_pos : IsFactorTwo altTwo [false, true] := ⟨-1, by decide⟩
theorem IsFactorTwo_neg : ¬ IsFactorTwo altTwo [true, true] := by
  rintro ⟨i, hi⟩
  have h0 := congr_arg (fun l => l[0]?) hi
  have h1 := congr_arg (fun l => l[1]?) hi
  simp [sliceTwo, altTwo] at h0 h1
  omega

theorem RecurrentOne_pos : RecurrentOne altOne := by
  rintro w ⟨i, hi⟩
  refine ⟨i, i + 2, by omega, hi, ?_⟩
  calc sliceOne altOne (i + 2) w.length
      = sliceOne altOne i w.length := by
          unfold sliceOne
          congr 1
          funext k
          unfold altOne
          simp only [decide_eq_decide]
          omega
    _ = w := hi

theorem RecurrentOne_neg : ¬ RecurrentOne (fun n : ℕ => decide (n = 0)) := by
  intro hrec
  rcases hrec [true] ⟨0, by decide⟩ with ⟨i, j, hij, hi, hj⟩
  have h0 := congr_arg (fun l => l[0]?) hi
  have h1 := congr_arg (fun l => l[0]?) hj
  simp [sliceOne] at h0 h1
  omega

theorem RecurrentTwo_pos : RecurrentTwo altTwo := by
  rintro w ⟨i, hi⟩
  refine ⟨i, i + 2, by omega, hi, ?_⟩
  calc sliceTwo altTwo (i + 2) w.length
      = sliceTwo altTwo i w.length := by
          unfold sliceTwo
          congr 1
          funext k
          unfold altTwo
          simp only [decide_eq_decide]
          omega
    _ = w := hi

theorem RecurrentTwo_neg : ¬ RecurrentTwo (fun n : ℤ => decide (n = 0)) := by
  intro hrec
  rcases hrec [true] ⟨0, by decide⟩ with ⟨i, j, hij, hi, hj⟩
  have h0 := congr_arg (fun l => l[0]?) hi
  have h1 := congr_arg (fun l => l[0]?) hj
  simp [sliceTwo] at h0 h1
  omega

theorem PeriodicTwo_pos : PeriodicTwo altTwo := by
  refine ⟨2, by decide, fun n => ?_⟩
  unfold altTwo
  simp only [decide_eq_decide]
  omega

theorem PeriodicTwo_neg : ¬ PeriodicTwo (fun n : ℤ => decide (n = 0)) := by
  rintro ⟨p, hp, hper⟩
  have h0 := hper 0
  simp only [Int.zero_add, decide_true, decide_eq_true_eq] at h0
  omega

theorem AvoidsXXXROne_pos : AvoidsXXXROne altOne := by
  rintro w ⟨i, hi⟩
  rw [← hi]
  apply not_containsXXXR_of_adj_ne
  intro k hk
  simp only [sliceOne, List.length_ofFn] at hk
  simp only [sliceOne, List.getElem?_ofFn, show k < w.length by omega, hk, dite_true,
    Option.some.injEq, ne_eq, altOne, decide_eq_decide]
  omega

theorem AvoidsXXXROne_neg : ¬ AvoidsXXXROne (fun _ => false) := by
  intro h
  exact h [false, false, false] ⟨0, by decide⟩ ContainsXXXR_pos

theorem AvoidsXXXRTwo_pos : AvoidsXXXRTwo altTwo := by
  rintro w ⟨i, hi⟩
  rw [← hi]
  apply not_containsXXXR_of_adj_ne
  intro k hk
  simp only [sliceTwo, List.length_ofFn] at hk
  simp only [sliceTwo, List.getElem?_ofFn, show k < w.length by omega, hk, dite_true,
    Option.some.injEq, ne_eq, altTwo, decide_eq_decide]
  omega

theorem AvoidsXXXRTwo_neg : ¬ AvoidsXXXRTwo (fun _ => false) := by
  intro h
  exact h [false, false, false] ⟨0, by decide⟩ ContainsXXXR_pos

theorem critExpEReal_pos : ((1 : ℝ) : EReal) ≤ critExpEReal (fun _ => false) := by
  unfold critExpEReal
  refine le_sSup ?_
  refine ⟨[false], 1, by decide, le_rfl, ⟨0, by decide⟩, ⟨le_rfl, fun i hi => by simp at hi⟩, ?_⟩
  norm_num

theorem critExpEReal_neg : critExpEReal (fun _ => false) ≠ ((0 : ℝ) : EReal) := by
  intro heq
  have h := critExpEReal_pos
  rw [heq] at h
  have h01 : (1 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp h
  linarith

/-! ## Non-Vacuity Witnesses (All 6 Compared Theorems) -/

theorem wGrf_hasSameFactors_roteFib_nonvacuous :
    ∃ (_w : List Bool), True :=
  ⟨[], trivial⟩

theorem currie_rampersad_lemma4_nonvacuous :
    ∃ (_sp : SuitablePair) (b : List SL) (_ : b ∈ B_set) (_ph : Bool), True :=
  ⟨sp0, [SL.S, SL.S, SL.S, SL.S, SL.L, SL.L], B_set_pos, false, trivial⟩

theorem rote_fib_rigidity_two_sided_nonvacuous :
    ∃ (x : ℤ → Bool) (_ : RecurrentTwo x) (_ : AvoidsXXXRTwo x), True :=
  ⟨altTwo, RecurrentTwo_pos, AvoidsXXXRTwo_pos, trivial⟩

theorem rote_fib_rigidity_one_sided_nonvacuous :
    ∃ (x : ℕ → Bool) (_ : RecurrentOne x) (_ : AvoidsXXXROne x), True :=
  ⟨altOne, RecurrentOne_pos, AvoidsXXXROne_pos, trivial⟩

theorem rote_fib_rigidity_grf_b5_nonvacuous :
    ∃ (x : ℕ → Bool) (_ : RecurrentOne x) (_ : AvoidsXXXROne x), True :=
  ⟨altOne, RecurrentOne_pos, AvoidsXXXROne_pos, trivial⟩

theorem arbitrary_avoider_critExpEReal_ge_two_add_phi_nonvacuous :
    ∃ (w : ℕ → Bool) (_ : AvoidsXXXROne w), True :=
  ⟨altOne, AvoidsXXXROne_pos, trivial⟩

end RoteFibSanity
