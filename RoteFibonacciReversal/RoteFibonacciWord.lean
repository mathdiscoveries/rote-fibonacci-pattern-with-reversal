/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-!
# The Rote–Fibonacci Word `r`, Golden-Ratio Rotation, and the `g_rf(b_5)` identity (`g_rf(b_5) = 0 · comp(r)`)

This module establishes the foundational combinatorics on words, Beatty/Sturmian identities,
and a second, direct unconditional proof of **the `g_rf(b_5)` factor-set theorem** (the Section 5
observation of Badkobeh & Ochem, *Theoret. Comput. Sci.* 588 (2015), first proved as Theorem 3 of
Hughes 2026, our earlier paper on `b_5`):

1. Golden ratio `φ = (1 + √5) / 2`, elementary irrationality (`rat_add_rat_mul_phi_eq_zero`,
   `irrational_phi`, `irrational_inv_two_phi`), and Fibonacci approximation identities.
2. General prolongable morphisms and fixed points (`applyMorph`, `iterMorph`, `fixedPoint`).
3. The Fibonacci morphism `μ` (`0 ↦ 01, 1 ↦ 0`), its fixed point `fibWord`, and the
   unconditional Beatty/Sturmian closed forms:
   `1 - (fibWord j).toNat = ⌊(j + 2) / φ⌋ - ⌊(j + 1) / φ⌋` and
   `(fibWord j).toNat = 2 + ⌊(j + 1) * φ⌋ - ⌊(j + 2) * φ⌋`.
4. The Rote–Fibonacci word `roteFib n = decide (⌊(n + 2) / φ⌋ % 2 = 0)`, Du–Mousavi–Schaeffer–
   Shallit Corollary 36 (`eqDiff roteFib j = fibWord (j + 1)`), and Theorem 35 Description 0
   (concatenation of alternating runs of lengths `2 - fibWord i`).
5. **Unconditional the `g_rf(b_5)` identity**: for `b_5 = f_5^∞(0)` and `g_rf` (`0↦01, 1↦10, 2↦ε, 3↦11, 4↦00`),
   9-pair 2-factor closure, sliding-block image `eqDiff wGrf = K(b_5)`, 9 delay relations in
   `List Bool` (no free-group machinery required), `eqDiff wGrf = fibWord`,
   `wGrf n = decide (⌊(n + 1) / φ⌋ % 2 = 1)`, and `wGrf = 0 · comp(roteFib)`.
6. **Uniform Kronecker Density** for irrational rotations on `ℝ / ℤ`, proving:
   - `HasSameFactorsOne wGrf roteFib` (`Fact(g_rf(b_5)) = Fact(r)`),
   - `roteFib_factors_closed_comp` (`u ∈ Fact(r) ↔ comp(u) ∈ Fact(r)`),
   - `roteFib_uniformly_recurrent`,
   - `roteFib_not_eventuallyPeriodic`,
   - `roteFib_factor_complexity` (`|Fact_n(r)| = 2n` for `n ≥ 1`, Du et al. Theorem 43), and
   - `roteFib_has_pow_approaching_two_add_phi` (unconditional `2 + φ` exponent lower bound).
-/

@[expose] public section

namespace RoteFibonacciReversal

/-! ## Section 1: Golden Ratio `φ` and Elementary Irrationality -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem sqrt5_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

theorem two_lt_sqrt5 : 2 < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]

theorem sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]

theorem phi_pos : 0 < φ := by
  unfold φ; linarith [sqrt5_pos]

theorem one_lt_phi : 1 < φ := by
  unfold φ; linarith [two_lt_sqrt5]

theorem phi_lt_two : φ < 2 := by
  unfold φ; linarith [sqrt5_lt_three]

theorem phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ; nlinarith [sqrt5_sq]

theorem inv_phi : 1 / φ = φ - 1 := by
  have hne : φ ≠ 0 := ne_of_gt phi_pos
  rw [div_eq_iff hne]
  nlinarith [phi_sq]

theorem inv_phi_pos : 0 < 1 / φ := by
  rw [inv_phi]; linarith [one_lt_phi]

theorem inv_phi_lt_one : 1 / φ < 1 := by
  rw [inv_phi]; linarith [phi_lt_two]

theorem inv_two_phi_pos : 0 < 1 / (2 * φ) := by
  have h := phi_pos
  positivity

theorem inv_two_phi_lt_half : 1 / (2 * φ) < 1 / 2 := by
  have h1 : 1 / (2 * φ) = (1 / φ) / 2 := by ring
  rw [h1]
  linarith [inv_phi_lt_one]

theorem five_dvd_of_five_dvd_sq {k : ℤ} (h : 5 ∣ k ^ 2) : 5 ∣ k := by
  have hmod : k ^ 2 % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have hsq : k ^ 2 % 5 = (k % 5) * (k % 5) % 5 := by rw [sq, Int.mul_emod]
  rw [hsq] at hmod
  set r := k % 5
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by decide)
  have hr5 : r < 5 := Int.emod_lt_of_pos k (by decide)
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with hr | hr | hr | hr | hr
  · exact Int.dvd_of_emod_eq_zero hr
  all_goals rw [hr] at hmod; norm_num at hmod

theorem int_sq_eq_five_mul_sq_aux :
    ∀ K : ℕ, ∀ m n : ℤ, m.natAbs ≤ K → m ^ 2 = 5 * n ^ 2 → m = 0 ∧ n = 0 := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro m n hm hsq
    by_cases hm0 : m = 0
    · subst hm0
      have hn2 : n ^ 2 = 0 := by omega
      exact ⟨rfl, sq_eq_zero_iff.mp hn2⟩
    · rcases five_dvd_of_five_dvd_sq ⟨n ^ 2, hsq⟩ with ⟨m₁, rfl⟩
      have hn_sq : n ^ 2 = 5 * m₁ ^ 2 := by linarith
      rcases five_dvd_of_five_dvd_sq ⟨m₁ ^ 2, hn_sq⟩ with ⟨n₁, rfl⟩
      have hm1_sq : m₁ ^ 2 = 5 * n₁ ^ 2 := by linarith
      have hm1_ne : m₁ ≠ 0 := by omega
      have hpos : 0 < m₁.natAbs := Int.natAbs_pos.mpr hm1_ne
      have habs : (5 * m₁).natAbs = 5 * m₁.natAbs := by rw [Int.natAbs_mul]; rfl
      have hlt : m₁.natAbs < K := by omega
      rcases ih m₁.natAbs hlt m₁ n₁ (le_refl _) hm1_sq with ⟨rfl, rfl⟩
      simp

theorem int_sq_eq_five_mul_sq {m n : ℤ} (h : m ^ 2 = 5 * n ^ 2) : m = 0 ∧ n = 0 :=
  int_sq_eq_five_mul_sq_aux m.natAbs m n (le_refl _) h

theorem rat_sq_eq_five_mul_sq {p q : ℚ} (h : p ^ 2 = 5 * q ^ 2) : p = 0 ∧ q = 0 := by
  let D : ℤ := (p.den : ℤ) * (q.den : ℤ)
  have hp : p * (D : ℚ) = ((p.num * (q.den : ℤ) : ℤ) : ℚ) := by
    dsimp [D]; push_cast
    calc
      p * ((p.den : ℚ) * (q.den : ℚ)) = (p * (p.den : ℚ)) * (q.den : ℚ) := by ring
      _ = (p.num : ℚ) * (q.den : ℚ) := by rw [Rat.mul_den_eq_num]
  have hq : q * (D : ℚ) = ((q.num * (p.den : ℤ) : ℤ) : ℚ) := by
    dsimp [D]; push_cast
    calc
      q * ((p.den : ℚ) * (q.den : ℚ)) = (q * (q.den : ℚ)) * (p.den : ℚ) := by ring
      _ = (q.num : ℚ) * (p.den : ℚ) := by rw [Rat.mul_den_eq_num]
  have hmul : (p * (D : ℚ)) ^ 2 = 5 * (q * (D : ℚ)) ^ 2 := by
    linear_combination (D : ℚ) ^ 2 * h
  rw [hp, hq] at hmul
  have hint : (p.num * (q.den : ℤ)) ^ 2 = 5 * (q.num * (p.den : ℤ)) ^ 2 := by
    exact_mod_cast hmul
  rcases int_sq_eq_five_mul_sq hint with ⟨h1, h2⟩
  have hqden : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.pos.ne'
  have hpden : (p.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr p.pos.ne'
  exact ⟨Rat.num_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hqden),
         Rat.num_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hpden)⟩

theorem rat_add_rat_mul_sqrt5_eq_zero {p q : ℚ}
    (h : (p : ℝ) + (q : ℝ) * Real.sqrt 5 = 0) : p = 0 ∧ q = 0 := by
  have hsqR : ((p : ℝ)) ^ 2 = 5 * ((q : ℝ)) ^ 2 := by
    have h1 : (p : ℝ) = -(q : ℝ) * Real.sqrt 5 := by linarith
    calc
      (p : ℝ) ^ 2 = (-(q : ℝ) * Real.sqrt 5) ^ 2 := by rw [h1]
      _ = (q : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = 5 * (q : ℝ) ^ 2 := by rw [sqrt5_sq]; ring
  exact rat_sq_eq_five_mul_sq (by exact_mod_cast hsqR)

theorem rat_add_rat_mul_phi_eq_zero {a b : ℚ}
    (h : (a : ℝ) + (b : ℝ) * φ = 0) : a = 0 ∧ b = 0 := by
  have h2 : ((a + b / 2 : ℚ) : ℝ) + ((b / 2 : ℚ) : ℝ) * Real.sqrt 5 = 0 := by
    push_cast; unfold φ at h; linarith
  rcases rat_add_rat_mul_sqrt5_eq_zero h2 with ⟨ha, hb⟩
  exact ⟨by linarith, by linarith⟩

theorem irrational_phi : Irrational φ := by
  intro ⟨q, hq⟩
  have hlin : ((-q : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * φ = 0 := by
    push_cast; linarith
  rcases rat_add_rat_mul_phi_eq_zero hlin with ⟨_, h1⟩
  norm_num at h1

theorem irrational_inv_two_phi : Irrational (1 / (2 * φ)) := by
  intro ⟨q, hq⟩
  have h1 : (1 / (2 * φ) : ℝ) = (φ - 1) / 2 := by
    have := inv_phi
    calc
      1 / (2 * φ) = (1 / φ) / 2 := by ring
      _ = (φ - 1) / 2 := by rw [this]
  have hlin : ((-(2 * q + 1) : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * φ = 0 := by
    push_cast; linarith
  rcases rat_add_rat_mul_phi_eq_zero hlin with ⟨_, h10⟩
  norm_num at h10

theorem nat_mul_inv_phi_ne_int {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (k : ℝ) / φ ≠ (m : ℝ) := by
  intro h
  have h1 : (k : ℝ) * (1 / φ) = (m : ℝ) := by linarith [div_eq_mul_one_div (k : ℝ) φ]
  rw [inv_phi] at h1
  have hlin : ((-(k : ℚ) - (m : ℚ) : ℚ) : ℝ) + ((k : ℚ) : ℝ) * φ = 0 := by
    push_cast; linarith
  rcases rat_add_rat_mul_phi_eq_zero hlin with ⟨_, hk0⟩
  have : k = 0 := by exact_mod_cast hk0
  omega

theorem nat_mul_phi_ne_int {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (k : ℝ) * φ ≠ (m : ℝ) := by
  intro h
  have hlin : ((-(m : ℚ) : ℚ) : ℝ) + ((k : ℚ) : ℝ) * φ = 0 := by
    push_cast; linarith
  rcases rat_add_rat_mul_phi_eq_zero hlin with ⟨_, hk0⟩
  have : k = 0 := by exact_mod_cast hk0
  omega

theorem fract_nat_mul_inv_phi_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    Int.fract ((d : ℝ) * (1 / φ)) ≠ 0 := by
  intro h0
  have heq : (d : ℝ) / φ = ((⌊(d : ℝ) * (1 / φ)⌋ : ℤ) : ℝ) := by
    have hf := Int.floor_add_fract ((d : ℝ) * (1 / φ))
    rw [h0, add_zero] at hf
    linarith [div_eq_mul_one_div (d : ℝ) φ]
  exact nat_mul_inv_phi_ne_int hd _ heq

theorem fract_nat_mul_inv_two_phi_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    Int.fract ((d : ℝ) * (1 / (2 * φ))) ≠ 0 := by
  intro h0
  set m : ℤ := ⌊(d : ℝ) * (1 / (2 * φ))⌋
  have heq : (d : ℝ) * (1 / (2 * φ)) = (m : ℝ) := by
    have hf := Int.floor_add_fract ((d : ℝ) * (1 / (2 * φ)))
    rw [h0, add_zero] at hf
    exact hf.symm
  have h2 : (d : ℝ) / φ = ((2 * m : ℤ) : ℝ) := by
    push_cast
    have hmul : (d : ℝ) * (1 / (2 * φ)) * 2 = (d : ℝ) / φ := by ring
    linarith
  exact nat_mul_inv_phi_ne_int hd (2 * m) h2

/-! ## Section 2: Words, Slices, Factors, Morphisms, and Fixed Points -/

/-- Bitwise complement of a binary word. -/
def compWord (w : List Bool) : List Bool := w.map (!·)

@[simp] theorem compWord_nil : compWord [] = [] := rfl
@[simp] theorem compWord_cons (b : Bool) (w : List Bool) :
    compWord (b :: w) = (!b) :: compWord w := rfl
@[simp] theorem compWord_append (u v : List Bool) :
    compWord (u ++ v) = compWord u ++ compWord v := List.map_append
@[simp] theorem compWord_length (w : List Bool) :
    (compWord w).length = w.length := List.length_map _
@[simp] theorem compWord_compWord (w : List Bool) :
    compWord (compWord w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]
@[simp] theorem compWord_reverse (w : List Bool) :
    (compWord w).reverse = compWord w.reverse := by
  unfold compWord; rw [List.map_reverse]

theorem compWord_getElem (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (compWord w)[i]'(by simpa using hi) = !(w[i]'hi) := by
  simp [compWord]

/-- Contiguous length-`n` slice of a one-sided infinite word starting at `i`. -/
def sliceOne {α : Type*} (x : ℕ → α) (i n : ℕ) : List α :=
  List.ofFn (fun k : Fin n => x (i + k.val))

/-- Length-`n` prefix of a one-sided infinite word. -/
def prefixOf {α : Type*} (x : ℕ → α) (n : ℕ) : List α := sliceOne x 0 n

@[simp] theorem sliceOne_length {α : Type*} (x : ℕ → α) (i n : ℕ) :
    (sliceOne x i n).length = n := List.length_ofFn

@[simp] theorem prefixOf_length {α : Type*} (x : ℕ → α) (n : ℕ) :
    (prefixOf x n).length = n := sliceOne_length x 0 n

theorem sliceOne_getElem {α : Type*} (x : ℕ → α) (i n k : ℕ) (hk : k < n) :
    (sliceOne x i n)[k]'(by simpa using hk) = x (i + k) := by
  simp [sliceOne]

theorem prefixOf_getElem {α : Type*} (x : ℕ → α) (n k : ℕ) (hk : k < n) :
    (prefixOf x n)[k]'(by simpa using hk) = x k := by
  simpa [prefixOf] using sliceOne_getElem x 0 n k hk

@[simp] theorem sliceOne_zero {α : Type*} (x : ℕ → α) (i : ℕ) :
    sliceOne x i 0 = [] := by
  simp [sliceOne]

@[simp] theorem prefixOf_zero {α : Type*} (x : ℕ → α) :
    prefixOf x 0 = [] := sliceOne_zero x 0

theorem sliceOne_add {α : Type*} (x : ℕ → α) (i m n : ℕ) :
    sliceOne x i (m + n) = sliceOne x i m ++ sliceOne x (i + m) n := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkm_bound : k < m + n := by simpa using hk1
    by_cases hkm : k < m
    · rw [List.getElem_append_left (by simpa using hkm)]
      simp [sliceOne]
    · have hge : m ≤ k := Nat.le_of_not_lt hkm
      rw [List.getElem_append_right (by simpa using hge)]
      simp only [sliceOne_length]
      rw [sliceOne_getElem x i (m + n) k hkm_bound,
          sliceOne_getElem x (i + m) n (k - m) (by omega)]
      congr 1; omega

theorem prefixOf_add {α : Type*} (x : ℕ → α) (m n : ℕ) :
    prefixOf x (m + n) = prefixOf x m ++ sliceOne x m n := by
  simpa [prefixOf] using sliceOne_add x 0 m n

theorem sliceOne_succ {α : Type*} (x : ℕ → α) (i n : ℕ) :
    sliceOne x i (n + 1) = sliceOne x i n ++ [x (i + n)] := by
  rw [sliceOne_add]
  congr 1

theorem prefixOf_succ {α : Type*} (x : ℕ → α) (n : ℕ) :
    prefixOf x (n + 1) = prefixOf x n ++ [x n] := by
  simpa [prefixOf] using sliceOne_succ x 0 n

theorem sliceOne_eq_iff {α : Type*} (x : ℕ → α) (i : ℕ) (w : List α) :
    sliceOne x i w.length = w ↔ ∀ k (hk : k < w.length), x (i + k) = w[k]'hk := by
  constructor
  · intro h k hk
    have h1 := congrArg (fun l => l[k]?) h
    rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem?_eq_getElem hk,
        sliceOne_getElem x i w.length k hk] at h1
    exact Option.some.inj h1
  · intro h
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      rw [sliceOne_getElem x i w.length k hk2]
      exact h k hk2

theorem sliceOne_eq_of_len {α : Type*} (x : ℕ → α) (i n : ℕ) (w : List α)
    (hlen : n = w.length) (h : ∀ k (hk : k < w.length), x (i + k) = w[k]'hk) :
    sliceOne x i n = w := by
  subst hlen
  exact (sliceOne_eq_iff x i w).mpr h

/-- Finite word `w` occurs as a contiguous factor in the one-sided word `x`. -/
def IsFactorOne {α : Type*} (x : ℕ → α) (w : List α) : Prop :=
  ∃ i : ℕ, sliceOne x i w.length = w

/-- Two one-sided words have identical factor sets. -/
def HasSameFactorsOne {α : Type*} (x y : ℕ → α) : Prop :=
  ∀ w : List α, IsFactorOne x w ↔ IsFactorOne y w

/-- Uniform recurrence (bounded return gaps) of a one-sided infinite word. -/
def UniformlyRecurrentOne {α : Type*} (x : ℕ → α) : Prop :=
  ∀ w : List α, IsFactorOne x w → ∃ R : ℕ, ∀ n : ℕ, ∃ k ≤ R, sliceOne x (n + k) w.length = w

/-- Eventual periodicity of a one-sided infinite word. -/
def EventuallyPeriodicOne {α : Type*} (x : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, x (n + p) = x n

/-- Strict periodicity of a one-sided infinite word. -/
def PeriodicOne {α : Type*} (x : ℕ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, x (n + p) = x n

theorem isFactorOne_of_infix {α : Type*} {x : ℕ → α} {u v : List α}
    (huv : u <:+: v) (hv : IsFactorOne x v) : IsFactorOne x u := by
  rcases huv with ⟨pre, suf, rfl⟩
  rcases hv with ⟨i, hi⟩
  refine ⟨i + pre.length, ?_⟩
  rw [sliceOne_eq_iff] at hi ⊢
  intro k hk
  have hk' : pre.length + k < (pre ++ u ++ suf).length := by simp; omega
  have hget := hi (pre.length + k) hk'
  have hidx : (pre ++ u ++ suf)[pre.length + k]'hk' = u[k]'hk := by
    have h1 : (pre ++ u ++ suf)[pre.length + k]'hk' = (pre ++ u)[pre.length + k]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    rw [h1, List.getElem_append_right (by omega)]
    simp
  rw [← hidx, ← hget]
  congr 1; omega

theorem isFactorOne_of_prefix {α : Type*} {x : ℕ → α} {w : List α}
    (hw : prefixOf x w.length = w) : IsFactorOne x w :=
  ⟨0, hw⟩

/-- Apply a morphism letter-by-letter to a finite word. -/
def applyMorph {α β : Type*} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

@[simp] theorem applyMorph_nil {α β : Type*} (f : α → List β) :
    applyMorph f [] = [] := rfl
@[simp] theorem applyMorph_cons {α β : Type*} (f : α → List β) (a : α) (w : List α) :
    applyMorph f (a :: w) = f a ++ applyMorph f w := rfl
@[simp] theorem applyMorph_singleton {α β : Type*} (f : α → List β) (a : α) :
    applyMorph f [a] = f a := by simp [applyMorph]
@[simp] theorem applyMorph_append {α β : Type*} (f : α → List β) (u v : List α) :
    applyMorph f (u ++ v) = applyMorph f u ++ applyMorph f v := List.flatMap_append

theorem applyMorph_length_ge {α β : Type*} (f : α → List β)
    (hf : ∀ a, 0 < (f a).length) (w : List α) :
    w.length ≤ (applyMorph f w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [applyMorph_cons, List.length_append, List.length_cons]
    have := hf a
    omega

theorem applyMorph_prefix_of_prefix {α β : Type*} (f : α → List β) {u v : List α}
    (h : u <+: v) : applyMorph f u <+: applyMorph f v := by
  rcases h with ⟨t, rfl⟩
  exact ⟨applyMorph f t, by rw [applyMorph_append]⟩

theorem applyMorph_infix_of_infix {α β : Type*} (f : α → List β) {u v : List α}
    (h : u <:+: v) : applyMorph f u <:+: applyMorph f v := by
  rcases h with ⟨pre, suf, rfl⟩
  exact ⟨applyMorph f pre, applyMorph f suf, by simp [List.append_assoc]⟩

/-- Iterate an endomorphism `f` `n` times on a finite word. -/
def iterMorph {α : Type*} (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

@[simp] theorem iterMorph_zero {α : Type*} (f : α → List α) (w : List α) :
    iterMorph f 0 w = w := rfl
@[simp] theorem iterMorph_succ {α : Type*} (f : α → List α) (n : ℕ) (w : List α) :
    iterMorph f (n + 1) w = applyMorph f (iterMorph f n w) := rfl
@[simp] theorem iterMorph_append {α : Type*} (f : α → List α) (n : ℕ) (u v : List α) :
    iterMorph f n (u ++ v) = iterMorph f n u ++ iterMorph f n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem iterMorph_comm {α : Type*} (f : α → List α) (n : ℕ) (w : List α) :
    iterMorph f (n + 1) w = iterMorph f n (applyMorph f w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterMorph_succ, ih, iterMorph_succ]

theorem iterMorph_add {α : Type*} (f : α → List α) (m n : ℕ) (w : List α) :
    iterMorph f (m + n) w = iterMorph f m (iterMorph f n w) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

theorem iterMorph_length_ge {α : Type*} (f : α → List α)
    (hf : ∀ a, 0 < (f a).length) (n : ℕ) (w : List α) :
    w.length ≤ (iterMorph f n w).length := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact le_trans ih (applyMorph_length_ge f hf _)

/-- A non-erasing endomorphism prolongable on `a₀`. -/
def Prolongable {α : Type*} (f : α → List α) (a₀ : α) : Prop :=
  (∀ a, 0 < (f a).length) ∧ ∃ tail : List α, tail ≠ [] ∧ f a₀ = a₀ :: tail

theorem iterMorph_prefix_step {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) (n : ℕ) :
    iterMorph f n [a₀] <+: iterMorph f (n + 1) [a₀] := by
  rcases hp with ⟨_, tail, _, hfa⟩
  rw [iterMorph_comm, applyMorph_singleton, hfa]
  change iterMorph f n [a₀] <+: iterMorph f n ([a₀] ++ tail)
  rw [iterMorph_append]
  exact ⟨iterMorph f n tail, rfl⟩

theorem iterMorph_prefix_le {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) {m n : ℕ} (hmn : m ≤ n) :
    iterMorph f m [a₀] <+: iterMorph f n [a₀] := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | @step k _ ih => exact ih.trans (iterMorph_prefix_step hp k)

theorem lt_iterMorph_length {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) (n : ℕ) :
    n < (iterMorph f n [a₀]).length := by
  rcases hp with ⟨hpos, tail, hne, hfa⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterMorph_comm, applyMorph_singleton, hfa]
    change n + 1 < (iterMorph f n ([a₀] ++ tail)).length
    rw [iterMorph_append, List.length_append]
    have htail_pos : 0 < tail.length := List.length_pos_of_ne_nil hne
    have ht : tail.length ≤ (iterMorph f n tail).length := iterMorph_length_ge f hpos n tail
    omega

theorem getElem_eq_of_prefix {α : Type*} {u v : List α} (h : u <+: v)
    (k : ℕ) (hk : k < u.length) :
    v[k]'(lt_of_lt_of_le hk h.length_le) = u[k]'hk := by
  rcases h with ⟨t, rfl⟩
  exact List.getElem_append_left hk

/-- The unique infinite fixed point `f^∞(a₀)` beginning with `a₀` of a morphism `f` prolongable
on `a₀`, obtained by iterating `f` on `a₀`. -/
def fixedPoint {α : Type*} (f : α → List α) (a₀ : α) (hp : Prolongable f a₀) (n : ℕ) : α :=
  (iterMorph f n [a₀])[n]'(lt_iterMorph_length hp n)

theorem fixedPoint_eq_iterMorph_getElem {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) {n k : ℕ} (hk : n < (iterMorph f k [a₀]).length) :
    fixedPoint f a₀ hp n = (iterMorph f k [a₀])[n]'hk := by
  unfold fixedPoint
  rcases le_total n k with hnk | hkn
  · exact (getElem_eq_of_prefix (iterMorph_prefix_le hp hnk) n (lt_iterMorph_length hp n)).symm
  · exact getElem_eq_of_prefix (iterMorph_prefix_le hp hkn) n hk

theorem fixedPoint_zero {α : Type*} {f : α → List α} {a₀ : α} (hp : Prolongable f a₀) :
    fixedPoint f a₀ hp 0 = a₀ := rfl

theorem fixedPoint_prefix_eq {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) (k : ℕ) :
    prefixOf (fixedPoint f a₀ hp) (iterMorph f k [a₀]).length = iterMorph f k [a₀] := by
  rw [prefixOf, sliceOne_eq_iff]
  intro j hj
  simpa using fixedPoint_eq_iterMorph_getElem hp hj

theorem fixedPoint_prefix_isPrefix {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) (n : ℕ) :
    prefixOf (fixedPoint f a₀ hp) n <+: iterMorph f n [a₀] := by
  have hlen : n ≤ (iterMorph f n [a₀]).length := le_of_lt (lt_iterMorph_length hp n)
  have htake : (iterMorph f n [a₀]).take n = prefixOf (fixedPoint f a₀ hp) n := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      have hkn : k < n := by simpa using hk2
      rw [List.getElem_take, prefixOf_getElem _ _ k hkn]
      exact (fixedPoint_eq_iterMorph_getElem hp (lt_of_lt_of_le hkn hlen)).symm
  rw [← htake]
  exact List.take_prefix n _

theorem fixedPoint_applyMorph_prefix_eq {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) (n : ℕ) :
    prefixOf (fixedPoint f a₀ hp) (applyMorph f (prefixOf (fixedPoint f a₀ hp) n)).length =
      applyMorph f (prefixOf (fixedPoint f a₀ hp) n) := by
  have hpre : applyMorph f (prefixOf (fixedPoint f a₀ hp) n) <+: iterMorph f (n + 1) [a₀] := by
    rw [iterMorph_succ]
    exact applyMorph_prefix_of_prefix f (fixedPoint_prefix_isPrefix hp n)
  rw [prefixOf, sliceOne_eq_iff]
  intro k hk
  simp only [Nat.zero_add]
  have hk' : k < (iterMorph f (n + 1) [a₀]).length := lt_of_lt_of_le hk hpre.length_le
  rw [fixedPoint_eq_iterMorph_getElem hp hk']
  exact getElem_eq_of_prefix hpre k hk

/-- Uniqueness of the fixed point of a prolongable morphism `f` starting with `a₀`. -/
theorem fixedPoint_unique {α : Type*} {f : α → List α} {a₀ : α}
    (hp : Prolongable f a₀) (x : ℕ → α) (hx0 : x 0 = a₀)
    (hfix : ∀ n : ℕ, prefixOf x (applyMorph f (prefixOf x n)).length =
      applyMorph f (prefixOf x n)) :
    ∀ n : ℕ, x n = fixedPoint f a₀ hp n := by
  have hiter : ∀ k : ℕ, prefixOf x (iterMorph f k [a₀]).length = iterMorph f k [a₀] := by
    intro k
    induction k with
    | zero =>
      simp only [iterMorph_zero, List.length_singleton, prefixOf, sliceOne]
      simp [hx0]
    | succ k ih =>
      have h1 := hfix (iterMorph f k [a₀]).length
      rw [ih] at h1
      simpa [iterMorph_succ] using h1
  intro n
  have hlt := lt_iterMorph_length hp n
  have h1 := (sliceOne_eq_iff x 0 (iterMorph f n [a₀])).mp (hiter n) n hlt
  simp only [Nat.zero_add] at h1
  rw [fixedPoint_eq_iterMorph_getElem hp hlt]
  exact h1

/-! ## Section 3: The Fibonacci Word `fibWord` and Unconditional Beatty Closed Form -/

/-- The Fibonacci morphism `μ : 0 ↦ 01, 1 ↦ 0` (with `false = 0`, `true = 1`). -/
def fibMorph : Bool → List Bool
  | false => [false, true]
  | true => [false]

theorem fibMorph_prolongable : Prolongable fibMorph false := by
  refine ⟨?_, [true], by decide, rfl⟩
  intro a; cases a <;> decide

/-- The infinite Fibonacci word `f = μ^∞(0)`. -/
def fibWord : ℕ → Bool := fixedPoint fibMorph false fibMorph_prolongable

/-- Complement of the lower mechanical word of slope `1/φ` and intercept `1/φ`: the bit is `1`
iff `⌊(j+2)/φ⌋ = ⌊(j+1)/φ⌋`. -/
noncomputable def mechFib (j : ℕ) : Bool :=
  decide (⌊((j + 2 : ℕ) : ℝ) / φ⌋ = ⌊((j + 1 : ℕ) : ℝ) / φ⌋)

theorem floor_inv_phi_step (k : ℕ) :
    ⌊((k + 2 : ℕ) : ℝ) / φ⌋ = ⌊((k + 1 : ℕ) : ℝ) / φ⌋ ∨
    ⌊((k + 2 : ℕ) : ℝ) / φ⌋ = ⌊((k + 1 : ℕ) : ℝ) / φ⌋ + 1 := by
  set a : ℤ := ⌊((k + 1 : ℕ) : ℝ) / φ⌋
  set b : ℤ := ⌊((k + 2 : ℕ) : ℝ) / φ⌋
  have ha1 : (a : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / φ := Int.floor_le _
  have ha2 : ((k + 1 : ℕ) : ℝ) / φ < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (b : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / φ := Int.floor_le _
  have hb2 : ((k + 2 : ℕ) : ℝ) / φ < (b : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff : ((k + 2 : ℕ) : ℝ) / φ = ((k + 1 : ℕ) : ℝ) / φ + 1 / φ := by
    push_cast; ring
  have hge : a ≤ b := by
    have : (a : ℝ) < (b : ℝ) + 1 := by linarith [inv_phi_pos]
    have hlt : a < b + 1 := by exact_mod_cast this
    omega
  have hle : b ≤ a + 1 := by
    have : (b : ℝ) < (a : ℝ) + 2 := by linarith [inv_phi_lt_one]
    have hlt : b < a + 2 := by exact_mod_cast this
    omega
  omega

theorem floor_nat_mul_phi_eq (k : ℕ) :
    ⌊((k + 1 : ℕ) : ℝ) * φ⌋ = (k + 1 : ℤ) + ⌊((k + 1 : ℕ) : ℝ) / φ⌋ := by
  have h : ((k + 1 : ℕ) : ℝ) * φ = (((k + 1 : ℕ) : ℝ) / φ) + ((k + 1 : ℤ) : ℝ) := by
    have hphi : φ = 1 / φ + 1 := by linarith [inv_phi]
    calc
      ((k + 1 : ℕ) : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * (1 / φ + 1) := by conv_lhs => rw [hphi]
      _ = ((k + 1 : ℕ) : ℝ) / φ + ((k + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [h, Int.floor_add_intCast]
  ring

theorem floor_nat_div_phi_nonneg (k : ℕ) :
    0 ≤ ⌊((k + 1 : ℕ) : ℝ) / φ⌋ := by
  have h := phi_pos
  exact Int.floor_nonneg.mpr (by positivity)

/-- Cumulative length `S(k) = k + ⌊(k + 1) / φ⌋ = ⌊(k + 1) * φ⌋ - 1` of `μ(prefixOf mechFib k)`. -/
noncomputable def fibBeattyStep (k : ℕ) : ℕ :=
  k + Int.toNat ⌊((k + 1 : ℕ) : ℝ) / φ⌋

theorem fibBeattyStep_cast (k : ℕ) :
    ((fibBeattyStep k : ℕ) : ℤ) + 1 = ⌊((k + 1 : ℕ) : ℝ) * φ⌋ := by
  unfold fibBeattyStep
  have hnn := floor_nat_div_phi_nonneg k
  rw [floor_nat_mul_phi_eq]
  have hto : ((Int.toNat ⌊((k + 1 : ℕ) : ℝ) / φ⌋ : ℕ) : ℤ) = ⌊((k + 1 : ℕ) : ℝ) / φ⌋ :=
    Int.toNat_of_nonneg hnn
  have hadd : ((k + Int.toNat ⌊((k + 1 : ℕ) : ℝ) / φ⌋ : ℕ) : ℤ) =
      (k : ℤ) + ((Int.toNat ⌊((k + 1 : ℕ) : ℝ) / φ⌋ : ℕ) : ℤ) := by push_cast; rfl
  rw [hadd, hto]
  ring

theorem floor_one_div_phi : ⌊((1 : ℕ) : ℝ) / φ⌋ = 0 := by
  rw [Int.floor_eq_iff]
  have h1 : ((1 : ℕ) : ℝ) / φ = 1 / φ := by simp
  rw [h1]
  simp only [Int.cast_zero, zero_add]
  exact ⟨le_of_lt inv_phi_pos, inv_phi_lt_one⟩

theorem fibBeattyStep_zero : fibBeattyStep 0 = 0 := by
  unfold fibBeattyStep
  change 0 + Int.toNat ⌊((1 : ℕ) : ℝ) / φ⌋ = 0
  rw [floor_one_div_phi]
  rfl

theorem fibBeattyStep_succ (k : ℕ) :
    fibBeattyStep (k + 1) = fibBeattyStep k + (fibMorph (mechFib k)).length := by
  have hnn1 := floor_nat_div_phi_nonneg k
  have hnn2 := floor_nat_div_phi_nonneg (k + 1)
  unfold fibBeattyStep mechFib
  have heq_cast : k + 1 + 1 = k + 2 := by omega
  rcases floor_inv_phi_step k with hEq | hInc
  · have h1 : Int.toNat ⌊((k + 1 + 1 : ℕ) : ℝ) / φ⌋ = Int.toNat ⌊((k + 1 : ℕ) : ℝ) / φ⌋ := by
      rw [heq_cast, hEq]
    simp only [hEq, decide_true, fibMorph, List.length_singleton]
    omega
  · have hne : ⌊((k + 2 : ℕ) : ℝ) / φ⌋ ≠ ⌊((k + 1 : ℕ) : ℝ) / φ⌋ := by omega
    have h1 : Int.toNat ⌊((k + 1 + 1 : ℕ) : ℝ) / φ⌋ = Int.toNat ⌊((k + 1 : ℕ) : ℝ) / φ⌋ + 1 := by
      rw [heq_cast]
      omega
    have hlen2 : (fibMorph false).length = 2 := rfl
    simp only [hne, decide_false, hlen2]
    omega

theorem floor_at_fibBeattyStep (k : ℕ) :
    ⌊(((fibBeattyStep k) + 1 : ℕ) : ℝ) / φ⌋ = (k : ℤ) ∧
    ⌊(((fibBeattyStep k) + 2 : ℕ) : ℝ) / φ⌋ = (k : ℤ) + 1 := by
  set n := fibBeattyStep k
  have hn : ((n + 1 : ℕ) : ℤ) = ⌊((k + 1 : ℕ) : ℝ) * φ⌋ := by
    have := fibBeattyStep_cast k
    exact_mod_cast this
  have hn_lt : ((n + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) * φ := by
    have hle : (((n + 1 : ℕ) : ℤ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * φ := by
      rw [hn]; exact Int.floor_le _
    have hne : ((k + 1 : ℕ) : ℝ) * φ ≠ (((n + 1 : ℕ) : ℤ) : ℝ) :=
      nat_mul_phi_ne_int (by omega) _
    exact lt_of_le_of_ne (by exact_mod_cast hle) (by exact_mod_cast hne.symm)
  have hn_gt : ((k + 1 : ℕ) : ℝ) * φ - 1 < ((n + 1 : ℕ) : ℝ) := by
    have h := Int.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * φ)
    rw [← hn] at h
    have h' : ((k + 1 : ℕ) : ℝ) * φ < ((n + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith
  have hphi := phi_pos
  have h1_lt : ((n + 1 : ℕ) : ℝ) / φ < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hphi]
    have : ((k + 1 : ℕ) : ℝ) * φ = ((k : ℝ) + 1) * φ := by push_cast; ring
    linarith
  have h1_gt : (k : ℝ) + 1 - 1 / φ < ((n + 1 : ℕ) : ℝ) / φ := by
    rw [lt_div_iff₀ hphi]
    have hmul : ((k : ℝ) + 1 - 1 / φ) * φ = ((k + 1 : ℕ) : ℝ) * φ - 1 := by
      have : (1 / φ) * φ = 1 := one_div_mul_cancel (ne_of_gt hphi)
      push_cast; linarith
    linarith
  have hfl1 : ⌊((n + 1 : ℕ) : ℝ) / φ⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    rw [Int.cast_natCast]
    exact ⟨by linarith [inv_phi_lt_one], h1_lt⟩
  have h2_eq : ((n + 2 : ℕ) : ℝ) / φ = ((n + 1 : ℕ) : ℝ) / φ + 1 / φ := by
    push_cast; ring
  have hfl2 : ⌊((n + 2 : ℕ) : ℝ) / φ⌋ = (k : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact ⟨by linarith [h1_gt, h2_eq], by linarith [h1_lt, h2_eq, inv_phi_lt_one]⟩
  exact ⟨hfl1, hfl2⟩

theorem mechFib_at_fibBeattyStep (k : ℕ) :
    sliceOne mechFib (fibBeattyStep k) (fibMorph (mechFib k)).length = fibMorph (mechFib k) := by
  rcases floor_at_fibBeattyStep k with ⟨hfl1, hfl2⟩
  have hm0 : mechFib (fibBeattyStep k) = false := by
    unfold mechFib
    rw [hfl1, hfl2]
    have : (k : ℤ) + 1 ≠ (k : ℤ) := by omega
    simp [this]
  cases hmk : mechFib k
  · have hstep := fibBeattyStep_succ k
    rw [hmk] at hstep
    simp only [fibMorph, List.length_cons, List.length_nil] at hstep ⊢
    have hfl3_lt : (((fibBeattyStep k) + 3 : ℕ) : ℝ) / φ < (k : ℝ) + 2 := by
      have h3eq : fibBeattyStep k + 3 = fibBeattyStep (k + 1) + 1 := by omega
      rw [h3eq]
      have hcast := fibBeattyStep_cast (k + 1)
      have hle : (((fibBeattyStep (k + 1) + 1 : ℕ) : ℤ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * φ := by
        have h' : ((fibBeattyStep (k + 1) + 1 : ℕ) : ℤ) = ⌊((k + 2 : ℕ) : ℝ) * φ⌋ := by
          exact_mod_cast hcast
        rw [h']; exact Int.floor_le _
      have hne : ((k + 2 : ℕ) : ℝ) * φ ≠ (((fibBeattyStep (k + 1) + 1 : ℕ) : ℤ) : ℝ) :=
        nat_mul_phi_ne_int (by omega) _
      have hlt : ((fibBeattyStep (k + 1) + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) * φ :=
        lt_of_le_of_ne (by exact_mod_cast hle) (by exact_mod_cast hne.symm)
      rw [div_lt_iff₀ phi_pos]
      have : ((k + 2 : ℕ) : ℝ) * φ = ((k : ℝ) + 2) * φ := by push_cast; ring
      linarith
    have hfl3_ge : (k : ℝ) + 1 ≤ (((fibBeattyStep k) + 3 : ℕ) : ℝ) / φ := by
      have hle' : (((k : ℤ) + 1 : ℤ) : ℝ) ≤ (((fibBeattyStep k) + 2 : ℕ) : ℝ) / φ := by
        rw [← hfl2]; exact Int.floor_le _
      have hstep' : (((fibBeattyStep k) + 3 : ℕ) : ℝ) / φ =
          (((fibBeattyStep k) + 2 : ℕ) : ℝ) / φ + 1 / φ := by push_cast; ring
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hle'
      linarith [inv_phi_pos]
    have hfl3 : ⌊(((fibBeattyStep k) + 3 : ℕ) : ℝ) / φ⌋ = (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff, Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact ⟨hfl3_ge, by linarith⟩
    have hm1 : mechFib (fibBeattyStep k + 1) = true := by
      unfold mechFib
      have heq1 : fibBeattyStep k + 1 + 2 = fibBeattyStep k + 3 := by omega
      have heq2 : fibBeattyStep k + 1 + 1 = fibBeattyStep k + 2 := by omega
      rw [heq1, heq2, hfl3, hfl2]
      simp
    apply sliceOne_eq_of_len _ _ _ _ (by decide)
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj' with rfl | rfl
    · simpa using hm0
    · simpa using hm1
  · simp only [fibMorph]
    apply sliceOne_eq_of_len _ _ _ _ rfl
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simpa using hm0

theorem mechFib_prefix_applyMorph (k : ℕ) :
    prefixOf mechFib (fibBeattyStep k) = applyMorph fibMorph (prefixOf mechFib k) := by
  induction k with
  | zero => simp [fibBeattyStep_zero]
  | succ k ih =>
    rw [fibBeattyStep_succ, prefixOf_add, ih, prefixOf_succ,
        applyMorph_append, applyMorph_singleton, mechFib_at_fibBeattyStep]

/-- The Fibonacci word equals the complement of the lower mechanical word of slope `1 / φ` and
intercept `1 / φ`. -/
theorem fibWord_eq_mechFib (j : ℕ) : fibWord j = mechFib j := by
  symm
  apply fixedPoint_unique fibMorph_prolongable mechFib
  · have h := floor_at_fibBeattyStep 0
    rw [fibBeattyStep_zero] at h
    unfold mechFib
    rw [h.1, h.2]
    decide
  · intro n
    have h := mechFib_prefix_applyMorph n
    have hlen : (applyMorph fibMorph (prefixOf mechFib n)).length = fibBeattyStep n := by
      rw [← h, prefixOf_length]
    rw [hlen, h]

/-- Unconditional Sturmian difference identity:
`1 - fibWord[j] = ⌊(j + 2) / φ⌋ - ⌊(j + 1) / φ⌋`. -/
theorem fibWord_one_sub_toNat (j : ℕ) :
    (1 : ℤ) - ((fibWord j).toNat : ℤ) =
      ⌊((j + 2 : ℕ) : ℝ) / φ⌋ - ⌊((j + 1 : ℕ) : ℝ) / φ⌋ := by
  rw [fibWord_eq_mechFib]
  unfold mechFib
  rcases floor_inv_phi_step j with hEq | hInc
  · rw [hEq]
    simp
  · have hne : ⌊((j + 2 : ℕ) : ℝ) / φ⌋ ≠ ⌊((j + 1 : ℕ) : ℝ) / φ⌋ := by omega
    rw [decide_eq_false hne, hInc]
    simp

/-- Unconditional classical Beatty formula for the Fibonacci word:
`fibWord[j] = 2 + ⌊(j + 1) * φ⌋ - ⌊(j + 2) * φ⌋`. -/
theorem fibWord_beatty_phi (j : ℕ) :
    ((fibWord j).toNat : ℤ) =
      2 + ⌊((j + 1 : ℕ) : ℝ) * φ⌋ - ⌊((j + 2 : ℕ) : ℝ) * φ⌋ := by
  have h1 := fibWord_one_sub_toNat j
  have h2 := floor_nat_mul_phi_eq j
  have h3 := floor_nat_mul_phi_eq (j + 1)
  have hcast : j + 1 + 1 = j + 2 := by omega
  rw [hcast] at h3
  omega

/-! ## Section 4: The Rote–Fibonacci Word `roteFib`, Corollary 36, and Description 0 -/

/-- The Rote–Fibonacci word `r`: `r[n] = (1 + ⌊(n + 2) / φ⌋) mod 2`
(represented in `Bool` as `decide (⌊(n + 2) / φ⌋ % 2 = 0)`). -/
noncomputable def roteFib (n : ℕ) : Bool :=
  decide (⌊((n + 2 : ℕ) : ℝ) / φ⌋ % 2 = 0)

/-- Equality-difference transform `E(x)[j] = [x[j] = x[j + 1]]`. -/
def eqDiff (x : ℕ → Bool) (j : ℕ) : Bool := (x j == x (j + 1))

theorem roteFib_zero : roteFib 0 = false := by
  unfold roteFib
  have h := (floor_at_fibBeattyStep 0).2
  rw [fibBeattyStep_zero] at h
  rw [h]
  decide

/-- Du–Mousavi–Schaeffer–Shallit Corollary 36 (proved unconditionally):
`E(r)[j] = f[j + 1]`. -/
theorem roteFib_eqDiff_eq_fibWord_succ (j : ℕ) :
    eqDiff roteFib j = fibWord (j + 1) := by
  rw [fibWord_eq_mechFib]
  unfold eqDiff roteFib mechFib
  have hstep := floor_inv_phi_step (j + 1)
  have h1 : j + 1 + 2 = j + 3 := by omega
  have h2 : j + 1 + 1 = j + 2 := by omega
  rw [h1, h2] at hstep ⊢
  rcases hstep with hEq | hInc
  · rw [hEq]
    simp
  · have hne : ⌊((j + 3 : ℕ) : ℝ) / φ⌋ ≠ ⌊((j + 2 : ℕ) : ℝ) / φ⌋ := by omega
    rw [hInc]
    have hpar : ⌊((j + 2 : ℕ) : ℝ) / φ⌋ % 2 = 0 ∨ ⌊((j + 2 : ℕ) : ℝ) / φ⌋ % 2 = 1 := by omega
    rcases hpar with h0 | h1'
    · have hodd : (⌊((j + 2 : ℕ) : ℝ) / φ⌋ + 1) % 2 = 1 := by omega
      rw [h0, hodd]
      simp
    · have hev : (⌊((j + 2 : ℕ) : ℝ) / φ⌋ + 1) % 2 = 0 := by omega
      rw [h1', hev]
      simp

/-- Run-block identity for Du–Mousavi–Schaeffer–Shallit Theorem 35 Description 0. -/
theorem roteFib_run_block (k : ℕ) :
    sliceOne roteFib (fibBeattyStep k) (2 - (fibWord k).toNat) =
      List.replicate (2 - (fibWord k).toNat) (decide (k % 2 = 1)) := by
  have hfl2 := (floor_at_fibBeattyStep k).2
  have hbit0 : roteFib (fibBeattyStep k) = decide (k % 2 = 1) := by
    unfold roteFib
    rw [hfl2]
    have : ((k : ℤ) + 1) % 2 = 0 ↔ k % 2 = 1 := by omega
    simp [this]
  cases hfk : fibWord k
  · have hmk : mechFib k = false := by rwa [← fibWord_eq_mechFib]
    have hslice := mechFib_at_fibBeattyStep k
    rw [hmk] at hslice
    have hm1 : mechFib (fibBeattyStep k + 1) = true := by
      have := (sliceOne_eq_iff mechFib (fibBeattyStep k) [false, true]).mp hslice 1 (by decide)
      simpa using this
    have hf1 : fibWord (fibBeattyStep k + 1) = true := by rwa [fibWord_eq_mechFib]
    have heq : roteFib (fibBeattyStep k) = roteFib (fibBeattyStep k + 1) := by
      have h := roteFib_eqDiff_eq_fibWord_succ (fibBeattyStep k)
      rw [hf1] at h
      exact beq_iff_eq.mp h
    simp only [Bool.toNat_false, Nat.sub_zero, List.replicate_succ, List.replicate_zero]
    apply sliceOne_eq_of_len _ _ _ _ (by simp)
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj' with rfl | rfl
    · simpa using hbit0
    · simpa [← heq] using hbit0
  · simp only [Bool.toNat_true, Nat.reduceSub, List.replicate_one]
    apply sliceOne_eq_of_len _ _ _ _ (by simp)
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simpa using hbit0

/-- Du–Mousavi–Schaeffer–Shallit Theorem 35 Description 0 (proved unconditionally). -/
theorem roteFib_run_description (k : ℕ) :
    (List.range k).flatMap (fun i => List.replicate (2 - (fibWord i).toNat) (decide (i % 2 = 1))) =
      prefixOf roteFib (fibBeattyStep k) := by
  induction k with
  | zero => simp [fibBeattyStep_zero]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    have hlen : (fibMorph (mechFib k)).length = 2 - (fibWord k).toNat := by
      rw [fibWord_eq_mechFib]
      cases mechFib k <;> rfl
    rw [fibBeattyStep_succ, hlen, prefixOf_add, roteFib_run_block]

/-! ## Section 5: Unconditional the `g_rf(b_5)` identity — `g_rf(b_5) = 0 · comp(r)` -/

/-- Badkobeh–Ochem's 5-letter morphism `f_5 : 0↦01, 1↦23, 2↦4, 3↦21, 4↦0`. -/
def f5 : Fin 5 → List (Fin 5)
  | ⟨0, _⟩ => [0, 1]
  | ⟨1, _⟩ => [2, 3]
  | ⟨2, _⟩ => [4]
  | ⟨3, _⟩ => [2, 1]
  | ⟨4, _⟩ => [0]

theorem f5_prolongable : Prolongable f5 0 := by
  refine ⟨?_, [1], by decide, rfl⟩
  intro a
  fin_cases a <;> decide

/-- Badkobeh–Ochem's infinite 5-letter fixed point `b_5 = f_5^∞(0)`. -/
def b5 : ℕ → Fin 5 := fixedPoint f5 0 f5_prolongable

/-- Badkobeh–Ochem's erasing binary morphism `g_rf : 0↦01, 1↦10, 2↦ε, 3↦11, 4↦00`. -/
def gRf : Fin 5 → List Bool
  | ⟨0, _⟩ => [false, true]
  | ⟨1, _⟩ => [true, false]
  | ⟨2, _⟩ => []
  | ⟨3, _⟩ => [true, true]
  | ⟨4, _⟩ => [false, false]

/-- Step 1 of the `g_rf(b_5)` identity: the nine valid 2-factors of `b_5`. -/
def valid2B5 (a b : Fin 5) : Bool :=
  match a.val, b.val with
  | 0, 1 | 0, 4 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 0 | 3, 4 | 4, 2 => true
  | _, _ => false

/-- Consecutive pairs of a word. -/
def adjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)

/-- The first letter of `f_5(b)`. -/
def f5First (b : Fin 5) : Fin 5 :=
  match b.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 2
  | _ => 0

theorem f5_head_eq (b : Fin 5) :
    ∃ t : List (Fin 5), f5 b = f5First b :: t := by
  fin_cases b <;> exact ⟨_, rfl⟩

/-- The pairs `F(ab)` of `f_5(a) · f_5(b)[0]`. -/
def f5Pairs (a b : Fin 5) : List (Fin 5 × Fin 5) :=
  adjPairs (f5 a ++ [f5First b])

theorem valid2B5_single_closed :
    ∀ a : Fin 5, (adjPairs (f5 a)).all (fun p => valid2B5 p.1 p.2) = true := by
  decide

theorem valid2B5_step_closed :
    ∀ a b : Fin 5, valid2B5 a b = true →
      (f5Pairs a b).all (fun p => valid2B5 p.1 p.2) = true := by
  decide

theorem adjPairs_append_cons {α : Type*} (u : List α) (x : α) (v : List α) :
    adjPairs (u ++ x :: v) = adjPairs (u ++ [x]) ++ adjPairs (x :: v) := by
  induction u with
  | nil => simp [adjPairs]
  | cons a u ih =>
    cases u with
    | nil => simp [adjPairs]
    | cons b u' =>
      simp only [List.cons_append, adjPairs]
      exact congrArg ((a, b) :: ·) ih

theorem applyMorph_f5_preserves_valid2 (w : List (Fin 5))
    (hw : (adjPairs w).all (fun p => valid2B5 p.1 p.2) = true) :
    (adjPairs (applyMorph f5 w)).all (fun p => valid2B5 p.1 p.2) = true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => simpa [applyMorph] using valid2B5_single_closed a
    | cons b w' =>
      simp only [adjPairs, List.all_cons, Bool.and_eq_true] at hw
      rcases f5_head_eq b with ⟨tb, htb⟩
      have heq : applyMorph f5 (a :: b :: w') =
          f5 a ++ f5First b :: (tb ++ applyMorph f5 w') := by
        simp [applyMorph_cons, htb]
      rw [heq, adjPairs_append_cons, List.all_append, Bool.and_eq_true]
      refine ⟨valid2B5_step_closed a b hw.1, ?_⟩
      have hrest : f5First b :: (tb ++ applyMorph f5 w') = applyMorph f5 (b :: w') := by
        simp [applyMorph_cons, htb]
      rw [hrest]
      exact ih hw.2

theorem iterMorph_f5_valid2 (k : ℕ) :
    (adjPairs (iterMorph f5 k [0])).all (fun p => valid2B5 p.1 p.2) = true := by
  induction k with
  | zero => rfl
  | succ k ih => exact applyMorph_f5_preserves_valid2 _ ih

theorem adjPairs_getElem_mem {α : Type*} (w : List α) (n : ℕ) (hn : n + 1 < w.length) :
    (w[n]'(by omega), w[n + 1]'hn) ∈ adjPairs w := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
    cases w with
    | nil => simp at hn
    | cons b w' =>
      cases n with
      | zero => simp [adjPairs]
      | succ n' =>
        simp only [adjPairs, List.mem_cons]
        exact Or.inr (ih n' (by simpa using hn))

/-- Step 1 of the `g_rf(b_5)` identity: every consecutive 2-factor of `b_5` is one of the 9 pairs in `valid2B5`. -/
theorem b5_valid2 (n : ℕ) : valid2B5 (b5 n) (b5 (n + 1)) = true := by
  have hlt := lt_iterMorph_length f5_prolongable (n + 1)
  have hmem := adjPairs_getElem_mem (iterMorph f5 (n + 1) [0]) n hlt
  have hall := List.all_eq_true.mp (iterMorph_f5_valid2 (n + 1)) _ hmem
  have h0 := fixedPoint_eq_iterMorph_getElem f5_prolongable (n := n) (k := n + 1) (by omega)
  have h1 := fixedPoint_eq_iterMorph_getElem f5_prolongable (n := n + 1) (k := n + 1) hlt
  unfold b5
  rwa [h0, h1]

theorem b5_after_two {n : ℕ} (h : b5 n = 2) : b5 (n + 1) = 1 ∨ b5 (n + 1) = 3 := by
  have hv := b5_valid2 n
  rw [h] at hv
  generalize b5 (n + 1) = b at hv
  fin_cases b <;> simp [valid2B5] at hv ⊢

theorem b5_zero : b5 0 = 0 := fixedPoint_zero f5_prolongable

theorem b5_one : b5 1 = 1 :=
  fixedPoint_eq_iterMorph_getElem f5_prolongable (n := 1) (k := 1) (by decide)

/-- Length of `g_rf(b_5[0..n-1])`. -/
def gRfLen (n : ℕ) : ℕ := (applyMorph gRf (prefixOf b5 n)).length

theorem gRfLen_zero : gRfLen 0 = 0 := rfl

theorem gRfLen_succ (n : ℕ) : gRfLen (n + 1) = gRfLen n + (gRf (b5 n)).length := by
  unfold gRfLen
  rw [prefixOf_succ, applyMorph_append, applyMorph_singleton, List.length_append]

theorem gRf_length_cases (a : Fin 5) :
    (a = 2 ∧ (gRf a).length = 0) ∨ (a ≠ 2 ∧ (gRf a).length = 2) := by
  fin_cases a <;> decide

theorem gRfLen_ge_pair (k : ℕ) : 2 * k + 2 ≤ gRfLen (2 * k + 1) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by omega, gRfLen_succ, gRfLen_zero, b5_zero]
    decide
  | succ k ih =>
    have hstep : gRfLen (2 * (k + 1) + 1) =
        gRfLen (2 * k + 1) + (gRf (b5 (2 * k + 1))).length + (gRf (b5 (2 * k + 2))).length := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [h1, gRfLen_succ, gRfLen_succ]
    rw [hstep]
    rcases gRf_length_cases (b5 (2 * k + 1)) with ⟨h2, hlen1⟩ | ⟨_, hlen1⟩
    · rcases b5_after_two h2 with h1 | h3
      · rw [h1]; simp [gRf]; omega
      · rw [h3]; simp [gRf]; omega
    · omega

theorem gRfLen_ge (n : ℕ) : n ≤ gRfLen n := by
  cases n with
  | zero => exact le_refl 0
  | succ m =>
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m + 1 = 2 * k + 1 := by omega
      rw [hm]
      have := gRfLen_ge_pair k
      omega
    · have hm : m + 1 = (2 * k + 1) + 1 := by omega
      rw [hm, gRfLen_succ]
      have := gRfLen_ge_pair k
      omega

/-- The infinite binary word `w = g_rf(b_5)`. -/
def wGrf (n : ℕ) : Bool :=
  (applyMorph gRf (prefixOf b5 (n + 1)))[n]'(by
    have := gRfLen_ge (n + 1)
    unfold gRfLen at this
    omega)

theorem gRfLen_mono {m n : ℕ} (h : m ≤ n) : gRfLen m ≤ gRfLen n := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih => rw [gRfLen_succ]; omega

theorem applyMorph_gRf_prefix_le {m n : ℕ} (h : m ≤ n) :
    applyMorph gRf (prefixOf b5 m) <+: applyMorph gRf (prefixOf b5 n) := by
  apply applyMorph_prefix_of_prefix
  refine ⟨sliceOne b5 m (n - m), ?_⟩
  have h1 := prefixOf_add b5 m (n - m)
  rw [Nat.add_sub_of_le h] at h1
  exact h1.symm

theorem wGrf_eq_applyMorph_getElem {n k : ℕ} (hk : n < gRfLen k) :
    wGrf n = (applyMorph gRf (prefixOf b5 k))[n]'hk := by
  unfold wGrf
  rcases le_total (n + 1) k with hle | hge
  · exact (getElem_eq_of_prefix (applyMorph_gRf_prefix_le hle) n _).symm
  · exact getElem_eq_of_prefix (applyMorph_gRf_prefix_le hge) n hk

theorem wGrf_prefix_gRf (k : ℕ) :
    prefixOf wGrf (gRfLen k) = applyMorph gRf (prefixOf b5 k) := by
  apply sliceOne_eq_of_len _ _ _ _ rfl
  intro j hj
  simpa using wGrf_eq_applyMorph_getElem hj

theorem wGrf_at_gRfLen (k : ℕ) :
    sliceOne wGrf (gRfLen k) (gRf (b5 k)).length = gRf (b5 k) := by
  have h1 := wGrf_prefix_gRf (k + 1)
  rw [gRfLen_succ, prefixOf_add, wGrf_prefix_gRf,
      prefixOf_succ, applyMorph_append, applyMorph_singleton] at h1
  exact List.append_cancel_left h1

/-- Expected first bit of the next nonempty `g_rf` image starting at letter `a`. -/
def gRfNextBit (a : Fin 5) : Bool :=
  match a.val with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => true
  | _ => false

/-- Next bit of `wGrf` immediately after `g_rf(b_5[0..k-1])`. -/
theorem wGrf_next_bit (k : ℕ) :
    wGrf (gRfLen k) = gRfNextBit (b5 k) := by
  rcases gRf_length_cases (b5 k) with ⟨h2, _⟩ | ⟨hne, hlen⟩
  · have hstep : gRfLen (k + 1) = gRfLen k := by
      rw [gRfLen_succ, h2]; rfl
    rcases b5_after_two h2 with h1 | h3
    · have hsl := wGrf_at_gRfLen (k + 1)
      rw [hstep, h1] at hsl
      have := (sliceOne_eq_iff wGrf (gRfLen k) [true, false]).mp hsl 0 (by decide)
      simpa [h2, gRfNextBit] using this
    · have hsl := wGrf_at_gRfLen (k + 1)
      rw [hstep, h3] at hsl
      have := (sliceOne_eq_iff wGrf (gRfLen k) [true, true]).mp hsl 0 (by decide)
      simpa [h2, gRfNextBit] using this
  · have hsl := wGrf_at_gRfLen k
    have h0 := (sliceOne_eq_iff wGrf (gRfLen k) (gRf (b5 k))).mp hsl 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0]
    have hcheck : ∀ (a : Fin 5) (ha : a ≠ 2) (hl : 0 < (gRf a).length),
        (gRf a)[0]'hl = gRfNextBit a := by
      intro a ha hl
      fin_cases a <;> first | exact absurd rfl ha | rfl
    exact hcheck (b5 k) hne (by omega)

/-- Step 2 of the `g_rf(b_5)` identity: sliding 2-block morphism `κ` for `E(g_rf(b_5))`. -/
def kappa (a b : Fin 5) : List Bool :=
  match a.val, b.val with
  | 0, 1 => [false, true]
  | 0, 4 => [false, false]
  | 1, 0 => [false, true]
  | 1, 2 => [false, false]
  | 3, 0 => [true, false]
  | 3, 4 => [true, false]
  | 4, 2 => [true, false]
  | _, _ => []

/-- Prefix `K(b_5[0..n])` concatenating `κ(b_5[i], b_5[i+1])` for `i < n`. -/
def KPrefix (n : ℕ) : List Bool :=
  (List.range n).flatMap (fun i => kappa (b5 i) (b5 (i + 1)))

theorem kappa_length_eq_gRf (a b : Fin 5) (h : valid2B5 a b = true) :
    (kappa a b).length = (gRf a).length := by
  revert a b h; decide

theorem kappa_eq_pair_bits (a b : Fin 5) (hv : valid2B5 a b = true) (ha : a ≠ 2)
    (hl : (gRf a).length = 2) :
    kappa a b = [((gRf a)[0]'(by omega) == (gRf a)[1]'(by omega)),
                 ((gRf a)[1]'(by omega) == gRfNextBit b)] := by
  revert a b hv ha hl
  decide

theorem KPrefix_block (i : ℕ) :
    sliceOne (eqDiff wGrf) (gRfLen i) (gRf (b5 i)).length = kappa (b5 i) (b5 (i + 1)) := by
  have hv := b5_valid2 i
  have hsl := wGrf_at_gRfLen i
  have hnxt := wGrf_next_bit (i + 1)
  have hstep := gRfLen_succ i
  rcases gRf_length_cases (b5 i) with ⟨h2, hlen0⟩ | ⟨hne, hlen2⟩
  · rw [hlen0, sliceOne_zero, h2]
    generalize b5 (i + 1) = b at hv ⊢
    fin_cases b <;> simp [valid2B5, kappa] at hv ⊢
  · have h0 : wGrf (gRfLen i) = (gRf (b5 i))[0]'(by omega) := by
      have := (sliceOne_eq_iff wGrf (gRfLen i) (gRf (b5 i))).mp hsl 0 (by omega)
      simpa using this
    have h1 : wGrf (gRfLen i + 1) = (gRf (b5 i))[1]'(by omega) := by
      have := (sliceOne_eq_iff wGrf (gRfLen i) (gRf (b5 i))).mp hsl 1 (by omega)
      simpa using this
    have h2' : wGrf (gRfLen i + 2) = gRfNextBit (b5 (i + 1)) := by
      have heq : gRfLen i + 2 = gRfLen (i + 1) := by omega
      rw [heq, hnxt]
    rw [kappa_eq_pair_bits (b5 i) (b5 (i + 1)) hv hne hlen2]
    apply sliceOne_eq_of_len _ _ _ _ (by simp [hlen2])
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj' with rfl | rfl
    · simp [eqDiff, h0, h1]
    · simp [eqDiff, Nat.add_assoc, h1, h2']

/-- Step 2 of the `g_rf(b_5)` identity: `K(b_5)` equals `E(g_rf(b_5))` prefix by prefix. -/
theorem KPrefix_eq_eqDiff_wGrf (n : ℕ) :
    KPrefix n = prefixOf (eqDiff wGrf) (gRfLen n) := by
  induction n with
  | zero => simp [KPrefix, gRfLen_zero]
  | succ n ih =>
    unfold KPrefix
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    change KPrefix n ++ kappa (b5 n) (b5 (n + 1)) = prefixOf (eqDiff wGrf) (gRfLen (n + 1))
    rw [ih, gRfLen_succ, prefixOf_add, KPrefix_block]

/-- Step 3 of the `g_rf(b_5)` identity: delay buffers `uPos` and `uNeg` (avoiding free groups: `u_a = uNeg(a)⁻¹ uPos(a)`). -/
def uPos : Fin 5 → List Bool
  | ⟨1, _⟩ => [false]
  | ⟨3, _⟩ => [false]
  | _ => []

def uNeg : Fin 5 → List Bool
  | ⟨2, _⟩ => [true]
  | _ => []

/-- `K(F(ab))`, the `κ`-image of the 2-factors of `f_5(a) · f_5(b)[0]`. -/
def KF (a b : Fin 5) : List Bool :=
  (f5Pairs a b).flatMap (fun p => kappa p.1 p.2)

/-- All nine delay relations of the `g_rf(b_5)` identity Step 3, verified purely in `List Bool`. -/
theorem delay_relation (a b : Fin 5) (h : valid2B5 a b = true) :
    uPos a ++ KF a b ++ uNeg b = uNeg a ++ applyMorph fibMorph (kappa a b) ++ uPos b := by
  revert a b h; decide

/-- Start position of the block `f_5(b_5[n])` in `b_5 = f_5(b_5)`, immediately after the image of
the first `n` letters. -/
def f5BlockStart (n : ℕ) : ℕ := (applyMorph f5 (prefixOf b5 n)).length

theorem f5BlockStart_zero : f5BlockStart 0 = 0 := rfl

theorem f5BlockStart_succ (n : ℕ) :
    f5BlockStart (n + 1) = f5BlockStart n + (f5 (b5 n)).length := by
  unfold f5BlockStart
  rw [prefixOf_succ, applyMorph_append, applyMorph_singleton, List.length_append]

theorem b5_prefix_f5BlockStart (n : ℕ) :
    prefixOf b5 (f5BlockStart n) = applyMorph f5 (prefixOf b5 n) :=
  fixedPoint_applyMorph_prefix_eq f5_prolongable n

theorem b5_at_f5BlockStart (n : ℕ) :
    sliceOne b5 (f5BlockStart n) (f5 (b5 n)).length = f5 (b5 n) := by
  have h1 := b5_prefix_f5BlockStart (n + 1)
  rw [f5BlockStart_succ, prefixOf_add, b5_prefix_f5BlockStart,
      prefixOf_succ, applyMorph_append, applyMorph_singleton] at h1
  exact List.append_cancel_left h1

theorem b5_at_f5BlockStart_head (n : ℕ) :
    b5 (f5BlockStart n) = f5First (b5 n) := by
  have h := b5_at_f5BlockStart n
  rcases f5_head_eq (b5 n) with ⟨t, ht⟩
  have h0 := (sliceOne_eq_iff b5 (f5BlockStart n) (f5 (b5 n))).mp h 0 (by rw [ht]; simp)
  simp only [Nat.add_zero] at h0
  rw [h0]
  simp [ht]

theorem KPrefix_f5BlockStart_step (n : ℕ) :
    KPrefix (f5BlockStart (n + 1)) = KPrefix (f5BlockStart n) ++ KF (b5 n) (b5 (n + 1)) := by
  unfold KPrefix KF f5Pairs
  have hstep := f5BlockStart_succ n
  rw [hstep, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  have hslice := b5_at_f5BlockStart n
  have hhead := b5_at_f5BlockStart_head (n + 1)
  rw [hstep] at hhead
  have hlen : (f5 (b5 n)).length = 1 ∨ (f5 (b5 n)).length = 2 := by
    generalize b5 n = a
    fin_cases a <;> decide
  rcases hlen with h1 | h2
  · have ha : f5 (b5 n) = [b5 (f5BlockStart n)] := by
      have h0 := (sliceOne_eq_iff b5 (f5BlockStart n) (f5 (b5 n))).mp hslice 0 (by omega)
      cases hfa : f5 (b5 n) with
      | nil => rw [hfa] at h1; simp at h1
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [Nat.add_zero] at h0
          rw [h0]; simp [hfa]
        | cons _ _ => rw [hfa] at h1; simp at h1
    rw [h1] at hhead
    rw [h1, ha, List.range_one]
    simp [adjPairs, hhead]
  · have h0 := (sliceOne_eq_iff b5 (f5BlockStart n) (f5 (b5 n))).mp hslice 0 (by omega)
    have h1' := (sliceOne_eq_iff b5 (f5BlockStart n) (f5 (b5 n))).mp hslice 1 (by omega)
    have ha : f5 (b5 n) = [b5 (f5BlockStart n), b5 (f5BlockStart n + 1)] := by
      cases hfa : f5 (b5 n) with
      | nil => rw [hfa] at h2; simp at h2
      | cons x xs =>
        cases xs with
        | nil => rw [hfa] at h2; simp at h2
        | cons y ys =>
          cases ys with
          | nil =>
            simp only [Nat.add_zero] at h0
            rw [h0, h1']; simp [hfa]
          | cons _ _ => rw [hfa] at h2; simp at h2
    rw [h2] at hhead
    rw [h2, ha]
    have hrange2 : List.range 2 = [0, 1] := rfl
    rw [hrange2]
    simp [adjPairs, hhead, Nat.add_assoc]

/-- Step 3 telescoping invariant in pure `List Bool` (no free-group reduction needed):
`K(b_5[0..f5BlockStart n]) ++ uNeg(b_5[n]) = μ(K(b_5[0..n])) ++ uPos(b_5[n])`. -/
theorem KPrefix_telescope (n : ℕ) :
    KPrefix (f5BlockStart n) ++ uNeg (b5 n) =
      applyMorph fibMorph (KPrefix n) ++ uPos (b5 n) := by
  induction n with
  | zero => simp [KPrefix, f5BlockStart_zero, b5_zero, uPos, uNeg]
  | succ n ih =>
    rw [KPrefix_f5BlockStart_step]
    have hkp : KPrefix (n + 1) = KPrefix n ++ kappa (b5 n) (b5 (n + 1)) := by
      unfold KPrefix
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hkp, applyMorph_append]
    have hrel := delay_relation (b5 n) (b5 (n + 1)) (b5_valid2 n)
    by_cases h2 : b5 n = 2
    · have hun : uNeg (b5 n) = [true] := by rw [h2]; rfl
      have hup : uPos (b5 n) = [] := by rw [h2]; rfl
      rw [hun, hup, List.append_nil] at ih
      rw [hun, hup, List.nil_append] at hrel
      calc
        KPrefix (f5BlockStart n) ++ KF (b5 n) (b5 (n + 1)) ++ uNeg (b5 (n + 1))
            = KPrefix (f5BlockStart n) ++ (KF (b5 n) (b5 (n + 1)) ++ uNeg (b5 (n + 1))) := by
                simp [List.append_assoc]
        _ = KPrefix (f5BlockStart n) ++ ([true] ++ applyMorph fibMorph (kappa (b5 n) (b5 (n + 1))) ++
              uPos (b5 (n + 1))) := by rw [hrel]
        _ = (KPrefix (f5BlockStart n) ++ [true]) ++
              applyMorph fibMorph (kappa (b5 n) (b5 (n + 1))) ++ uPos (b5 (n + 1)) := by
                simp [List.append_assoc]
        _ = applyMorph fibMorph (KPrefix n) ++
              applyMorph fibMorph (kappa (b5 n) (b5 (n + 1))) ++ uPos (b5 (n + 1)) := by rw [ih]
    · have hun : uNeg (b5 n) = [] := by
        generalize b5 n = a at h2 ⊢
        fin_cases a <;> first | exact absurd rfl h2 | rfl
      rw [hun, List.append_nil] at ih
      rw [hun, List.nil_append] at hrel
      calc
        KPrefix (f5BlockStart n) ++ KF (b5 n) (b5 (n + 1)) ++ uNeg (b5 (n + 1))
            = (applyMorph fibMorph (KPrefix n) ++ uPos (b5 n)) ++
                KF (b5 n) (b5 (n + 1)) ++ uNeg (b5 (n + 1)) := by rw [ih]
        _ = applyMorph fibMorph (KPrefix n) ++
              (uPos (b5 n) ++ KF (b5 n) (b5 (n + 1)) ++ uNeg (b5 (n + 1))) := by
                simp [List.append_assoc]
        _ = applyMorph fibMorph (KPrefix n) ++
              (applyMorph fibMorph (kappa (b5 n) (b5 (n + 1))) ++ uPos (b5 (n + 1))) := by
                rw [hrel]
        _ = applyMorph fibMorph (KPrefix n) ++
              applyMorph fibMorph (kappa (b5 n) (b5 (n + 1))) ++ uPos (b5 (n + 1)) := by
                simp [List.append_assoc]

/-- Step 3 conclusion: `E(g_rf(b_5)) = fibWord`. -/
theorem eqDiff_wGrf_eq_fibWord (j : ℕ) : eqDiff wGrf j = fibWord j := by
  apply fixedPoint_unique fibMorph_prolongable (eqDiff wGrf)
  · have h := KPrefix_eq_eqDiff_wGrf 1
    have hkp1 : KPrefix 1 = [false, true] := by
      simp [KPrefix, b5_zero, b5_one, kappa]
    have hlen1 : gRfLen 1 = 2 := by
      rw [gRfLen_succ, gRfLen_zero, b5_zero]; rfl
    rw [hkp1, hlen1] at h
    have h0 := (sliceOne_eq_iff (eqDiff wGrf) 0 [false, true]).mp h.symm 0 (by decide)
    simpa using h0
  · intro m
    have hpick : ∃ n : ℕ, m ≤ gRfLen n ∧ b5 n ≠ 2 := by
      by_cases h2 : b5 m = 2
      · refine ⟨m + 1, le_trans (gRfLen_ge m) (gRfLen_mono (Nat.le_succ m)), ?_⟩
        rcases b5_after_two h2 with h1 | h3 <;> omega
      · exact ⟨m, gRfLen_ge m, h2⟩
    rcases hpick with ⟨n, hmn, hne2⟩
    have hun : uNeg (b5 n) = [] := by
      generalize b5 n = a at hne2 ⊢
      fin_cases a <;> first | exact absurd rfl hne2 | rfl
    have htel := KPrefix_telescope n
    rw [hun, List.append_nil, KPrefix_eq_eqDiff_wGrf, KPrefix_eq_eqDiff_wGrf] at htel
    have hpre1 : prefixOf (eqDiff wGrf) m <+: prefixOf (eqDiff wGrf) (gRfLen n) := by
      refine ⟨sliceOne (eqDiff wGrf) m (gRfLen n - m), ?_⟩
      have h := prefixOf_add (eqDiff wGrf) m (gRfLen n - m)
      rw [Nat.add_sub_of_le hmn] at h
      exact h.symm
    have hpre2 : applyMorph fibMorph (prefixOf (eqDiff wGrf) m) <+:
        prefixOf (eqDiff wGrf) (gRfLen (f5BlockStart n)) := by
      rw [htel]
      exact (applyMorph_prefix_of_prefix fibMorph hpre1).trans ⟨uPos (b5 n), rfl⟩
    rw [prefixOf, sliceOne_eq_iff]
    intro k hk
    simp only [Nat.zero_add]
    have hk' : k < gRfLen (f5BlockStart n) := by
      have := lt_of_lt_of_le hk hpre2.length_le
      simpa using this
    have hget := getElem_eq_of_prefix hpre2 k hk
    rw [prefixOf_getElem _ _ k hk'] at hget
    exact hget

theorem wGrf_zero : wGrf 0 = false := by
  have h := wGrf_at_gRfLen 0
  rw [gRfLen_zero, b5_zero] at h
  have h0 := (sliceOne_eq_iff wGrf 0 [false, true]).mp h 0 (by decide)
  simpa using h0

/-- **the `g_rf(b_5)` identity Closed Form**: for every `n : ℕ`, `g_rf(b_5)[n] = ⌊(n + 1) / φ⌋ mod 2`. -/
theorem wGrf_eq_floor_mod2 (n : ℕ) :
    wGrf n = decide (⌊((n + 1 : ℕ) : ℝ) / φ⌋ % 2 = 1) := by
  induction n with
  | zero =>
    rw [wGrf_zero]
    change false = decide (⌊((1 : ℕ) : ℝ) / φ⌋ % 2 = 1)
    rw [floor_one_div_phi]
    decide
  | succ n ih =>
    have heq := eqDiff_wGrf_eq_fibWord n
    have hdiff := fibWord_one_sub_toNat n
    unfold eqDiff at heq
    rw [ih] at heq
    have hstep : ⌊((n + 2 : ℕ) : ℝ) / φ⌋ =
        ⌊((n + 1 : ℕ) : ℝ) / φ⌋ + (1 - ((fibWord n).toNat : ℤ)) := by omega
    have hmod_cases : ⌊((n + 1 : ℕ) : ℝ) / φ⌋ % 2 = 0 ∨ ⌊((n + 1 : ℕ) : ℝ) / φ⌋ % 2 = 1 := by
      omega
    have hcast : n + 1 + 1 = n + 2 := by omega
    rw [hcast]
    cases hfn : fibWord n <;> rw [hfn] at heq hstep
    · have hinc : ⌊((n + 2 : ℕ) : ℝ) / φ⌋ = ⌊((n + 1 : ℕ) : ℝ) / φ⌋ + 1 := by
        simpa using hstep
      rw [hinc]
      rcases hmod_cases with h0 | h1
      · have hodd : (⌊((n + 1 : ℕ) : ℝ) / φ⌋ + 1) % 2 = 1 := by omega
        rw [h0] at heq
        rw [hodd]
        cases hwn : wGrf (n + 1) <;> simp [hwn] at heq ⊢
      · have hev : (⌊((n + 1 : ℕ) : ℝ) / φ⌋ + 1) % 2 = 0 := by omega
        rw [h1] at heq
        rw [hev]
        cases hwn : wGrf (n + 1) <;> simp [hwn] at heq ⊢
    · have hsame : ⌊((n + 2 : ℕ) : ℝ) / φ⌋ = ⌊((n + 1 : ℕ) : ℝ) / φ⌋ := by
        simpa using hstep
      rw [hsame]
      exact (beq_iff_eq.mp heq).symm

/-- **the `g_rf(b_5)` identity Letter-for-Letter Identity**: `g_rf(b_5) = 0 · comp(r)`. -/
theorem wGrf_succ_eq_not_roteFib (n : ℕ) : wGrf (n + 1) = !(roteFib n) := by
  rw [wGrf_eq_floor_mod2]
  unfold roteFib
  have hcast : n + 1 + 1 = n + 2 := by omega
  rw [hcast]
  have hmod : ⌊((n + 2 : ℕ) : ℝ) / φ⌋ % 2 = 0 ∨ ⌊((n + 2 : ℕ) : ℝ) / φ⌋ % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

/-! ## Section 6: Uniform Kronecker Density, Rotation Coding, Factor Complexity, and `2 + φ` Bound -/

theorem fract_fract_add (x y : ℝ) : Int.fract (Int.fract x + y) = Int.fract (x + y) := by
  have h : Int.fract x + y = (x + y) - ((⌊x⌋ : ℤ) : ℝ) := by
    have := Int.floor_add_fract x; linarith
  rw [h, Int.fract_sub_intCast]

theorem fract_add_fract (x y : ℝ) : Int.fract (x + Int.fract y) = Int.fract (x + y) := by
  rw [add_comm, fract_fract_add, add_comm]

theorem fract_nat_mul_fract (m : ℕ) (x : ℝ) :
    Int.fract ((m : ℝ) * Int.fract x) = Int.fract ((m : ℝ) * x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    calc
      Int.fract (((m : ℝ) + 1) * Int.fract x)
          = Int.fract ((m : ℝ) * Int.fract x + Int.fract x) := by ring_nf
      _ = Int.fract (Int.fract ((m : ℝ) * Int.fract x) + Int.fract x) :=
            (fract_fract_add _ _).symm
      _ = Int.fract (Int.fract ((m : ℝ) * x) + Int.fract x) := by rw [ih]
      _ = Int.fract ((m : ℝ) * x + x) := by rw [fract_fract_add, fract_add_fract]
      _ = Int.fract (((m : ℝ) + 1) * x) := by ring_nf

/-- **Uniform 1D Kronecker Forward-Orbit Density**:
For ANY irrational rotation angle `θ : ℝ` and ANY open interval `(a, b) ⊆ [0, 1]`,
there exists a UNIFORM bound `M : ℕ` (independent of the starting point `u₀`) such that
every forward orbit `u₀ + k * θ` enters `(a, b)` modulo `1` within `k ≤ M` steps. -/
theorem uniform_kronecker_dense (θ : ℝ)
    (hθ : ∀ d : ℕ, 1 ≤ d → Int.fract ((d : ℝ) * θ) ≠ 0)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ M : ℕ, ∀ u₀ : ℝ, ∃ k : ℕ, k ≤ M ∧
      a < Int.fract (u₀ + (k : ℝ) * θ) ∧ Int.fract (u₀ + (k : ℝ) * θ) < b := by
  set δ : ℝ := b - a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let N : ℕ := ⌊1 / δ⌋₊ + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hN_inv : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hgt : 1 / δ < (N : ℝ) := by
      dsimp [N]
      have := Nat.lt_floor_add_one (1 / δ)
      push_cast; linarith
    have := (div_lt_iff₀ hδ).mp hgt
    linarith
  let f (m : ℕ) : ℝ := Int.fract ((m : ℝ) * θ)
  let bin (i : Fin (N + 1)) : Fin N :=
    ⟨⌊(N : ℝ) * f i.val⌋₊,
      (Nat.floor_lt (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg _))).mpr
        (by nlinarith [Int.fract_lt_one ((i.val : ℝ) * θ)])⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bin hcard with ⟨i₁, i₂, hne, hbin_eq⟩
  have hij_ord : ∃ i j : Fin (N + 1), i.val < j.val ∧ bin i = bin j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i₁, i₂, hlt, hbin_eq⟩
    · exact ⟨i₂, i₁, hgt, hbin_eq.symm⟩
  rcases hij_ord with ⟨i, j, hij, hbij⟩
  let d : ℕ := j.val - i.val
  have hd_pos : 1 ≤ d := by omega
  set s : ℝ := Int.fract ((d : ℝ) * θ)
  have hs_pos : 0 < s := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (hθ d hd_pos))
  have hs_lt1 : s < 1 := Int.fract_lt_one _
  have hfloor_eq : ⌊(N : ℝ) * f i.val⌋₊ = ⌊(N : ℝ) * f j.val⌋₊ := congrArg Fin.val hbij
  have hdiff_lt : |f j.val - f i.val| < δ := by
    have hi1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg ((i.val : ℝ) * θ)))
    have hi2 := Nat.lt_floor_add_one ((N : ℝ) * f i.val)
    have hj1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (Int.fract_nonneg ((j.val : ℝ) * θ)))
    have hj2 := Nat.lt_floor_add_one ((N : ℝ) * f j.val)
    rw [hfloor_eq] at hi1 hi2
    have habsN : |(N : ℝ) * (f j.val - f i.val)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have habs1 : |f j.val - f i.val| < 1 / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]
      have : |f j.val - f i.val| * (N : ℝ) = |(N : ℝ) * (f j.val - f i.val)| := by
        rw [abs_mul, abs_of_pos hN_pos, mul_comm]
      linarith
    exact lt_trans habs1 hN_inv
  have hfj_eq : f j.val = Int.fract (f i.val + s) := by
    dsimp [f, s]
    rw [fract_fract_add, fract_add_fract]
    congr 1
    have hj_add : (j.val : ℝ) = (i.val : ℝ) + (d : ℝ) := by
      have : j.val = i.val + d := by omega
      exact_mod_cast this
    rw [hj_add]; ring
  have horbit_eq : ∀ (u₀ : ℝ) (m : ℕ),
      Int.fract (u₀ + ((m * d : ℕ) : ℝ) * θ) = Int.fract (Int.fract u₀ + (m : ℝ) * s) := by
    intro u₀ m
    rw [fract_fract_add]
    have hmul : ((m * d : ℕ) : ℝ) * θ = (m : ℝ) * ((d : ℝ) * θ) := by push_cast; ring
    rw [hmul, ← fract_add_fract u₀ ((m : ℝ) * s), ← fract_add_fract u₀ ((m : ℝ) * ((d : ℝ) * θ))]
    congr 2
    exact (fract_nat_mul_fract m ((d : ℝ) * θ)).symm
  by_cases hwrap : f i.val + s < 1
  · have hfj_val : f j.val = f i.val + s := by
      rw [hfj_eq, Int.fract_eq_iff]
      exact ⟨by linarith [Int.fract_nonneg ((i.val : ℝ) * θ)], hwrap, ⟨0, by simp⟩⟩
    have hs_lt_δ : s < δ := by linarith [(abs_lt.mp hdiff_lt).2]
    refine ⟨(⌊1 / s⌋₊ + 1) * d, ?_⟩
    intro u₀
    set y₀ : ℝ := Int.fract u₀
    have hy₀_0 : 0 ≤ y₀ := Int.fract_nonneg u₀
    have hy₀_1 : y₀ < 1 := Int.fract_lt_one u₀
    let t : ℝ := if y₀ ≤ a then a else a + 1
    have hty_nn : 0 ≤ t - y₀ := by
      dsimp [t]; split <;> linarith
    have hty_le1 : t - y₀ ≤ 1 := by
      dsimp [t]; split <;> linarith
    let m : ℕ := ⌊(t - y₀) / s⌋₊ + 1
    have hm_le : m ≤ ⌊1 / s⌋₊ + 1 := by
      have hdiv : (t - y₀) / s ≤ 1 / s := div_le_div_of_nonneg_right hty_le1 (le_of_lt hs_pos)
      have := Nat.floor_mono hdiv
      dsimp [m]; omega
    refine ⟨m * d, Nat.mul_le_mul_right d hm_le, ?_⟩
    rw [horbit_eq]
    have hm_gt : t < y₀ + (m : ℝ) * s := by
      have hlt := Nat.lt_floor_add_one ((t - y₀) / s)
      have hlt' : (t - y₀) / s < (m : ℝ) := by dsimp [m]; push_cast; linarith
      have := (div_lt_iff₀ hs_pos).mp hlt'
      linarith
    have hm_le' : y₀ + (m : ℝ) * s ≤ t + s := by
      have hle := Nat.floor_le (div_nonneg hty_nn (le_of_lt hs_pos))
      have hle' : ((m : ℝ) - 1) * s ≤ t - y₀ := by
        have : (m : ℝ) - 1 = (⌊(t - y₀) / s⌋₊ : ℝ) := by dsimp [m]; push_cast; ring
        rw [this]
        exact (le_div_iff₀ hs_pos).mp hle
      linarith
    by_cases hya : y₀ ≤ a
    · have ht : t = a := by simp [t, hya]
      rw [ht] at hm_gt hm_le'
      have hfr : Int.fract (y₀ + (m : ℝ) * s) = y₀ + (m : ℝ) * s := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
      rw [hfr]
      exact ⟨hm_gt, by linarith⟩
    · have ht : t = a + 1 := by simp [t, hya]
      rw [ht] at hm_gt hm_le'
      have hfr : Int.fract (y₀ + (m : ℝ) * s) = y₀ + (m : ℝ) * s - 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
      rw [hfr]
      exact ⟨by linarith, by linarith⟩
  · have hge1 : 1 ≤ f i.val + s := not_lt.mp hwrap
    have hfj_val : f j.val = f i.val + s - 1 := by
      rw [hfj_eq, Int.fract_eq_iff]
      exact ⟨by linarith, by linarith [Int.fract_lt_one ((i.val : ℝ) * θ)], ⟨1, by push_cast; ring⟩⟩
    set s' : ℝ := 1 - s
    have hs'_pos : 0 < s' := by dsimp [s']; linarith
    have hs'_lt_δ : s' < δ := by
      have := (abs_lt.mp hdiff_lt).1
      dsimp [s']; linarith
    refine ⟨(⌊1 / s'⌋₊ + 1) * d, ?_⟩
    intro u₀
    set y₀ : ℝ := Int.fract u₀
    have hy₀_0 : 0 ≤ y₀ := Int.fract_nonneg u₀
    have hy₀_1 : y₀ < 1 := Int.fract_lt_one u₀
    let t : ℝ := if b ≤ y₀ then b else b - 1
    have hyt_nn : 0 ≤ y₀ - t := by
      dsimp [t]; split <;> linarith
    have hyt_le1 : y₀ - t ≤ 1 := by
      dsimp [t]; split <;> linarith
    let m : ℕ := ⌊(y₀ - t) / s'⌋₊ + 1
    have hm_le : m ≤ ⌊1 / s'⌋₊ + 1 := by
      have hdiv : (y₀ - t) / s' ≤ 1 / s' := div_le_div_of_nonneg_right hyt_le1 (le_of_lt hs'_pos)
      have := Nat.floor_mono hdiv
      dsimp [m]; omega
    refine ⟨m * d, Nat.mul_le_mul_right d hm_le, ?_⟩
    rw [horbit_eq]
    have hstep_sub : Int.fract (y₀ + (m : ℝ) * s) = Int.fract (y₀ - (m : ℝ) * s') := by
      have heq : y₀ + (m : ℝ) * s = (y₀ - (m : ℝ) * s') + ((m : ℤ) : ℝ) := by
        dsimp [s']; push_cast; ring
      rw [heq, Int.fract_add_intCast]
    rw [hstep_sub]
    have hm_lt : y₀ - (m : ℝ) * s' < t := by
      have hlt := Nat.lt_floor_add_one ((y₀ - t) / s')
      have hlt' : (y₀ - t) / s' < (m : ℝ) := by dsimp [m]; push_cast; linarith
      have := (div_lt_iff₀ hs'_pos).mp hlt'
      linarith
    have hm_ge : t - s' ≤ y₀ - (m : ℝ) * s' := by
      have hle := Nat.floor_le (div_nonneg hyt_nn (le_of_lt hs'_pos))
      have hle' : ((m : ℝ) - 1) * s' ≤ y₀ - t := by
        have : (m : ℝ) - 1 = (⌊(y₀ - t) / s'⌋₊ : ℝ) := by dsimp [m]; push_cast; ring
        rw [this]
        exact (le_div_iff₀ hs'_pos).mp hle
      linarith
    by_cases hby : b ≤ y₀
    · have ht : t = b := by simp [t, hby]
      rw [ht] at hm_lt hm_ge
      have hfr : Int.fract (y₀ - (m : ℝ) * s') = y₀ - (m : ℝ) * s' := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
      rw [hfr]
      exact ⟨by linarith, hm_lt⟩
    · have ht : t = b - 1 := by simp [t, hby]
      rw [ht] at hm_lt hm_ge
      have hfr : Int.fract (y₀ - (m : ℝ) * s') = y₀ - (m : ℝ) * s' + 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [hfr]
      exact ⟨by linarith, by linarith⟩

/-- Coding of the rotation `t ↦ t + 1 / (2φ)` on `ℝ / ℤ` by `[0, 1/2) ↦ false`, `[1/2, 1) ↦ true`. -/
noncomputable def rotCode (t : ℝ) (n : ℕ) : Bool :=
  decide (1 / 2 ≤ Int.fract (t + (n : ℝ) * (1 / (2 * φ))))

/-- An orbit `t + n / (2φ)` avoids the two cut points `{0, 1/2}` mod `1`. -/
def AvoidsCuts (t : ℝ) : Prop :=
  ∀ n : ℕ, Int.fract (t + (n : ℝ) * (1 / (2 * φ))) ≠ 0 ∧
           Int.fract (t + (n : ℝ) * (1 / (2 * φ))) ≠ 1 / 2

theorem floor_mod2_eq_one_iff_fract_half (x : ℝ) :
    ⌊x⌋ % 2 = 1 ↔ 1 / 2 ≤ Int.fract (x / 2) := by
  set q : ℤ := ⌊x / 2⌋
  set f : ℝ := Int.fract (x / 2)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hx : x = 2 * (q : ℝ) + 2 * f := by
    have := Int.floor_add_fract (x / 2)
    linarith
  by_cases hhalf : 1 / 2 ≤ f
  · have hfl : ⌊x⌋ = 2 * q + 1 := by
      rw [Int.floor_eq_iff, hx]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl]
    exact ⟨fun _ => hhalf, fun _ => by omega⟩
  · have hfl : ⌊x⌋ = 2 * q := by
      rw [Int.floor_eq_iff, hx]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl]
    constructor
    · intro h; omega
    · intro h; exact absurd h hhalf

theorem wGrf_eq_rotCode (n : ℕ) : wGrf n = rotCode (1 / (2 * φ)) n := by
  rw [wGrf_eq_floor_mod2]
  unfold rotCode
  have heq : (((n + 1 : ℕ) : ℝ) / φ) / 2 = 1 / (2 * φ) + (n : ℝ) * (1 / (2 * φ)) := by
    push_cast; ring
  simp only [floor_mod2_eq_one_iff_fract_half, heq]

theorem roteFib_eq_rotCode (n : ℕ) :
    roteFib n = rotCode (1 / 2 + 2 * (1 / (2 * φ))) n := by
  unfold roteFib rotCode
  have hiff : ⌊((n + 2 : ℕ) : ℝ) / φ⌋ % 2 = 0 ↔ ⌊((n + 2 : ℕ) : ℝ) / φ + 1⌋ % 2 = 1 := by
    rw [show ((n + 2 : ℕ) : ℝ) / φ + 1 = ((n + 2 : ℕ) : ℝ) / φ + ((1 : ℤ) : ℝ) by norm_num,
        Int.floor_add_intCast]
    omega
  have heq : (((n + 2 : ℕ) : ℝ) / φ + 1) / 2 =
      (1 / 2 + 2 * (1 / (2 * φ))) + (n : ℝ) * (1 / (2 * φ)) := by
    push_cast; ring
  simp only [hiff, floor_mod2_eq_one_iff_fract_half, heq]

theorem avoidsCuts_of_shift (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (c : ℤ) :
    AvoidsCuts ((c : ℝ) / 2 + (k₀ : ℝ) * (1 / (2 * φ))) := by
  intro n
  have hsum : (c : ℝ) / 2 + (k₀ : ℝ) * (1 / (2 * φ)) + (n : ℝ) * (1 / (2 * φ)) =
      (c : ℝ) / 2 + ((k₀ + n : ℕ) : ℝ) * (1 / (2 * φ)) := by push_cast; ring
  rw [hsum]
  constructor
  · intro h0
    set m : ℤ := ⌊(c : ℝ) / 2 + ((k₀ + n : ℕ) : ℝ) * (1 / (2 * φ))⌋
    have hf := Int.floor_add_fract ((c : ℝ) / 2 + ((k₀ + n : ℕ) : ℝ) * (1 / (2 * φ)))
    rw [h0, add_zero] at hf
    have heq : ((k₀ + n : ℕ) : ℝ) / φ = ((2 * m - c : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      have hmul : ((k₀ + n : ℕ) : ℝ) * (1 / (2 * φ)) * 2 = ((k₀ + n : ℕ) : ℝ) / φ := by ring
      linarith
    exact nat_mul_inv_phi_ne_int (by omega) (2 * m - c) heq
  · intro hhalf
    set m : ℤ := ⌊(c : ℝ) / 2 + ((k₀ + n : ℕ) : ℝ) * (1 / (2 * φ))⌋
    have hf := Int.floor_add_fract ((c : ℝ) / 2 + ((k₀ + n : ℕ) : ℝ) * (1 / (2 * φ)))
    rw [hhalf] at hf
    have heq : ((k₀ + n : ℕ) : ℝ) / φ = ((2 * m + 1 - c : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      have hmul : ((k₀ + n : ℕ) : ℝ) * (1 / (2 * φ)) * 2 = ((k₀ + n : ℕ) : ℝ) / φ := by ring
      linarith
    exact nat_mul_inv_phi_ne_int (by omega) (2 * m + 1 - c) heq

theorem avoidsCuts_wGrf : AvoidsCuts (1 / (2 * φ)) := by
  have h := avoidsCuts_of_shift 1 (le_refl 1) 0
  simpa using h

theorem avoidsCuts_roteFib : AvoidsCuts (1 / 2 + 2 * (1 / (2 * φ))) := by
  have h := avoidsCuts_of_shift 2 (by decide) 1
  simpa using h

theorem avoidsCuts_add_half {t : ℝ} (ht : AvoidsCuts t) : AvoidsCuts (t + 1 / 2) := by
  intro n
  rcases ht n with ⟨h0, hhalf⟩
  set y := Int.fract (t + (n : ℝ) * (1 / (2 * φ)))
  have hy0 : 0 < y := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
  have hy1 : y < 1 := Int.fract_lt_one _
  have hrew : t + 1 / 2 + (n : ℝ) * (1 / (2 * φ)) = (t + (n : ℝ) * (1 / (2 * φ))) + 1 / 2 := by ring
  rw [hrew, ← fract_fract_add]
  change Int.fract (y + 1 / 2) ≠ 0 ∧ Int.fract (y + 1 / 2) ≠ 1 / 2
  by_cases hlt : y < 1 / 2
  · have hfr : Int.fract (y + 1 / 2) = y + 1 / 2 := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
    rw [hfr]; exact ⟨by linarith, by linarith⟩
  · have hgt : 1 / 2 < y := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hhalf)
    have hfr : Int.fract (y + 1 / 2) = y - 1 / 2 := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
    rw [hfr]; exact ⟨by linarith, by linarith⟩

theorem rotCode_add_half {t : ℝ} (ht : AvoidsCuts t) (n : ℕ) :
    rotCode (t + 1 / 2) n = !(rotCode t n) := by
  unfold rotCode
  rcases ht n with ⟨h0, hhalf⟩
  set y := Int.fract (t + (n : ℝ) * (1 / (2 * φ)))
  have hy0 : 0 < y := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
  have hy1 : y < 1 := Int.fract_lt_one _
  have hrew : t + 1 / 2 + (n : ℝ) * (1 / (2 * φ)) = (t + (n : ℝ) * (1 / (2 * φ))) + 1 / 2 := by ring
  rw [hrew, ← fract_fract_add]
  change decide (1 / 2 ≤ Int.fract (y + 1 / 2)) = !decide (1 / 2 ≤ y)
  by_cases hlt : y < 1 / 2
  · have hfr : Int.fract (y + 1 / 2) = y + 1 / 2 := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
    rw [hfr]
    have h1 : 1 / 2 ≤ y + 1 / 2 := by linarith
    have h2 : ¬ (1 / 2 ≤ y) := not_le.mpr hlt
    rw [decide_eq_true h1, decide_eq_false h2]; rfl
  · have hgt : 1 / 2 < y := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hhalf)
    have hfr : Int.fract (y + 1 / 2) = y - 1 / 2 := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
    rw [hfr]
    have h1 : ¬ (1 / 2 ≤ y - 1 / 2) := by linarith
    have h2 : 1 / 2 ≤ y := le_of_lt hgt
    rw [decide_eq_false h1, decide_eq_true h2]; rfl

/-- Cylinder openness lemma: any finite length-`L` window of a cut-avoiding rotation orbit
is determined by a nonempty open interval `(a, b) ⊆ (0, 1)`. -/
theorem rotCode_cylinder_open {t : ℝ} (ht : AvoidsCuts t) (i L : ℕ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ s : ℝ, a < Int.fract s → Int.fract s < b →
        sliceOne (rotCode s) 0 L = sliceOne (rotCode t) i L := by
  set y₀ : ℝ := Int.fract (t + (i : ℝ) * (1 / (2 * φ)))
  have hy₀_0 : 0 < y₀ := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (ht i).1)
  have hy₀_1 : y₀ < 1 := Int.fract_lt_one _
  have hmargin : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - y₀| < δ →
        rotCode y k = rotCode t (i + k) := by
    intro k
    set z := Int.fract (t + ((i + k : ℕ) : ℝ) * (1 / (2 * φ)))
    rcases ht (i + k) with ⟨hz0, hzhalf⟩
    have hz_pos : 0 < z := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hz0)
    have hz_lt1 : z < 1 := Int.fract_lt_one _
    have hz_eq : z = Int.fract (y₀ + (k : ℝ) * (1 / (2 * φ))) := by
      dsimp [z, y₀]
      rw [fract_fract_add]
      congr 1; push_cast; ring
    by_cases hlt : z < 1 / 2
    · refine ⟨min z (1 / 2 - z), lt_min hz_pos (by linarith), ?_⟩
      intro y hy
      have h1 : |y - y₀| < z := lt_of_lt_of_le hy (min_le_left _ _)
      have h2 : |y - y₀| < 1 / 2 - z := lt_of_lt_of_le hy (min_le_right _ _)
      have hfr : Int.fract (y + (k : ℝ) * (1 / (2 * φ))) = z + (y - y₀) := by
        have hstep : y + (k : ℝ) * (1 / (2 * φ)) =
            (y₀ + (k : ℝ) * (1 / (2 * φ))) + (y - y₀) := by ring
        rw [hstep, ← fract_fract_add, ← hz_eq, Int.fract_eq_iff]
        refine ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2], ⟨0, by simp⟩⟩
      unfold rotCode
      rw [hfr]
      have hL : ¬ (1 / 2 ≤ z + (y - y₀)) := by linarith [(abs_lt.mp h2).2]
      have hR : ¬ (1 / 2 ≤ z) := not_le.mpr hlt
      change decide (1 / 2 ≤ z + (y - y₀)) = decide (1 / 2 ≤ z)
      rw [decide_eq_false hL, decide_eq_false hR]
    · have hgt : 1 / 2 < z := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hzhalf)
      refine ⟨min (z - 1 / 2) (1 - z), lt_min (by linarith) (by linarith), ?_⟩
      intro y hy
      have h1 : |y - y₀| < z - 1 / 2 := lt_of_lt_of_le hy (min_le_left _ _)
      have h2 : |y - y₀| < 1 - z := lt_of_lt_of_le hy (min_le_right _ _)
      have hfr : Int.fract (y + (k : ℝ) * (1 / (2 * φ))) = z + (y - y₀) := by
        have hstep : y + (k : ℝ) * (1 / (2 * φ)) =
            (y₀ + (k : ℝ) * (1 / (2 * φ))) + (y - y₀) := by ring
        rw [hstep, ← fract_fract_add, ← hz_eq, Int.fract_eq_iff]
        refine ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2], ⟨0, by simp⟩⟩
      unfold rotCode
      rw [hfr]
      have hL : 1 / 2 ≤ z + (y - y₀) := by linarith [(abs_lt.mp h1).1]
      have hR : 1 / 2 ≤ z := le_of_lt hgt
      change decide (1 / 2 ≤ z + (y - y₀)) = decide (1 / 2 ≤ z)
      rw [decide_eq_true hL, decide_eq_true hR]
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ y₀ ∧ δ ≤ 1 - y₀ ∧
      ∀ k < L, ∀ y : ℝ, |y - y₀| < δ → rotCode y k = rotCode t (i + k) := by
    induction L with
    | zero =>
      exact ⟨min y₀ (1 - y₀), lt_min hy₀_0 (by linarith), min_le_left _ _, min_le_right _ _,
             fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ L ih =>
      rcases ih with ⟨δ₁, hδ₁, hle1, hle2, hall⟩
      rcases hmargin L with ⟨δ₂, hδ₂, hL⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, le_trans (min_le_left _ _) hle1,
              le_trans (min_le_left _ _) hle2, ?_⟩
      intro k hk y hy
      by_cases hkL : k < L
      · exact hall k hkL y (lt_of_lt_of_le hy (min_le_left _ _))
      · have hkeq : k = L := by omega
        subst hkeq
        exact hL y (lt_of_lt_of_le hy (min_le_right _ _))
  rcases hex_δ with ⟨δ, hδ, hle1, hle2, hall⟩
  refine ⟨y₀ - δ, y₀ + δ, by linarith, by linarith, by linarith, ?_⟩
  intro s hsa hsb
  have habs : |Int.fract s - y₀| < δ := by rw [abs_lt]; constructor <;> linarith
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkL : k < L := by simpa using hk1
    rw [sliceOne_getElem _ 0 L k hkL, sliceOne_getElem _ i L k hkL, Nat.zero_add]
    have hfr_rot : rotCode s k = rotCode (Int.fract s) k := by
      unfold rotCode
      rw [fract_fract_add]
    rw [hfr_rot]
    exact hall k hkL (Int.fract s) habs

/-- Any two cut-avoiding orbits of `t ↦ t + 1/(2φ)` have identical factor sets. -/
theorem rotCode_same_factors {t₁ t₂ : ℝ} (h1 : AvoidsCuts t₁) (h2 : AvoidsCuts t₂) :
    HasSameFactorsOne (rotCode t₁) (rotCode t₂) := by
  have hsub : ∀ {a b : ℝ}, AvoidsCuts a → ∀ w, IsFactorOne (rotCode a) w → IsFactorOne (rotCode b) w := by
    intro s₁ s₂ hs₁ w ⟨i, hi⟩
    rcases rotCode_cylinder_open hs₁ i w.length with ⟨a, b, ha, hab, hb, hcyl⟩
    rcases uniform_kronecker_dense (1 / (2 * φ)) (fun _ hd => fract_nat_mul_inv_two_phi_ne_zero hd)
        a b ha hab hb with ⟨_, hdens⟩
    rcases hdens s₂ with ⟨k, _, hka, hkb⟩
    refine ⟨k, ?_⟩
    have hshift : sliceOne (rotCode s₂) k w.length =
        sliceOne (rotCode (s₂ + (k : ℝ) * (1 / (2 * φ)))) 0 w.length := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        have hj : j < w.length := by simpa using hj1
        rw [sliceOne_getElem _ k _ j hj, sliceOne_getElem _ 0 _ j hj, Nat.zero_add]
        unfold rotCode
        have harg : s₂ + ((k + j : ℕ) : ℝ) * (1 / (2 * φ)) =
            s₂ + (k : ℝ) * (1 / (2 * φ)) + (j : ℝ) * (1 / (2 * φ)) := by push_cast; ring
        rw [harg]
    rw [hshift, hcyl _ hka hkb, hi]
  intro w
  exact ⟨hsub h1 w, hsub h2 w⟩

/-- **the `g_rf(b_5)` identity Factor-Set Theorem (second, direct proof of the Badkobeh–Ochem 2015
Section 5 observation, first proved as Theorem 3 of our earlier paper on `b_5`,
doi:10.5281/zenodo.24681181):**
`g_rf(b_5)` and the Rote–Fibonacci word `r` have the exact same set of finite factors. -/
theorem wGrf_hasSameFactors_roteFib : HasSameFactorsOne wGrf roteFib := by
  have hw : wGrf = rotCode (1 / (2 * φ)) := funext wGrf_eq_rotCode
  have hr : roteFib = rotCode (1 / 2 + 2 * (1 / (2 * φ))) := funext roteFib_eq_rotCode
  rw [hw, hr]
  exact rotCode_same_factors avoidsCuts_wGrf avoidsCuts_roteFib

/-- Complement closure of `Fact(roteFib)`: `u ∈ Fact(r) ↔ comp(u) ∈ Fact(r)`. -/
theorem roteFib_factors_closed_comp (u : List Bool) :
    IsFactorOne roteFib u ↔ IsFactorOne roteFib (compWord u) := by
  have hfwd : ∀ v : List Bool, IsFactorOne roteFib v → IsFactorOne roteFib (compWord v) := by
    intro v hv
    set t := (1 / 2 : ℝ) + 2 * (1 / (2 * φ))
    have hr : roteFib = rotCode t := funext roteFib_eq_rotCode
    rw [hr] at hv ⊢
    rcases hv with ⟨i, hi⟩
    have hcomp_in : IsFactorOne (rotCode (t + 1 / 2)) (compWord v) := by
      refine ⟨i, ?_⟩
      rw [compWord_length]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk : k < v.length := by simpa using hk1
        rw [sliceOne_getElem _ i v.length k hk, rotCode_add_half avoidsCuts_roteFib,
            compWord_getElem v k hk]
        have := (sliceOne_eq_iff (rotCode t) i v).mp hi k hk
        rw [this]
    exact (rotCode_same_factors avoidsCuts_roteFib (avoidsCuts_add_half avoidsCuts_roteFib)
      (compWord v)).mpr hcomp_in
  exact ⟨hfwd u, fun h => by simpa [compWord_compWord] using hfwd (compWord u) h⟩

/-- Uniform recurrence of the Rote–Fibonacci word `r`. -/
theorem roteFib_uniformly_recurrent : UniformlyRecurrentOne roteFib := by
  set t := (1 / 2 : ℝ) + 2 * (1 / (2 * φ))
  have hr : roteFib = rotCode t := funext roteFib_eq_rotCode
  rw [hr]
  intro w ⟨i, hi⟩
  rcases rotCode_cylinder_open avoidsCuts_roteFib i w.length with ⟨a, b, ha, hab, hb, hcyl⟩
  rcases uniform_kronecker_dense (1 / (2 * φ)) (fun _ hd => fract_nat_mul_inv_two_phi_ne_zero hd)
      a b ha hab hb with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n
  rcases hM (t + (n : ℝ) * (1 / (2 * φ))) with ⟨k, hkM, hka, hkb⟩
  refine ⟨k, hkM, ?_⟩
  have hshift : sliceOne (rotCode t) (n + k) w.length =
      sliceOne (rotCode (t + (n : ℝ) * (1 / (2 * φ)) + (k : ℝ) * (1 / (2 * φ)))) 0 w.length := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hj : j < w.length := by simpa using hj1
      rw [sliceOne_getElem _ (n + k) _ j hj, sliceOne_getElem _ 0 _ j hj, Nat.zero_add]
      unfold rotCode
      have harg : t + ((n + k + j : ℕ) : ℝ) * (1 / (2 * φ)) =
          t + (n : ℝ) * (1 / (2 * φ)) + (k : ℝ) * (1 / (2 * φ)) + (j : ℝ) * (1 / (2 * φ)) := by
        push_cast; ring
      rw [harg]
  rw [hshift, hcyl _ hka hkb, hi]

/-- Aperiodicity of `roteFib`: `roteFib` is not eventually periodic. -/
theorem roteFib_not_eventuallyPeriodic : ¬ EventuallyPeriodicOne roteFib := by
  rintro ⟨N, p, hp, hper⟩
  set t := (1 / 2 : ℝ) + 2 * (1 / (2 * φ))
  have hr : roteFib = rotCode t := funext roteFib_eq_rotCode
  set δ := Int.fract ((p : ℝ) * (1 / (2 * φ)))
  have hδ_pos : 0 < δ :=
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (fract_nat_mul_inv_two_phi_ne_zero hp))
  have hδ_lt1 : δ < 1 := Int.fract_lt_one _
  -- Find an open subinterval (a, b) ⊆ (0, 1/2) that maps into (1/2, 1) under + δ mod 1
  have hex_int : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 / 2 ∧
      ∀ y : ℝ, a < y → y < b → 1 / 2 ≤ Int.fract (y + δ) := by
    by_cases hle : δ ≤ 1 / 2
    · refine ⟨1 / 2 - δ, 1 / 2, by linarith, by linarith, le_refl _, ?_⟩
      intro y hya hyb
      have hfr : Int.fract (y + δ) = y + δ := by
        rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
      rw [hfr]; linarith
    · refine ⟨0, 1 - δ, le_refl _, by linarith, by linarith, ?_⟩
      intro y hya hyb
      have hfr : Int.fract (y + δ) = y + δ := by
        rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
      rw [hfr]; linarith
  rcases hex_int with ⟨a, b, ha, hab, hb, hmap⟩
  rcases uniform_kronecker_dense (1 / (2 * φ)) (fun _ hd => fract_nat_mul_inv_two_phi_ne_zero hd)
      a b ha hab (by linarith) with ⟨_, hdens⟩
  rcases hdens (t + (N : ℝ) * (1 / (2 * φ))) with ⟨k, _, hka, hkb⟩
  have hnp := hper (N + k) (by omega)
  rw [hr] at hnp
  have hy_eq : Int.fract (t + ((N + k : ℕ) : ℝ) * (1 / (2 * φ))) =
      Int.fract (t + (N : ℝ) * (1 / (2 * φ)) + (k : ℝ) * (1 / (2 * φ))) := by
    congr 1; push_cast; ring
  have hbit1 : rotCode t (N + k) = false := by
    unfold rotCode
    rw [hy_eq]
    have hnot : ¬ (1 / 2 ≤ Int.fract (t + (N : ℝ) * (1 / (2 * φ)) + (k : ℝ) * (1 / (2 * φ)))) := by
      linarith
    exact decide_eq_false hnot
  have hbit2 : rotCode t (N + k + p) = true := by
    unfold rotCode
    have hsum : Int.fract (t + ((N + k + p : ℕ) : ℝ) * (1 / (2 * φ))) =
        Int.fract (Int.fract (t + (N : ℝ) * (1 / (2 * φ)) + (k : ℝ) * (1 / (2 * φ))) + δ) := by
      rw [fract_fract_add, fract_add_fract]
      congr 1; push_cast; ring
    rw [hsum]
    exact decide_eq_true (hmap _ hka hkb)
  rw [hbit1, hbit2] at hnp
  exact Bool.noConfusion hnp

/-- Aperiodicity of the Fibonacci word `fibWord`. -/
theorem fibWord_not_eventuallyPeriodic : ¬ EventuallyPeriodicOne fibWord := by
  rintro ⟨N, p, hp, hper⟩
  set δ := Int.fract ((p : ℝ) * (1 / φ))
  have hδ_pos : 0 < δ :=
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (fract_nat_mul_inv_phi_ne_zero hp))
  have hδ_lt1 : δ < 1 := Int.fract_lt_one _
  have hmech : ∀ j : ℕ, fibWord j = decide (Int.fract (((j + 1 : ℕ) : ℝ) * (1 / φ)) < 1 - 1 / φ) := by
    intro j
    rw [fibWord_eq_mechFib]
    unfold mechFib
    have hdiv1 : ((j + 1 : ℕ) : ℝ) / φ = ((j + 1 : ℕ) : ℝ) * (1 / φ) := by ring
    have hdiv2 : ((j + 2 : ℕ) : ℝ) / φ = ((j + 1 : ℕ) : ℝ) * (1 / φ) + 1 / φ := by
      push_cast; ring
    rw [hdiv1, hdiv2]
    set x := ((j + 1 : ℕ) : ℝ) * (1 / φ)
    have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
    have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hf1 : Int.fract x < 1 := Int.fract_lt_one x
    by_cases hlt : Int.fract x < 1 - 1 / φ
    · have hfl : ⌊x + 1 / φ⌋ = ⌊x⌋ := by
        rw [Int.floor_eq_iff]; constructor <;> linarith [inv_phi_pos]
      rw [decide_eq_true hfl, decide_eq_true hlt]
    · have hfl : ⌊x + 1 / φ⌋ = ⌊x⌋ + 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [inv_phi_lt_one]
      have hne : ⌊x + 1 / φ⌋ ≠ ⌊x⌋ := by omega
      rw [decide_eq_false hne, decide_eq_false hlt]
  set c : ℝ := 1 - 1 / φ
  have hc0 : 0 < c := by dsimp [c]; linarith [inv_phi_lt_one]
  have hc1 : c < 1 := by dsimp [c]; linarith [inv_phi_pos]
  have hc_half : c < 1 / 2 := by
    dsimp [c]
    rw [inv_phi]
    unfold φ
    linarith [two_lt_sqrt5]
  have hex_int : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ y : ℝ, a < y → y < b → (y < c) ≠ (Int.fract (y + δ) < c) := by
    by_cases hle : δ ≤ c
    · refine ⟨c - δ, c, by linarith, by linarith, le_of_lt hc1, ?_⟩
      intro y hya hyb
      have hfr : Int.fract (y + δ) = y + δ := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
      intro heq
      have h1 : y < c := hyb
      have h2 : ¬ (y + δ < c) := by linarith
      rw [hfr] at heq
      exact h2 (heq.mp h1)
    · refine ⟨0, min c (1 - δ), le_refl _, lt_min hc0 (by linarith),
              le_trans (min_le_left _ _) (le_of_lt hc1), ?_⟩
      intro y hya hyb
      have hyc : y < c := lt_of_lt_of_le hyb (min_le_left _ _)
      have hyd : y + δ < 1 := by linarith [lt_of_lt_of_le hyb (min_le_right _ _)]
      have hfr : Int.fract (y + δ) = y + δ := by
        rw [Int.fract_eq_iff]; exact ⟨by linarith, hyd, ⟨0, by simp⟩⟩
      rw [hfr]
      intro heq
      have h2 : ¬ (y + δ < c) := by linarith
      exact h2 (heq.mp hyc)
  rcases hex_int with ⟨a, b, ha, hab, hb, hsep⟩
  rcases uniform_kronecker_dense (1 / φ) (fun _ hd => fract_nat_mul_inv_phi_ne_zero hd)
      a b ha hab hb with ⟨_, hdens⟩
  rcases hdens (((N + 1 : ℕ) : ℝ) * (1 / φ)) with ⟨k, _, hka, hkb⟩
  have hnp := hper (N + k) (by omega)
  rw [hmech, hmech] at hnp
  have hy1 : Int.fract (((N + k + 1 : ℕ) : ℝ) * (1 / φ)) =
      Int.fract (((N + 1 : ℕ) : ℝ) * (1 / φ) + (k : ℝ) * (1 / φ)) := by
    congr 1; push_cast; ring
  have hy2 : Int.fract (((N + k + p + 1 : ℕ) : ℝ) * (1 / φ)) =
      Int.fract (Int.fract (((N + 1 : ℕ) : ℝ) * (1 / φ) + (k : ℝ) * (1 / φ)) + δ) := by
    rw [fract_fract_add, fract_add_fract]
    congr 1; push_cast; ring
  rw [hy1, hy2] at hnp
  have heq_p : (Int.fract (((N + 1 : ℕ) : ℝ) * (1 / φ) + (k : ℝ) * (1 / φ)) < c) =
      (Int.fract (Int.fract (((N + 1 : ℕ) : ℝ) * (1 / φ) + (k : ℝ) * (1 / φ)) + δ) < c) := by
    have := congrArg (· = true) hnp
    simp only [decide_eq_true_eq] at this
    exact this.symm
  exact hsep _ hka hkb heq_p

/-! ### Factor Complexity `|Fact_n(r)| = 2n` (`n ≥ 1`, Du et al. Theorem 43) -/

/-- The finite set of length-`n` factors of an infinite binary word `x`. -/
noncomputable def factorsOfLen (x : ℕ → Bool) (n : ℕ) : Finset (List Bool) :=
  @Finset.filter (List Bool) (IsFactorOne x) (Classical.decPred _)
    (Finset.univ.image (fun f : Fin n → Bool => List.ofFn f))

/-- Factor complexity `p_x(n) = |Fact_n(x)|`. -/
noncomputable def factorComplexity (x : ℕ → Bool) (n : ℕ) : ℕ :=
  (factorsOfLen x n).card

theorem mem_factorsOfLen_iff (x : ℕ → Bool) (n : ℕ) (w : List Bool) :
    w ∈ factorsOfLen x n ↔ w.length = n ∧ IsFactorOne x w := by
  classical
  unfold factorsOfLen
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hfac⟩
    exact ⟨List.length_ofFn, hfac⟩
  · rintro ⟨rfl, hfac⟩
    refine ⟨⟨fun k => w[k.val]'k.isLt, Finset.mem_univ _, ?_⟩, hfac⟩
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp

theorem factorComplexity_zero (x : ℕ → Bool) : factorComplexity x 0 = 1 := by
  have heq : factorsOfLen x 0 = {[]} := by
    ext w
    rw [mem_factorsOfLen_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl; exact ⟨rfl, ⟨0, rfl⟩⟩
  unfold factorComplexity
  rw [heq, Finset.card_singleton]

/-- Morse–Hedlund lower bound: any aperiodic binary word has `p_x(n) ≥ n + 1` for all `n`. -/
theorem morse_hedlund_lower (x : ℕ → Bool) (haper : ¬ EventuallyPeriodicOne x) (n : ℕ) :
    n + 1 ≤ factorComplexity x n := by
  induction n with
  | zero => rw [factorComplexity_zero]
  | succ n ih =>
    by_contra hlt
    have hle : factorComplexity x (n + 1) ≤ factorComplexity x n := by omega
    -- Projection `List.take n` maps `factorsOfLen x (n + 1)` onto `factorsOfLen x n`
    have hmaps : ∀ w ∈ factorsOfLen x (n + 1), w.take n ∈ factorsOfLen x n := by
      intro w hw
      rw [mem_factorsOfLen_iff] at hw ⊢
      rcases hw with ⟨hlen, ⟨i, hi⟩⟩
      refine ⟨by simp [hlen], ⟨i, ?_⟩⟩
      have h1 := congrArg (List.take n) hi
      have htake : (sliceOne x i (n + 1)).take n = sliceOne x i n := by
        rw [sliceOne_succ, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [hlen, htake] at h1
      simpa [hlen] using h1
    have hsurj : (factorsOfLen x (n + 1)).image (List.take n) = factorsOfLen x n := by
      apply Finset.Subset.antisymm
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        exact hmaps w hw
      · intro u hu
        rw [mem_factorsOfLen_iff] at hu
        rcases hu with ⟨hlen, ⟨i, hi⟩⟩
        rw [Finset.mem_image]
        refine ⟨sliceOne x i (n + 1), ?_, ?_⟩
        · rw [mem_factorsOfLen_iff]
          exact ⟨sliceOne_length _ _ _, ⟨i, by simp⟩⟩
        · rw [sliceOne_succ, List.take_append_of_le_length (by simp),
              List.take_of_length_le (by simp), ← hlen, hi]
    have hcard_eq : ((factorsOfLen x (n + 1)).image (List.take n)).card =
        (factorsOfLen x (n + 1)).card := by
      have h1 : (factorsOfLen x n).card ≤ (factorsOfLen x (n + 1)).card := by
        rw [← hsurj]; exact Finset.card_image_le
      have h2 : (factorsOfLen x (n + 1)).card ≤ (factorsOfLen x n).card := hle
      rw [hsurj]; omega
    have hinj : Set.InjOn (List.take n) (factorsOfLen x (n + 1) : Set (List Bool)) :=
      Finset.injOn_of_card_image_eq hcard_eq
    -- Unique right extension for every length-n factor
    have huniq : ∀ i j : ℕ, sliceOne x i n = sliceOne x j n → x (i + n) = x (j + n) := by
      intro i j hij
      have hi_mem : sliceOne x i (n + 1) ∈ factorsOfLen x (n + 1) := by
        rw [mem_factorsOfLen_iff]; exact ⟨sliceOne_length _ _ _, ⟨i, by simp⟩⟩
      have hj_mem : sliceOne x j (n + 1) ∈ factorsOfLen x (n + 1) := by
        rw [mem_factorsOfLen_iff]; exact ⟨sliceOne_length _ _ _, ⟨j, by simp⟩⟩
      have htk : (sliceOne x i (n + 1)).take n = (sliceOne x j (n + 1)).take n := by
        rw [sliceOne_succ, sliceOne_succ,
            List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
            List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), hij]
      have heq := hinj hi_mem hj_mem htk
      have hget := (sliceOne_eq_iff x i (sliceOne x j (n + 1))).mp (by simpa using heq) n (by simp)
      simpa [sliceOne_getElem x j (n + 1) n (Nat.lt_succ_self n)] using hget
    -- Pigeonhole on the first `factorComplexity x n + 1` length-n factors
    let K := factorComplexity x n
    let g (i : Fin (K + 1)) : { w // w ∈ factorsOfLen x n } :=
      ⟨sliceOne x i.val n, by rw [mem_factorsOfLen_iff]; exact ⟨sliceOne_length _ _ _, ⟨i.val, by simp⟩⟩⟩
    have hcard : Fintype.card { w // w ∈ factorsOfLen x n } < Fintype.card (Fin (K + 1)) := by
      simp [K, factorComplexity]
    rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨i₁, i₂, hne, hgeq⟩
    have hpair : ∃ a b : ℕ, a < b ∧ sliceOne x a n = sliceOne x b n := by
      have heq : sliceOne x i₁.val n = sliceOne x i₂.val n := congrArg Subtype.val hgeq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
      · exact ⟨i₁.val, i₂.val, h1, heq⟩
      · exact ⟨i₂.val, i₁.val, h2, heq.symm⟩
    rcases hpair with ⟨a, b, hab, heq0⟩
    have hshift_eq : ∀ t : ℕ, sliceOne x (a + t) n = sliceOne x (b + t) n := by
      intro t
      induction t with
      | zero => simpa using heq0
      | succ t iht =>
        have hnext := huniq (a + t) (b + t) iht
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          have hkn : k < n := by simpa using hk1
          rw [sliceOne_getElem _ (a + (t + 1)) n k hkn,
              sliceOne_getElem _ (b + (t + 1)) n k hkn]
          by_cases hlast : k + 1 = n
          · have ha1 : a + (t + 1) + k = a + t + n := by omega
            have hb1 : b + (t + 1) + k = b + t + n := by omega
            rw [ha1, hb1, hnext]
          · have hlt' : k + 1 < n := by omega
            have hget := (sliceOne_eq_iff x (a + t) (sliceOne x (b + t) n)).mp
              (by simpa using iht) (k + 1) (by simpa using hlt')
            rw [sliceOne_getElem x (b + t) n (k + 1) hlt'] at hget
            have ha1 : a + (t + 1) + k = a + t + (k + 1) := by omega
            have hb1 : b + (t + 1) + k = b + t + (k + 1) := by omega
            rw [ha1, hb1, hget]
    apply haper
    refine ⟨a, b - a, by omega, ?_⟩
    intro m hm
    cases n with
    | zero =>
      -- n = 0 already gave factorComplexity x 1 ≤ 1, i.e., x is constant
      have := huniq m (m + (b - a)) (by simp)
      simpa using this.symm
    | succ n' =>
      have h := hshift_eq (m - a)
      have h0 := (sliceOne_eq_iff x (a + (m - a)) (sliceOne x (b + (m - a)) (n' + 1))).mp
        (by simpa using h) 0 (by simp)
      rw [sliceOne_getElem x (b + (m - a)) (n' + 1) 0 (by omega)] at h0
      have ha' : a + (m - a) + 0 = m := by omega
      have hb' : b + (m - a) + 0 = m + (b - a) := by omega
      rw [ha', hb'] at h0
      exact h0.symm

/-- Exact Sturmian factor complexity of `fibWord`: `p_f(m) = m + 1` for all `m : ℕ`. -/
theorem fibWord_factor_complexity (m : ℕ) : factorComplexity fibWord m = m + 1 := by
  apply le_antisymm _ (morse_hedlund_lower fibWord fibWord_not_eventuallyPeriodic m)
  -- Upper bound via rank among the `≤ m` interior cut points `Int.fract (-t / φ)` (`1 ≤ t ≤ m`)
  let cuts : Finset ℝ := (Finset.Icc 1 m).image (fun t : ℕ => Int.fract (-(t : ℝ) / φ))
  have hcuts_card : cuts.card ≤ m := by
    calc
      cuts.card ≤ (Finset.Icc 1 m).card := Finset.card_image_le
      _ = m := by simp
  let rank (i : ℕ) : Fin (cuts.card + 1) :=
    ⟨(cuts.filter (· < Int.fract (((i + 1 : ℕ) : ℝ) / φ))).card,
      Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  have hnot_mem : ∀ i : ℕ, Int.fract (((i + 1 : ℕ) : ℝ) / φ) ∉ cuts := by
    intro i hmem
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hdiff : Int.fract (((i + 1 + t : ℕ) : ℝ) / φ) = 0 := by
      have hadd : ((i + 1 + t : ℕ) : ℝ) / φ = ((i + 1 : ℕ) : ℝ) / φ - (-(t : ℝ) / φ) := by
        push_cast; ring
      rw [hadd]
      have h1 := Int.floor_add_fract (((i + 1 : ℕ) : ℝ) / φ)
      have h2 := Int.floor_add_fract (-(t : ℝ) / φ)
      have hint : ((i + 1 : ℕ) : ℝ) / φ - (-(t : ℝ) / φ) =
          ((⌊((i + 1 : ℕ) : ℝ) / φ⌋ - ⌊-(t : ℝ) / φ⌋ : ℤ) : ℝ) := by
        rw [Int.cast_sub]; linarith
      rw [hint, Int.fract_intCast]
    have hmul : ((i + 1 + t : ℕ) : ℝ) * (1 / φ) = ((i + 1 + t : ℕ) : ℝ) / φ := by ring
    rw [← hmul] at hdiff
    exact fract_nat_mul_inv_phi_ne_zero (by omega) hdiff
  have hrank_det : ∀ i j : ℕ, rank i = rank j → sliceOne fibWord i m = sliceOne fibWord j m := by
    intro i j hreq
    set y₁ := Int.fract (((i + 1 : ℕ) : ℝ) / φ)
    set y₂ := Int.fract (((j + 1 : ℕ) : ℝ) / φ)
    have hfilt_card : (cuts.filter (· < y₁)).card = (cuts.filter (· < y₂)).card :=
      congrArg Fin.val hreq
    have hno_between : ∀ t : ℕ, 1 ≤ t → t ≤ m →
        ⌊y₁ + (t : ℝ) / φ⌋ = ⌊y₂ + (t : ℝ) / φ⌋ := by
      have hsym : ∀ (a b : ℝ), (cuts.filter (· < a)).card = (cuts.filter (· < b)).card →
          a ≤ b → b ∉ cuts → 0 < a → b < 1 →
          ∀ t : ℕ, 1 ≤ t → t ≤ m → ⌊a + (t : ℝ) / φ⌋ = ⌊b + (t : ℝ) / φ⌋ := by
        intro a b hce hab hb_not ha0 hb1 t ht1 htm
        have hsub : cuts.filter (· < a) ⊆ cuts.filter (· < b) := by
          intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_of_lt_of_le hz.2 hab⟩
        have hfeq : cuts.filter (· < a) = cuts.filter (· < b) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        by_contra hne
        have hle : ⌊a + (t : ℝ) / φ⌋ ≤ ⌊b + (t : ℝ) / φ⌋ := Int.floor_mono (by linarith)
        have hlt : ⌊a + (t : ℝ) / φ⌋ < ⌊b + (t : ℝ) / φ⌋ := lt_of_le_of_ne hle hne
        set q : ℤ := ⌊b + (t : ℝ) / φ⌋
        have hq1 : a + (t : ℝ) / φ < (q : ℝ) := by
          have := Int.lt_floor_add_one (a + (t : ℝ) / φ)
          have hqge : (⌊a + (t : ℝ) / φ⌋ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
          linarith
        have hq2 : (q : ℝ) ≤ b + (t : ℝ) / φ := Int.floor_le _
        set c := (q : ℝ) - (t : ℝ) / φ
        have hc_eq : c = Int.fract (-(t : ℝ) / φ) := by
          symm
          rw [Int.fract_eq_iff]
          exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith,
                 ⟨-q, by dsimp [c]; push_cast; ring⟩⟩
        have hc_mem : c ∈ cuts := by
          rw [hc_eq]
          exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, htm⟩, rfl⟩
        have hc_lt_b : c < b := lt_of_le_of_ne (by dsimp [c]; linarith)
          (fun h => hb_not (h ▸ hc_mem))
        have hc_in_b : c ∈ cuts.filter (· < b) := Finset.mem_filter.mpr ⟨hc_mem, hc_lt_b⟩
        rw [← hfeq, Finset.mem_filter] at hc_in_b
        have : a < c := by dsimp [c]; linarith
        linarith [hc_in_b.2]
      have hy1_pos : 0 < y₁ := lt_of_le_of_ne (Int.fract_nonneg _)
        (Ne.symm (by
          have hmul : ((i + 1 : ℕ) : ℝ) / φ = ((i + 1 : ℕ) : ℝ) * (1 / φ) := by ring
          dsimp [y₁]; rw [hmul]; exact fract_nat_mul_inv_phi_ne_zero (by omega)))
      have hy2_pos : 0 < y₂ := lt_of_le_of_ne (Int.fract_nonneg _)
        (Ne.symm (by
          have hmul : ((j + 1 : ℕ) : ℝ) / φ = ((j + 1 : ℕ) : ℝ) * (1 / φ) := by ring
          dsimp [y₂]; rw [hmul]; exact fract_nat_mul_inv_phi_ne_zero (by omega)))
      intro t ht1 htm
      rcases le_total y₁ y₂ with hle | hle
      · exact hsym y₁ y₂ hfilt_card hle (hnot_mem j) hy1_pos (Int.fract_lt_one _) t ht1 htm
      · exact (hsym y₂ y₁ hfilt_card.symm hle (hnot_mem i) hy2_pos (Int.fract_lt_one _) t ht1 htm).symm
    have hfl0 : ∀ y : ℝ, 0 ≤ y → y < 1 → ⌊y + (0 : ℕ) / φ⌋ = 0 := by
      intro y hy0 hy1
      simp only [Nat.cast_zero, zero_div, add_zero, Int.floor_eq_iff]
      exact ⟨by norm_num; exact hy0, by norm_num; exact hy1⟩
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hkm : k < m := by simpa using hk1
      rw [sliceOne_getElem _ i m k hkm, sliceOne_getElem _ j m k hkm,
          fibWord_eq_mechFib, fibWord_eq_mechFib]
      unfold mechFib
      have hshift : ∀ (idx t : ℕ), ⌊((idx + t + 1 : ℕ) : ℝ) / φ⌋ =
          ⌊((idx + 1 : ℕ) : ℝ) / φ⌋ + ⌊Int.fract (((idx + 1 : ℕ) : ℝ) / φ) + (t : ℝ) / φ⌋ := by
        intro idx t
        have heq : ((idx + t + 1 : ℕ) : ℝ) / φ =
            ((⌊((idx + 1 : ℕ) : ℝ) / φ⌋ : ℤ) : ℝ) +
            (Int.fract (((idx + 1 : ℕ) : ℝ) / φ) + (t : ℝ) / φ) := by
          have hf := Int.floor_add_fract (((idx + 1 : ℕ) : ℝ) / φ)
          have hdiv : ((idx + t + 1 : ℕ) : ℝ) / φ = ((idx + 1 : ℕ) : ℝ) / φ + (t : ℝ) / φ := by
            push_cast; ring
          linarith
        rw [heq, add_comm, Int.floor_add_intCast, add_comm]
      have hi1 := hshift i k
      have hi2 := hshift i (k + 1)
      have hj1 := hshift j k
      have hj2 := hshift j (k + 1)
      have hck1 : i + k + 2 = i + (k + 1) + 1 := by omega
      have hck2 : j + k + 2 = j + (k + 1) + 1 := by omega
      rw [hck1, hck2, hi1, hi2, hj1, hj2]
      have heq_succ := hno_between (k + 1) (by omega) (by omega)
      have heq_cur : ⌊y₁ + (k : ℝ) / φ⌋ = ⌊y₂ + (k : ℝ) / φ⌋ := by
        cases k with
        | zero =>
          rw [hfl0 y₁ (Int.fract_nonneg _) (Int.fract_lt_one _),
              hfl0 y₂ (Int.fract_nonneg _) (Int.fract_lt_one _)]
        | succ k' => exact hno_between (k' + 1) (by omega) (by omega)
      change decide (⌊((i + 1 : ℕ) : ℝ) / φ⌋ + ⌊y₁ + ((k + 1 : ℕ) : ℝ) / φ⌋ =
                     ⌊((i + 1 : ℕ) : ℝ) / φ⌋ + ⌊y₁ + (k : ℝ) / φ⌋) =
             decide (⌊((j + 1 : ℕ) : ℝ) / φ⌋ + ⌊y₂ + ((k + 1 : ℕ) : ℝ) / φ⌋ =
                     ⌊((j + 1 : ℕ) : ℝ) / φ⌋ + ⌊y₂ + (k : ℝ) / φ⌋)
      rw [heq_succ, heq_cur]
      simp
  -- Map each factor w ∈ factorsOfLen fibWord m to the rank of a witness occurrence
  have hex_i : ∀ w : List Bool, w ∈ factorsOfLen fibWord m → ∃ i : ℕ, sliceOne fibWord i m = w := by
    intro w hw
    rw [mem_factorsOfLen_iff] at hw
    rcases hw with ⟨rfl, ⟨i, hi⟩⟩
    exact ⟨i, hi⟩
  let witness (w : List Bool) : ℕ :=
    if h : w ∈ factorsOfLen fibWord m then Classical.choose (hex_i w h) else 0
  have hinj_rank : Set.InjOn (fun w => rank (witness w)) (factorsOfLen fibWord m : Set (List Bool)) := by
    intro w₁ hw₁ w₂ hw₂ hreq
    have hw₁' : w₁ ∈ factorsOfLen fibWord m := hw₁
    have hw₂' : w₂ ∈ factorsOfLen fibWord m := hw₂
    have h1 : sliceOne fibWord (witness w₁) m = w₁ := by
      simp only [witness, hw₁', ↓reduceDIte]
      exact Classical.choose_spec (hex_i w₁ hw₁')
    have h2 : sliceOne fibWord (witness w₂) m = w₂ := by
      simp only [witness, hw₂', ↓reduceDIte]
      exact Classical.choose_spec (hex_i w₂ hw₂')
    rw [← h1, ← h2]
    exact hrank_det _ _ hreq
  have hcard_le : (factorsOfLen fibWord m).card ≤ Fintype.card (Fin (cuts.card + 1)) := by
    calc
      (factorsOfLen fibWord m).card
          = ((factorsOfLen fibWord m).image (fun w => rank (witness w))).card :=
            (Finset.card_image_of_injOn hinj_rank).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin (cuts.card + 1)) := rfl
  simp only [Fintype.card_fin] at hcard_le
  unfold factorComplexity
  omega

/-- Finite equality-difference list `E(w)` of length `w.length - 1`. -/
def eqDiffList : List Bool → List Bool
  | [] => []
  | [_] => []
  | a :: b :: rest => (a == b) :: eqDiffList (b :: rest)

/-- Inverse decoding of `(firstBit, E(w))` back to `w`. -/
def decodeEqDiff : Bool → List Bool → List Bool
  | b, [] => [b]
  | b, d :: ds => b :: decodeEqDiff (if d then b else !b) ds

theorem eqDiffList_length (w : List Bool) : (eqDiffList w).length = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w' =>
      simp only [eqDiffList, List.length_cons] at ih ⊢
      omega

theorem decodeEqDiff_length (b : Bool) (ds : List Bool) :
    (decodeEqDiff b ds).length = ds.length + 1 := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih => simp [decodeEqDiff, ih]

theorem eqDiffList_decodeEqDiff (b : Bool) (ds : List Bool) :
    eqDiffList (decodeEqDiff b ds) = ds := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil =>
      cases b <;> cases d <;> rfl
    | cons d' ds' =>
      have hstep : (b == if d then b else !b) = d := by cases b <;> cases d <;> rfl
      simp only [decodeEqDiff, eqDiffList, hstep]
      exact congrArg (d :: ·) (ih (if d then b else !b))

theorem decodeEqDiff_eqDiffList (a : Bool) (w : List Bool) :
    decodeEqDiff a (eqDiffList (a :: w)) = a :: w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    have hstep : (if (a == b) then a else !a) = b := by cases a <;> cases b <;> rfl
    simp only [eqDiffList, decodeEqDiff, hstep]
    exact congrArg (a :: ·) (ih b)

theorem eqDiffList_compWord (w : List Bool) :
    eqDiffList (compWord w) = eqDiffList w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w' =>
      have h : ((!a) == (!b)) = (a == b) := by cases a <;> cases b <;> rfl
      simp only [compWord_cons, eqDiffList, h]
      exact congrArg ((a == b) :: ·) ih

theorem eqDiffList_sliceOne (x : ℕ → Bool) (i n : ℕ) :
    eqDiffList (sliceOne x i (n + 1)) = sliceOne (eqDiff x) i n := by
  have hcons : ∀ (j m : ℕ), sliceOne x j (m + 1) = x j :: sliceOne x (j + 1) m := by
    intro j m
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      cases k with
      | zero => simp [sliceOne]
      | succ k' =>
        have hk' : k' < m := by simp at hk1; omega
        simp only [List.getElem_cons_succ, sliceOne_getElem x (j + 1) m k' hk']
        rw [sliceOne_getElem x j (m + 1) (k' + 1) (by omega)]
        congr 1; omega
  induction n generalizing i with
  | zero =>
    simp [sliceOne, eqDiffList]
  | succ n ih =>
    rw [hcons i (n + 1), hcons (i + 1) n]
    simp only [eqDiffList]
    rw [← hcons (i + 1) n, ih (i + 1)]
    have hcons' : sliceOne (eqDiff x) i (n + 1) = eqDiff x i :: sliceOne (eqDiff x) (i + 1) n := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        cases k with
        | zero => simp [sliceOne]
        | succ k' =>
          have hk' : k' < n := by simp at hk1; omega
          simp only [List.getElem_cons_succ, sliceOne_getElem (eqDiff x) (i + 1) n k' hk']
          rw [sliceOne_getElem (eqDiff x) i (n + 1) (k' + 1) (by omega)]
          congr 1; omega
    rw [hcons']
    rfl

/-- **Du–Mousavi–Schaeffer–Shallit Theorem 43 (proved unconditionally):**
The Rote–Fibonacci word `r` has exact factor complexity `p_r(n) = 2 * n` for all `n ≥ 1`. -/
theorem roteFib_factor_complexity {n : ℕ} (hn : 1 ≤ n) :
    factorComplexity roteFib n = 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let pairSet : Finset (Bool × List Bool) :=
    (Finset.univ : Finset Bool) ×ˢ factorsOfLen fibWord m
  let dec (p : Bool × List Bool) : List Bool := decodeEqDiff p.1 p.2
  have hbij : pairSet.image dec = factorsOfLen roteFib (m + 1) := by
    apply Finset.Subset.antisymm
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨b, v⟩, hp, rfl⟩
      rw [Finset.mem_product] at hp
      have hv := (mem_factorsOfLen_iff fibWord m v).mp hp.2
      rcases hv with ⟨hvlen, ⟨i, hi⟩⟩
      have hi_w : sliceOne (eqDiff wGrf) i m = v := by
        rw [hvlen] at hi
        rw [← hi]
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          have hkm : k < m := by simpa using hk1
          rw [sliceOne_getElem _ i m k hkm, sliceOne_getElem _ i m k hkm, eqDiff_wGrf_eq_fibWord]
      let u0 := sliceOne wGrf i (m + 1)
      have hu0_r : IsFactorOne roteFib u0 :=
        (wGrf_hasSameFactors_roteFib u0).mp ⟨i, by simp [u0]⟩
      have hu0_comp : IsFactorOne roteFib (compWord u0) :=
        (roteFib_factors_closed_comp u0).mp hu0_r
      have hu0_ed : eqDiffList u0 = v := by
        dsimp [u0]; rw [eqDiffList_sliceOne, hi_w]
      have hu0_ne : u0 ≠ [] := by
        intro h; have := congrArg List.length h; simp [u0] at this
      cases hu0_eq : u0 with
      | nil => exact absurd hu0_eq hu0_ne
      | cons a rest =>
        rw [hu0_eq] at hu0_r hu0_comp hu0_ed
        rw [mem_factorsOfLen_iff]
        refine ⟨by simp [dec, decodeEqDiff_length, hvlen], ?_⟩
        by_cases hba : b = a
        · subst hba
          have hdec : decodeEqDiff b v = b :: rest := by
            rw [← hu0_ed]; exact decodeEqDiff_eqDiffList b rest
          simpa [dec, hdec] using hu0_r
        · have hba' : b = !a := by cases a <;> cases b <;> simp at hba ⊢
          subst hba'
          have hdec : decodeEqDiff (!a) v = compWord (a :: rest) := by
            rw [← hu0_ed, ← eqDiffList_compWord (a :: rest), compWord_cons]
            exact decodeEqDiff_eqDiffList (!a) (compWord rest)
          simpa [dec, hdec] using hu0_comp
    · intro u hu
      rw [mem_factorsOfLen_iff] at hu
      rcases hu with ⟨hulen, ⟨i, hi⟩⟩
      cases hu_eq : u with
      | nil => rw [hu_eq] at hulen; simp at hulen
      | cons a rest =>
        rw [Finset.mem_image]
        refine ⟨⟨a, eqDiffList (a :: rest)⟩, ?_, ?_⟩
        · rw [Finset.mem_product]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [mem_factorsOfLen_iff]
          refine ⟨by rw [eqDiffList_length, ← hu_eq, hulen]; omega, ?_⟩
          refine ⟨i + 1, ?_⟩
          have hlen_ed : (eqDiffList (a :: rest)).length = m := by
            rw [eqDiffList_length, ← hu_eq, hulen]; omega
          rw [hlen_ed]
          have hed : eqDiffList (sliceOne roteFib i (m + 1)) = eqDiffList (a :: rest) := by
            rw [← hu_eq, ← hulen, hi]
          rw [eqDiffList_sliceOne] at hed
          rw [← hed]
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            have hkm : k < m := by simpa using hk1
            rw [sliceOne_getElem _ (i + 1) m k hkm, sliceOne_getElem _ i m k hkm,
                roteFib_eqDiff_eq_fibWord_succ]
            congr 1; omega
        · exact decodeEqDiff_eqDiffList a rest
  have hinj : Set.InjOn dec (pairSet : Set (Bool × List Bool)) := by
    intro ⟨b₁, v₁⟩ _ ⟨b₂, v₂⟩ _ heq
    have h1 : b₁ = b₂ := by
      cases v₁ <;> cases v₂ <;> simp [dec, decodeEqDiff] at heq <;> first | exact heq | exact heq.1
    have h2 : v₁ = v₂ := by
      have := congrArg eqDiffList heq
      simpa [dec, eqDiffList_decodeEqDiff] using this
    exact Prod.ext h1 h2
  unfold factorComplexity
  rw [← hbij, Finset.card_image_of_injOn hinj]
  dsimp [pairSet]
  rw [Finset.card_product]
  change 2 * factorComplexity fibWord m = 2 * (m + 1)
  rw [fibWord_factor_complexity]

/-! ### Unconditional `2 + φ` Critical-Exponent Lower Bound for `roteFib` -/

/-- A finite word `w` has period `p` (`1 ≤ p`, `w[i + p] = w[i]` whenever `i + p < w.length`). -/
def IsPeriod {α : Type*} (w : List α) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ i : ℕ, (hi : i + p < w.length) → w[i + p]'hi = w[i]'(by omega)

theorem fib_div_phi_approx (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) / φ - (Nat.fib n : ℝ) = (-1 : ℝ) ^ n / φ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfib : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    have hphi_ne : φ ≠ 0 := ne_of_gt phi_pos
    have hstep : (1 / φ - 1 : ℝ) = -1 / φ ^ 2 := by
      field_simp [hphi_ne]
      nlinarith [phi_sq]
    calc
      (Nat.fib (n + 2) : ℝ) / φ - (Nat.fib (n + 1) : ℝ)
          = ((Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ)) / φ - (Nat.fib (n + 1) : ℝ) := by rw [hfib]
      _ = (Nat.fib (n + 1) : ℝ) * (1 / φ - 1) + (Nat.fib n : ℝ) / φ := by ring
      _ = (Nat.fib (n + 1) : ℝ) * (-1 / φ ^ 2) + (Nat.fib n : ℝ) / φ := by rw [hstep]
      _ = (-1 / φ) * ((Nat.fib (n + 1) : ℝ) / φ - (Nat.fib n : ℝ)) := by ring
      _ = (-1 / φ) * ((-1 : ℝ) ^ n / φ ^ (n + 1)) := by rw [ih]
      _ = (-1 : ℝ) ^ (n + 1) / φ ^ (n + 2) := by
        rw [pow_succ (-1 : ℝ), pow_succ φ]; ring

theorem fib_binet_real (n : ℕ) :
    (Nat.fib n : ℝ) * Real.sqrt 5 = φ ^ n - (-1 / φ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one]
      have h1 : (-1 : ℝ) / φ = 1 - φ := by
        have h2 : (-1 : ℝ) / φ = -(1 / φ) := by ring
        linarith [inv_phi]
      rw [h1]
      unfold φ; ring
    | k + 2 =>
      have hfib : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hneg_sq : (-1 / φ) ^ 2 = (-1 / φ) + 1 := by
        have h1 : (-1 : ℝ) / φ = 1 - φ := by
          have h2 : (-1 : ℝ) / φ = -(1 / φ) := by ring
          linarith [inv_phi]
        rw [h1]; nlinarith [phi_sq]
      calc
        (Nat.fib (k + 2) : ℝ) * Real.sqrt 5
            = (Nat.fib (k + 1) : ℝ) * Real.sqrt 5 + (Nat.fib k : ℝ) * Real.sqrt 5 := by
                rw [hfib]; ring
        _ = (φ ^ (k + 1) - (-1 / φ) ^ (k + 1)) + (φ ^ k - (-1 / φ) ^ k) := by rw [ih1, ih0]
        _ = φ ^ k * (φ + 1) - (-1 / φ) ^ k * ((-1 / φ) + 1) := by
              rw [pow_succ φ, pow_succ (-1 / φ)]; ring
        _ = φ ^ k * φ ^ 2 - (-1 / φ) ^ k * (-1 / φ) ^ 2 := by rw [← phi_sq, ← hneg_sq]
        _ = φ ^ (k + 2) - (-1 / φ) ^ (k + 2) := by rw [← pow_add, ← pow_add]

theorem two_dvd_fib_three_mul (k : ℕ) : 2 ∣ Nat.fib (3 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h1, Nat.fib_add_two, Nat.fib_add_two]
    rcases ih with ⟨m, hm⟩
    refine ⟨Nat.fib (3 * k + 1) + m, ?_⟩
    omega

theorem fib_ge_pred (n : ℕ) (hn : 4 ≤ n) : n - 1 ≤ Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => omega
    | 4 => decide
    | 5 => decide
    | k + 6 =>
      have h1 := ih (k + 5) (by omega) (by omega)
      have h2 := ih (k + 4) (by omega) (by omega)
      have hf : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
      omega

/-- Starting at index `F_{6k+5} - 1`, the length-`F_{6k+4} + F_{6k+6} - 1` factor of `roteFib`
has period `F_{6k+4}`. -/
theorem roteFib_fib_power (k : ℕ) :
    let m := 6 * k + 4
    let u := sliceOne roteFib (Nat.fib (m + 1) - 1) (Nat.fib m + Nat.fib (m + 2) - 1)
    IsFactorOne roteFib u ∧ IsPeriod u (Nat.fib m) := by
  intro m u
  have hm_ge4 : 4 ≤ m := by omega
  have hFm_pos : 1 ≤ Nat.fib m := by have := fib_ge_pred m hm_ge4; omega
  have hFm1_pos : 1 ≤ Nat.fib (m + 1) := by have := fib_ge_pred (m + 1) (by omega); omega
  have hFm2_pos : 1 ≤ Nat.fib (m + 2) := by have := fib_ge_pred (m + 2) (by omega); omega
  have hfac : IsFactorOne roteFib u := ⟨Nat.fib (m + 1) - 1, by simp [u]⟩
  refine ⟨hfac, hFm_pos, ?_⟩
  intro s hs
  have hulen : u.length = Nat.fib m + Nat.fib (m + 2) - 1 := sliceOne_length _ _ _
  have hs_lt : s + Nat.fib m < Nat.fib m + Nat.fib (m + 2) - 1 := by omega
  have ht_pos : 1 ≤ s + 1 := by omega
  have ht_lt : s + 1 < Nat.fib (m + 2) := by omega
  rw [sliceOne_getElem roteFib _ _ (s + Nat.fib m) hs_lt,
      sliceOne_getElem roteFib _ _ s (by omega)]
  unfold roteFib
  set t : ℕ := s + 1
  have hidx1 : Nat.fib (m + 1) - 1 + s + 2 = Nat.fib (m + 1) + t := by omega
  have hidx2 : Nat.fib (m + 1) - 1 + (s + Nat.fib m) + 2 = Nat.fib (m + 2) + t := by
    have hf : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    omega
  rw [hidx1, hidx2]
  -- Decompose (F_{m+1} + t)/φ and (F_{m+2} + t)/φ via fib_div_phi_approx
  have hm_even : Even m := ⟨3 * k + 2, by omega⟩
  have hm1_odd : Odd (m + 1) := ⟨3 * k + 2, by omega⟩
  have hm2_even : Even (m + 2) := ⟨3 * k + 3, by omega⟩
  have happrox1 : (Nat.fib (m + 1) : ℝ) / φ = (Nat.fib m : ℝ) + 1 / φ ^ (m + 1) := by
    have h := fib_div_phi_approx m
    rw [hm_even.neg_one_pow] at h
    linarith
  have happrox2 : (Nat.fib (m + 2) : ℝ) / φ = (Nat.fib (m + 1) : ℝ) - 1 / φ ^ (m + 2) := by
    have h := fib_div_phi_approx (m + 1)
    rw [hm1_odd.neg_one_pow] at h
    have hneg : (-1 : ℝ) / φ ^ (m + 2) = -(1 / φ ^ (m + 2)) := by ring
    linarith
  have hfl_eq1 : ⌊((Nat.fib (m + 1) + t : ℕ) : ℝ) / φ⌋ =
      (Nat.fib m : ℤ) + ⌊(t : ℝ) / φ + 1 / φ ^ (m + 1)⌋ := by
    have heq : ((Nat.fib (m + 1) + t : ℕ) : ℝ) / φ =
        ((t : ℝ) / φ + 1 / φ ^ (m + 1)) + ((Nat.fib m : ℤ) : ℝ) := by
      push_cast; linarith [add_div (Nat.fib (m + 1) : ℝ) (t : ℝ) φ]
    rw [heq, Int.floor_add_intCast]; ring
  have hfl_eq2 : ⌊((Nat.fib (m + 2) + t : ℕ) : ℝ) / φ⌋ =
      (Nat.fib (m + 1) : ℤ) + ⌊(t : ℝ) / φ - 1 / φ ^ (m + 2)⌋ := by
    have heq : ((Nat.fib (m + 2) + t : ℕ) : ℝ) / φ =
        ((t : ℝ) / φ - 1 / φ ^ (m + 2)) + ((Nat.fib (m + 1) : ℤ) : ℝ) := by
      push_cast; linarith [add_div (Nat.fib (m + 2) : ℝ) (t : ℝ) φ]
    rw [heq, Int.floor_add_intCast]; ring
  -- Key Diophantine step: the two shifted floors are EQUAL (D = q F_{m+2} - t F_{m+1} ∈ (-1, 1) ⇒ D = 0)
  have hsame_fl : ⌊(t : ℝ) / φ - 1 / φ ^ (m + 2)⌋ = ⌊(t : ℝ) / φ + 1 / φ ^ (m + 1)⌋ := by
    have hle : ⌊(t : ℝ) / φ - 1 / φ ^ (m + 2)⌋ ≤ ⌊(t : ℝ) / φ + 1 / φ ^ (m + 1)⌋ := by
      apply Int.floor_mono
      have h1 : 0 < 1 / φ ^ (m + 2) := by positivity [phi_pos]
      have h2 : 0 < 1 / φ ^ (m + 1) := by positivity [phi_pos]
      linarith
    by_contra hne
    have hlt : ⌊(t : ℝ) / φ - 1 / φ ^ (m + 2)⌋ < ⌊(t : ℝ) / φ + 1 / φ ^ (m + 1)⌋ :=
      lt_of_le_of_ne hle hne
    set q : ℤ := ⌊(t : ℝ) / φ + 1 / φ ^ (m + 1)⌋
    have hq_gt : (t : ℝ) / φ - 1 / φ ^ (m + 2) < (q : ℝ) := by
      have h1 := Int.lt_floor_add_one ((t : ℝ) / φ - 1 / φ ^ (m + 2))
      have h2 : (⌊(t : ℝ) / φ - 1 / φ ^ (m + 2)⌋ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
      linarith
    have hq_le : (q : ℝ) ≤ (t : ℝ) / φ + 1 / φ ^ (m + 1) := Int.floor_le _
    set D : ℤ := q * (Nat.fib (m + 2) : ℤ) - (t : ℤ) * (Nat.fib (m + 1) : ℤ)
    have hD_real : (D : ℝ) = (Nat.fib (m + 2) : ℝ) * ((q : ℝ) - (t : ℝ) / φ) -
        (t : ℝ) / φ ^ (m + 2) := by
      dsimp [D]; push_cast
      have hsub : (Nat.fib (m + 1) : ℝ) = (Nat.fib (m + 2) : ℝ) / φ + 1 / φ ^ (m + 2) := by
        linarith
      rw [hsub]; ring
    -- Binet bound: F_{m+2} * √5 < φ^{m+2} (since m + 2 is even!)
    have hF_lt : (Nat.fib (m + 2) : ℝ) * Real.sqrt 5 < φ ^ (m + 2) := by
      have hb := fib_binet_real (m + 2)
      have hneg_pos : 0 < (-1 / φ) ^ (m + 2) := by
        have : (-1 / φ) ^ (m + 2) = (1 / φ) ^ (m + 2) := by
          rw [show (-1 / φ : ℝ) = (-1) * (1 / φ) by ring, mul_pow, hm2_even.neg_one_pow, one_mul]
        rw [this]; positivity [inv_phi_pos]
      linarith
    have hpow_pos : 0 < φ ^ (m + 2) := by positivity [phi_pos]
    have hF_div : (Nat.fib (m + 2) : ℝ) / φ ^ (m + 2) < 1 / Real.sqrt 5 := by
      rw [div_lt_div_iff₀ hpow_pos sqrt5_pos]
      linarith
    have hD_gt : (-1 : ℝ) < (D : ℝ) := by
      have ht_le : (t : ℝ) < (Nat.fib (m + 2) : ℝ) := by exact_mod_cast ht_lt
      have h1 : -((Nat.fib (m + 2) : ℝ) / φ ^ (m + 2)) <
          (Nat.fib (m + 2) : ℝ) * ((q : ℝ) - (t : ℝ) / φ) := by
        have hF_p : 0 < (Nat.fib (m + 2) : ℝ) := by exact_mod_cast hFm2_pos
        have hq' : -(1 / φ ^ (m + 2)) < (q : ℝ) - (t : ℝ) / φ := by linarith
        have hmul := mul_lt_mul_of_pos_left hq' hF_p
        have heq : (Nat.fib (m + 2) : ℝ) * -(1 / φ ^ (m + 2)) =
            -((Nat.fib (m + 2) : ℝ) / φ ^ (m + 2)) := by ring
        linarith
      have h2 : (t : ℝ) / φ ^ (m + 2) < (Nat.fib (m + 2) : ℝ) / φ ^ (m + 2) :=
        div_lt_div_of_pos_right ht_le hpow_pos
      have h2_sqrt5 : 2 * (1 / Real.sqrt 5) < 1 := by
        have hrew : 2 * (1 / Real.sqrt 5) = 2 / Real.sqrt 5 := by ring
        rw [hrew, div_lt_one sqrt5_pos]; exact two_lt_sqrt5
      linarith
    have hD_lt : (D : ℝ) < 1 := by
      have hF_p : 0 < (Nat.fib (m + 2) : ℝ) := by exact_mod_cast hFm2_pos
      have ht_p : 0 < (t : ℝ) / φ ^ (m + 2) := by
        have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
        positivity
      have h1 : (Nat.fib (m + 2) : ℝ) * ((q : ℝ) - (t : ℝ) / φ) ≤
          (Nat.fib (m + 2) : ℝ) / φ ^ (m + 1) := by
        have := mul_le_mul_of_nonneg_left (show (q : ℝ) - (t : ℝ) / φ ≤ 1 / φ ^ (m + 1) by linarith)
          (le_of_lt hF_p)
        linarith [mul_one_div (Nat.fib (m + 2) : ℝ) (φ ^ (m + 1))]
      have h2 : (Nat.fib (m + 2) : ℝ) / φ ^ (m + 1) =
          φ * ((Nat.fib (m + 2) : ℝ) / φ ^ (m + 2)) := by
        have hpow : φ ^ (m + 2) = φ ^ (m + 1) * φ := pow_succ φ (m + 1)
        rw [hpow]; field_simp [ne_of_gt phi_pos]
      have h3 : φ * (1 / Real.sqrt 5) < 1 := by
        have hphi_lt_s5 : φ < Real.sqrt 5 := by linarith [phi_lt_two, two_lt_sqrt5]
        have : φ * (1 / Real.sqrt 5) = φ / Real.sqrt 5 := by ring
        rw [this, div_lt_one sqrt5_pos]; exact hphi_lt_s5
      nlinarith [phi_pos]
    have hD_zero : D = 0 := by
      have h1 : (-1 : ℤ) < D := by exact_mod_cast hD_gt
      have h2 : D < 1 := by exact_mod_cast hD_lt
      omega
    -- Contradict gcd(F_{m+2}, F_{m+1}) = 1 and 1 ≤ t < F_{m+2}
    have hdvd_int : (Nat.fib (m + 2) : ℤ) ∣ (t : ℤ) * (Nat.fib (m + 1) : ℤ) :=
      ⟨q, by dsimp [D] at hD_zero; linarith⟩
    have hdvd_nat : Nat.fib (m + 2) ∣ t * Nat.fib (m + 1) := by exact_mod_cast hdvd_int
    have hcop : Nat.Coprime (Nat.fib (m + 2)) (Nat.fib (m + 1)) := by
      rw [Nat.fib_add_two]
      exact Nat.coprime_add_self_left.mpr (Nat.fib_coprime_fib_succ m)
    have ht_dvd : Nat.fib (m + 2) ∣ t := hcop.dvd_of_dvd_mul_right hdvd_nat
    have hle_t := Nat.le_of_dvd (by omega) ht_dvd
    omega
  -- Now compare mod 2 using 2 ∣ F_{m-1} = F_{6k+3}
  rw [hfl_eq1, hfl_eq2, hsame_fl]
  have hdiff_fib : Nat.fib (m + 1) = Nat.fib m + Nat.fib (m - 1) := by
    have h1 : m + 1 = (m - 1) + 2 := by omega
    have h2 : m - 1 + 1 = m := by omega
    rw [h1, Nat.fib_add_two, h2, Nat.add_comm]
  have heven_diff : 2 ∣ Nat.fib (m - 1) := by
    have : m - 1 = 3 * (2 * k + 1) := by omega
    rw [this]
    exact two_dvd_fib_three_mul (2 * k + 1)
  rcases heven_diff with ⟨c, hc⟩
  have hmod_eq : ((Nat.fib (m + 1) : ℤ) + ⌊(t : ℝ) / φ + 1 / φ ^ (m + 1)⌋) % 2 =
      ((Nat.fib m : ℤ) + ⌊(t : ℝ) / φ + 1 / φ ^ (m + 1)⌋) % 2 := by
    have hcast : (Nat.fib (m + 1) : ℤ) = (Nat.fib m : ℤ) + 2 * (c : ℤ) := by omega
    omega
  rw [hmod_eq]

/-- **Unconditional `2 + φ` Critical-Exponent Lower Bound for `roteFib`:**
For every `ε > 0`, `roteFib` contains a nonempty factor `u` with period `p ≥ 1` and
exponent `(u.length : ℝ) / p > 2 + φ - ε`. -/
theorem roteFib_has_pow_approaching_two_add_phi (ε : ℝ) (hε : 0 < ε) :
    ∃ (u : List Bool) (p : ℕ), u ≠ [] ∧ 1 ≤ p ∧ IsFactorOne roteFib u ∧ IsPeriod u p ∧
      2 + φ - ε < (u.length : ℝ) / (p : ℝ) := by
  let k : ℕ := ⌊1 / ε⌋₊ + 1
  set m : ℕ := 6 * k + 4
  have hm_ge4 : 4 ≤ m := by omega
  have hFm_ge : m - 1 ≤ Nat.fib m := fib_ge_pred m hm_ge4
  have hFm_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by
    have : 1 ≤ Nat.fib m := by omega
    exact_mod_cast this
  have hinv_lt : 1 / (Nat.fib m : ℝ) < ε := by
    rw [div_lt_iff₀ hFm_pos]
    have hk_gt : 1 / ε < (k : ℝ) := by
      dsimp [k]; have := Nat.lt_floor_add_one (1 / ε); push_cast; linarith
    have hm_gt : (k : ℝ) < (Nat.fib m : ℝ) := by
      have : k < Nat.fib m := by omega
      exact_mod_cast this
    have h1 := (div_lt_iff₀ hε).mp (lt_trans hk_gt hm_gt)
    linarith
  rcases roteFib_fib_power k with ⟨hfac, hper⟩
  set u := sliceOne roteFib (Nat.fib (m + 1) - 1) (Nat.fib m + Nat.fib (m + 2) - 1)
  have hu_len : u.length = Nat.fib m + Nat.fib (m + 2) - 1 := sliceOne_length _ _ _
  have hu_ne : u ≠ [] := by
    intro h
    rw [h] at hu_len
    have : 1 ≤ Nat.fib (m + 2) := by have := fib_ge_pred (m + 2) (by omega); omega
    simp at hu_len; omega
  -- Exact Binet inequality for even m: F_{m+2} > φ^2 * F_m!
  have hbinet_gt : φ ^ 2 * (Nat.fib m : ℝ) < (Nat.fib (m + 2) : ℝ) := by
    have hm_even : Even m := ⟨3 * k + 2, by omega⟩
    have hm2_even : Even (m + 2) := ⟨3 * k + 3, by omega⟩
    have hb0 := fib_binet_real m
    have hb2 := fib_binet_real (m + 2)
    have hneg0 : (-1 / φ) ^ m = 1 / φ ^ m := by
      rw [show (-1 / φ : ℝ) = (-1) * (1 / φ) by ring, mul_pow, hm_even.neg_one_pow, one_mul,
          one_div_pow]
    have hneg2 : (-1 / φ) ^ (m + 2) = 1 / φ ^ (m + 2) := by
      rw [show (-1 / φ : ℝ) = (-1) * (1 / φ) by ring, mul_pow, hm2_even.neg_one_pow, one_mul,
          one_div_pow]
    rw [hneg0] at hb0
    rw [hneg2] at hb2
    have hdiff : ((Nat.fib (m + 2) : ℝ) - φ ^ 2 * (Nat.fib m : ℝ)) * Real.sqrt 5 =
        φ ^ 2 / φ ^ m - 1 / φ ^ (m + 2) := by
      calc
        ((Nat.fib (m + 2) : ℝ) - φ ^ 2 * (Nat.fib m : ℝ)) * Real.sqrt 5
            = (Nat.fib (m + 2) : ℝ) * Real.sqrt 5 - φ ^ 2 * ((Nat.fib m : ℝ) * Real.sqrt 5) := by
                ring
        _ = (φ ^ (m + 2) - 1 / φ ^ (m + 2)) - φ ^ 2 * (φ ^ m - 1 / φ ^ m) := by rw [hb0, hb2]
        _ = φ ^ 2 / φ ^ m - 1 / φ ^ (m + 2) := by rw [pow_add φ m 2]; ring
    have hrhs_pos : 0 < φ ^ 2 / φ ^ m - 1 / φ ^ (m + 2) := by
      have hpow_pos : 0 < φ ^ (m + 2) := by positivity [phi_pos]
      have hrew : φ ^ 2 / φ ^ m - 1 / φ ^ (m + 2) = (φ ^ 4 - 1) / φ ^ (m + 2) := by
        rw [pow_add φ m 2]
        field_simp [ne_of_gt phi_pos]
      rw [hrew]
      have hphi4 : 1 < φ ^ 4 := by
        have h1 := one_lt_phi
        have h2 : 1 < φ ^ 2 := by nlinarith
        have h4 : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
        rw [h4]; nlinarith
      exact div_pos (by linarith) hpow_pos
    nlinarith [sqrt5_pos]
  refine ⟨u, Nat.fib m, hu_ne, by omega, hfac, hper, ?_⟩
  rw [hu_len]
  have hcast : ((Nat.fib m + Nat.fib (m + 2) - 1 : ℕ) : ℝ) =
      (Nat.fib m : ℝ) + (Nat.fib (m + 2) : ℝ) - 1 := by
    have : 1 ≤ Nat.fib m + Nat.fib (m + 2) := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [hcast, lt_div_iff₀ hFm_pos]
  have h1 : (2 + φ - ε) * (Nat.fib m : ℝ) = (1 + φ ^ 2) * (Nat.fib m : ℝ) - ε * (Nat.fib m : ℝ) := by
    nlinarith [phi_sq]
  have h2 : 1 < ε * (Nat.fib m : ℝ) := (div_lt_iff₀ hFm_pos).mp hinv_lt
  linarith

end RoteFibonacciReversal
