/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RoteFibonacciReversal.SuitablePairsAndLemma4

/-!
# Steps 0, 1, and 3 of factor-language rigidity: Two-Sided Reduction, Level-0 Structure, and Three `Φ`-Parsings

This module formalizes the dynamical and combinatorial parsing backbone of factor-language rigidity:

1. **Two-sided infinite words** (`sliceTwo`, `IsFactorTwo`, `RecurrentOne`, `RecurrentTwo`,
   `PeriodicTwo`, `AvoidsXXXROne`, `AvoidsXXXRTwo`), the implication from every factor occurring
   at least twice to arbitrarily late occurrences in a one-sided word (`RecurrentOne.exists_ge`), and `RecurrentOne.periodic_of_eventuallyPeriodic`.
2. **Step 0 (`oneSided_to_twoSided`)**: every one-sided recurrent word `x : ℕ → Bool` yields a
   two-sided recurrent word `y : ℤ → Bool` with identical factor sets (`∀ u, IsFactorTwo y u ↔
   IsFactorOne x u`), preserving `AvoidsXXXR` and mapping `PeriodicTwo y → PeriodicOne x`.
3. **Two-sided block positions and morphism / `H` images** (`blkStart`, `IsMorphImage`, `IsHImage`),
   with composition (`isMorphImage_comp`), conjugation (`isMorphImage_Phi_three_to_theta`),
   Lemma 10 lifting (`isHImage_nextPair_of_theta`), and two-block factor covering
   (`isHImage_factor_in_two_blocks`).
4. **Step 1 (`level0_structure`)**: every two-sided recurrent binary word avoiding `x x x^R`
   is either periodic (`PeriodicTwo x`) or an `H`-image at Level 0 (`IsHImage level0Pair x y`)
   of a two-sided recurrent word `y : ℤ → SL`.
5. **Step 3 (`three_phi_parsings`)**: every two-sided recurrent word `y : ℤ → SL` avoiding all
   37 words of `B_set` is either periodic (`PeriodicTwo y`) or a `θ`-image
   (`IsMorphImage theta y y₃`) of a two-sided recurrent word `y₃ : ℤ → SL` (via three consecutive
   `Phi`-parsings and `c = SLSL` conjugation), and in the `θ`-image branch `y` contains no `SS`.
-/

@[expose] public section

namespace RoteFibonacciReversal

/-! ## Section 1: Two-Sided Words, Recurrence, Periodicity, and Avoidance -/

/-- Contiguous length-`n` slice of a two-sided infinite word `x : ℤ → α` starting at `i : ℤ`. -/
def sliceTwo {α : Type*} (x : ℤ → α) (i : ℤ) (n : ℕ) : List α :=
  List.ofFn (fun k : Fin n => x (i + (k.val : ℤ)))

@[simp] theorem sliceTwo_length {α : Type*} (x : ℤ → α) (i : ℤ) (n : ℕ) :
    (sliceTwo x i n).length = n := List.length_ofFn

theorem sliceTwo_getElem {α : Type*} (x : ℤ → α) (i : ℤ) (n k : ℕ) (hk : k < n) :
    (sliceTwo x i n)[k]'(by simpa using hk) = x (i + (k : ℤ)) := by
  simp [sliceTwo]

@[simp] theorem sliceTwo_zero {α : Type*} (x : ℤ → α) (i : ℤ) :
    sliceTwo x i 0 = [] := by
  simp [sliceTwo]

theorem sliceTwo_add {α : Type*} (x : ℤ → α) (i : ℤ) (m n : ℕ) :
    sliceTwo x i (m + n) = sliceTwo x i m ++ sliceTwo x (i + (m : ℤ)) n := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkm_bound : k < m + n := by simpa using hk1
    by_cases hkm : k < m
    · rw [List.getElem_append_left (by simpa using hkm)]
      simp [sliceTwo]
    · have hge : m ≤ k := Nat.le_of_not_lt hkm
      rw [List.getElem_append_right (by simpa using hge)]
      simp only [sliceTwo_length]
      rw [sliceTwo_getElem x i (m + n) k hkm_bound,
          sliceTwo_getElem x (i + (m : ℤ)) n (k - m) (by omega)]
      congr 1; omega

theorem sliceTwo_succ {α : Type*} (x : ℤ → α) (i : ℤ) (n : ℕ) :
    sliceTwo x i (n + 1) = sliceTwo x i n ++ [x (i + (n : ℤ))] := by
  rw [sliceTwo_add]
  congr 1
  simp [sliceTwo]

theorem sliceTwo_eq_iff {α : Type*} (x : ℤ → α) (i : ℤ) (w : List α) :
    sliceTwo x i w.length = w ↔ ∀ k (hk : k < w.length), x (i + (k : ℤ)) = w[k]'hk := by
  constructor
  · intro h k hk
    have h1 := congrArg (fun l => l[k]?) h
    rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem?_eq_getElem hk] at h1
    have h2 := Option.some.inj h1
    simpa [sliceTwo_getElem x i w.length k hk] using h2
  · intro h
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      rw [sliceTwo_getElem x i w.length k hk2]
      exact h k hk2

theorem sliceTwo_eq_of_len {α : Type*} (x : ℤ → α) (i : ℤ) (n : ℕ) (w : List α)
    (hlen : n = w.length) (h : ∀ k (hk : k < w.length), x (i + (k : ℤ)) = w[k]'hk) :
    sliceTwo x i n = w := by
  subst hlen
  exact (sliceTwo_eq_iff x i w).mpr h

/-- Finite word `w` occurs as a contiguous factor of the two-sided word `x`. -/
def IsFactorTwo {α : Type*} (x : ℤ → α) (w : List α) : Prop :=
  ∃ i : ℤ, sliceTwo x i w.length = w

theorem isFactorTwo_of_infix {α : Type*} {x : ℤ → α} {u v : List α}
    (huv : u <:+: v) (hv : IsFactorTwo x v) : IsFactorTwo x u := by
  rcases huv with ⟨pre, suf, rfl⟩
  rcases hv with ⟨i, hi⟩
  refine ⟨i + (pre.length : ℤ), ?_⟩
  rw [sliceTwo_eq_iff] at hi ⊢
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

/-- In a one-sided recurrent word, every factor occurs at arbitrarily large positions. -/
theorem RecurrentOne.exists_ge {α : Type*} {x : ℕ → α} (hx : RecurrentOne x)
    {w : List α} (hw : IsFactorOne x w) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ sliceOne x i w.length = w := by
  induction N with
  | zero =>
    rcases hw with ⟨i, hi⟩
    exact ⟨i, Nat.zero_le i, hi⟩
  | succ N ih =>
    rcases ih with ⟨i, hiN, hi⟩
    set v := prefixOf x (i + w.length)
    have hv : IsFactorOne x v := ⟨0, by
      apply List.ext_getElem
      · simp [v]
      · intro k hk1 hk2
        have hk : k < i + w.length := by simpa [v] using hk2
        rw [sliceOne_getElem x 0 _ k (by simpa [v] using hk)]
        simpa [v] using (prefixOf_getElem x (i + w.length) k hk).symm⟩
    rcases hx v hv with ⟨p, q, hpq, _, hq⟩
    have hq_pos : 1 ≤ q := by omega
    refine ⟨q + i, by omega, ?_⟩
    rw [sliceOne_eq_iff] at hi ⊢
    intro k hk
    have hkv : i + k < v.length := by simp [v]; omega
    have hget := (sliceOne_eq_iff x q v).mp hq (i + k) hkv
    rw [show v[i + k]'hkv = x (i + k) from by
          simpa [v] using prefixOf_getElem x (i + w.length) (i + k) (by omega)] at hget
    rw [← hi k hk, ← hget]
    congr 1; omega

/-- A one-sided recurrent eventually-periodic word is strictly periodic. -/
theorem RecurrentOne.periodic_of_eventuallyPeriodic {α : Type*} {x : ℕ → α}
    (hx : RecurrentOne x) (hper : EventuallyPeriodicOne x) : PeriodicOne x := by
  rcases hper with ⟨N, p, hp, hstep⟩
  refine ⟨p, hp, ?_⟩
  intro n
  set w := sliceOne x n (p + 1)
  have hw : IsFactorOne x w := ⟨n, by simp [w]⟩
  rcases hx.exists_ge hw N with ⟨j, hjN, hj⟩
  have h0 := (sliceOne_eq_iff x j w).mp hj 0 (by simp [w])
  have hp' := (sliceOne_eq_iff x j w).mp hj p (by simp [w])
  rw [show w[0]'(by simp [w]) = x n from by simpa [w] using sliceOne_getElem x n (p + 1) 0 (by omega)] at h0
  rw [show w[p]'(by simp [w]) = x (n + p) from by
        simpa [w] using sliceOne_getElem x n (p + 1) p (by omega)] at hp'
  rw [← hp', ← h0, Nat.add_zero]
  exact hstep j hjN

/-! ## Section 2: Step 0 — One-Sided Recurrent to Two-Sided Recurrent -/

/-- Recursive sequence of nested window centers `p_k` for Step 0 (`p_0 = 0`, `p_{k+1} = j_k + p_k`
where `x[0..2p_k]` recurs at `j_k ≥ p_k + 1`). -/
noncomputable def step0Center (x : ℕ → Bool) (hx : RecurrentOne x) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let p := step0Center x hx k
    let w := sliceOne x 0 (2 * p + 1)
    let j := Classical.choose (hx.exists_ge (w := w) ⟨0, by simp [w]⟩ (p + 1))
    j + p

theorem step0Center_strict_step (x : ℕ → Bool) (hx : RecurrentOne x) (k : ℕ) :
    step0Center x hx k + 1 ≤ step0Center x hx (k + 1) := by
  set p := step0Center x hx k
  set w := sliceOne x 0 (2 * p + 1)
  have hspec := Classical.choose_spec (hx.exists_ge (w := w) ⟨0, by simp [w]⟩ (p + 1))
  simp only [step0Center]
  omega

theorem step0Center_ge (x : ℕ → Bool) (hx : RecurrentOne x) (k : ℕ) :
    k ≤ step0Center x hx k := by
  induction k with
  | zero => simp [step0Center]
  | succ k ih =>
    have := step0Center_strict_step x hx k
    omega

theorem step0Center_mono (x : ℕ → Bool) (hx : RecurrentOne x) {m n : ℕ} (h : m ≤ n) :
    step0Center x hx m ≤ step0Center x hx n := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih =>
    exact le_trans ih (Nat.le_of_succ_le (step0Center_strict_step x hx k))

theorem step0Center_agree_step (x : ℕ → Bool) (hx : RecurrentOne x) (k : ℕ) (t : ℤ)
    (ht1 : -(step0Center x hx k : ℤ) ≤ t) (ht2 : t ≤ (step0Center x hx k : ℤ)) :
    x (Int.toNat ((step0Center x hx (k + 1) : ℤ) + t)) =
      x (Int.toNat ((step0Center x hx k : ℤ) + t)) := by
  set p := step0Center x hx k
  set w := sliceOne x 0 (2 * p + 1)
  set j := Classical.choose (hx.exists_ge (w := w) ⟨0, by simp [w]⟩ (p + 1))
  have hspec := Classical.choose_spec (hx.exists_ge (w := w) ⟨0, by simp [w]⟩ (p + 1))
  set idx : ℕ := Int.toNat ((p : ℤ) + t)
  have hidx_lt : idx < 2 * p + 1 := by
    have : (idx : ℤ) = (p : ℤ) + t := Int.toNat_of_nonneg (by omega)
    omega
  have hget := (sliceOne_eq_iff x j w).mp hspec.2 idx (by simpa [w] using hidx_lt)
  have hw_get : w[idx]'(by simpa [w] using hidx_lt) = x idx := by
    simpa [w] using sliceOne_getElem x 0 (2 * p + 1) idx hidx_lt
  rw [hw_get] at hget
  have hp1 : step0Center x hx (k + 1) = j + p := by simp [step0Center, p, w, j]
  have harg : Int.toNat ((step0Center x hx (k + 1) : ℤ) + t) = j + idx := by
    have h1 : (idx : ℤ) = (p : ℤ) + t := Int.toNat_of_nonneg (by omega)
    have h2 : ((step0Center x hx (k + 1) : ℤ) + t) = ((j + idx : ℕ) : ℤ) := by
      rw [hp1]; push_cast; linarith
    rw [h2, Int.toNat_natCast]
  rw [harg, hget]

theorem step0Center_agree_le (x : ℕ → Bool) (hx : RecurrentOne x) {k m : ℕ} (hkm : k ≤ m)
    (t : ℤ) (ht1 : -(step0Center x hx k : ℤ) ≤ t) (ht2 : t ≤ (step0Center x hx k : ℤ)) :
    x (Int.toNat ((step0Center x hx m : ℤ) + t)) =
      x (Int.toNat ((step0Center x hx k : ℤ) + t)) := by
  induction hkm with
  | refl => rfl
  | @step m' hle ih =>
    have hm' : step0Center x hx k ≤ step0Center x hx m' := step0Center_mono x hx hle
    rw [step0Center_agree_step x hx m' t (by omega) (by omega), ih]

/-- **Step 0 of factor-language rigidity**: Every one-sided recurrent binary word `x` yields a two-sided
recurrent word `y : ℤ → Bool` with identical factor set (`IsFactorTwo y u ↔ IsFactorOne x u`),
preserving `AvoidsXXXR` and mapping `PeriodicTwo y → PeriodicOne x`. -/
theorem oneSided_to_twoSided (x : ℕ → Bool) (hx : RecurrentOne x) :
    ∃ y : ℤ → Bool,
      (∀ u : List Bool, IsFactorTwo y u ↔ IsFactorOne x u) ∧
      RecurrentTwo y ∧
      (PeriodicTwo y → PeriodicOne x) ∧
      (AvoidsXXXROne x → AvoidsXXXRTwo y) := by
  let y : ℤ → Bool := fun t => x (Int.toNat ((step0Center x hx t.natAbs : ℤ) + t))
  have hy_eq : ∀ (k : ℕ) (t : ℤ),
      -(step0Center x hx k : ℤ) ≤ t → t ≤ (step0Center x hx k : ℤ) →
      y t = x (Int.toNat ((step0Center x hx k : ℤ) + t)) := by
    intro k t ht1 ht2
    dsimp [y]
    rcases le_total t.natAbs k with hle | hge
    · have hta : t.natAbs ≤ step0Center x hx t.natAbs := step0Center_ge x hx t.natAbs
      exact (step0Center_agree_le x hx hle t (by omega) (by omega)).symm
    · exact step0Center_agree_le x hx hge t ht1 ht2
  have hfac : ∀ u : List Bool, IsFactorTwo y u ↔ IsFactorOne x u := by
    intro u
    constructor
    · rintro ⟨i, hi⟩
      let k : ℕ := i.natAbs + u.length
      have hk_ge : i.natAbs + u.length ≤ step0Center x hx k := step0Center_ge x hx k
      have hstart_nn : 0 ≤ (step0Center x hx k : ℤ) + i := by omega
      refine ⟨Int.toNat ((step0Center x hx k : ℤ) + i), ?_⟩
      rw [sliceTwo_eq_iff] at hi
      rw [sliceOne_eq_iff]
      intro m hm
      rw [← hi m hm, hy_eq k (i + (m : ℤ)) (by omega) (by omega)]
      congr 1
      have h1 : (Int.toNat ((step0Center x hx k : ℤ) + i) : ℤ) = (step0Center x hx k : ℤ) + i :=
        Int.toNat_of_nonneg hstart_nn
      omega
    · rintro ⟨i, hi⟩
      let k : ℕ := i + u.length
      have hk_ge : i + u.length ≤ step0Center x hx k := step0Center_ge x hx k
      refine ⟨-(step0Center x hx k : ℤ) + (i : ℤ), ?_⟩
      rw [sliceOne_eq_iff] at hi
      rw [sliceTwo_eq_iff]
      intro m hm
      rw [← hi m hm, hy_eq k (-(step0Center x hx k : ℤ) + (i : ℤ) + (m : ℤ)) (by omega) (by omega)]
      congr 1
      omega
  have hrec : RecurrentTwo y := by
    intro u hu
    have hu1 : IsFactorOne x u := (hfac u).mp hu
    rcases hx u hu1 with ⟨i₁, i₂, hi12, h1, h2⟩
    let k : ℕ := i₂ + u.length
    have hk_ge : i₂ + u.length ≤ step0Center x hx k := step0Center_ge x hx k
    refine ⟨-(step0Center x hx k : ℤ) + (i₁ : ℤ), -(step0Center x hx k : ℤ) + (i₂ : ℤ),
            by omega, ?_, ?_⟩
    · rw [sliceOne_eq_iff] at h1
      rw [sliceTwo_eq_iff]
      intro m hm
      rw [← h1 m hm, hy_eq k (-(step0Center x hx k : ℤ) + (i₁ : ℤ) + (m : ℤ)) (by omega) (by omega)]
      congr 1; omega
    · rw [sliceOne_eq_iff] at h2
      rw [sliceTwo_eq_iff]
      intro m hm
      rw [← h2 m hm, hy_eq k (-(step0Center x hx k : ℤ) + (i₂ : ℤ) + (m : ℤ)) (by omega) (by omega)]
      congr 1; omega
  have hper : PeriodicTwo y → PeriodicOne x := by
    rintro ⟨p, hp, hpy⟩
    refine ⟨p, hp, ?_⟩
    intro n
    let k : ℕ := n + p
    have hk_ge : n + p ≤ step0Center x hx k := step0Center_ge x hx k
    have h1 := hy_eq k (-(step0Center x hx k : ℤ) + (n : ℤ)) (by omega) (by omega)
    have h2 := hy_eq k (-(step0Center x hx k : ℤ) + (n : ℤ) + (p : ℤ)) (by omega) (by omega)
    have hp' := hpy (-(step0Center x hx k : ℤ) + (n : ℤ))
    rw [h1, h2] at hp'
    have heq1 : Int.toNat ((step0Center x hx k : ℤ) + (-(step0Center x hx k : ℤ) + (n : ℤ))) = n := by
      omega
    have heq2 : Int.toNat ((step0Center x hx k : ℤ) +
        (-(step0Center x hx k : ℤ) + (n : ℤ) + (p : ℤ))) = n + p := by omega
    rw [heq1, heq2] at hp'
    exact hp'
  have havoid : AvoidsXXXROne x → AvoidsXXXRTwo y := by
    intro hav u hu
    exact hav u ((hfac u).mp hu)
  exact ⟨y, hfac, hrec, hper, havoid⟩

/-! ## Section 3: Two-Sided Block Boundaries (`blkStart`), `IsMorphImage`, and `IsHImage` -/

/-- Cumulative two-sided block start positions `blkStart len y k` with `blkStart 0 = 0` and
`blkStart (k + 1) = blkStart k + len (y k)` for every `k : ℤ`. -/
def blkStart {α : Type*} (len : α → ℕ) (y : ℤ → α) : ℤ → ℤ
  | Int.ofNat n => (((List.range n).map (fun i : ℕ => len (y (i : ℤ)))).sum : ℤ)
  | Int.negSucc n =>
      -(((List.range (n + 1)).map (fun i : ℕ => len (y (-((i : ℤ) + 1))))).sum : ℤ)

@[simp] theorem blkStart_zero {α : Type*} (len : α → ℕ) (y : ℤ → α) :
    blkStart len y 0 = 0 := rfl

theorem blkStart_succ {α : Type*} (len : α → ℕ) (y : ℤ → α) (k : ℤ) :
    blkStart len y (k + 1) = blkStart len y k + (len (y k) : ℤ) := by
  cases k with
  | ofNat n =>
    change blkStart len y (Int.ofNat (n + 1)) = blkStart len y (Int.ofNat n) + (len (y (n : ℤ)) : ℤ)
    dsimp only [blkStart]
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    push_cast; ring
  | negSucc n =>
    cases n with
    | zero =>
      change blkStart len y 0 = blkStart len y (Int.negSucc 0) + (len (y (-1 : ℤ)) : ℤ)
      dsimp only [blkStart]
      simp
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      dsimp only [blkStart]
      rw [@List.range_succ (m + 1), List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
      have harg : (Int.negSucc (m + 1) : ℤ) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
      rw [harg]
      push_cast; ring

theorem blkStart_pred {α : Type*} (len : α → ℕ) (y : ℤ → α) (k : ℤ) :
    blkStart len y (k - 1) = blkStart len y k - (len (y (k - 1)) : ℤ) := by
  have h := blkStart_succ len y (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  rw [h1] at h
  omega

theorem blkStart_strictMono {α : Type*} {len : α → ℕ} (hlen : ∀ a, 0 < len a)
    (y : ℤ → α) : StrictMono (blkStart len y) := by
  intro a b hab
  have hstep : ∀ d : ℕ, 1 ≤ d → blkStart len y a < blkStart len y (a + (d : ℤ)) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      have hpos : 0 < (len (y (a + (d : ℤ))) : ℤ) := by exact_mod_cast hlen _
      have hadd : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
      rw [hadd, blkStart_succ]
      cases d with
      | zero =>
        simp only [Nat.cast_zero, add_zero] at hpos ⊢
        omega
      | succ d' =>
        have hlt := ih (by omega)
        omega
  have hd : 1 ≤ Int.toNat (b - a) := by omega
  have hba : a + (Int.toNat (b - a) : ℤ) = b := by omega
  rw [← hba]
  exact hstep (Int.toNat (b - a)) hd

theorem blkStart_ge_self {α : Type*} {len : α → ℕ} (hlen : ∀ a, 0 < len a)
    (y : ℤ → α) (n : ℕ) : (n : ℤ) ≤ blkStart len y (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ (len (y (n : ℤ)) : ℤ) := by exact_mod_cast hlen _
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    rw [hcast, blkStart_succ]
    omega

theorem blkStart_le_self_neg {α : Type*} {len : α → ℕ} (hlen : ∀ a, 0 < len a)
    (y : ℤ → α) (n : ℕ) : blkStart len y (-(n : ℤ)) ≤ -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ (len (y (-(n : ℤ) - 1)) : ℤ) := by exact_mod_cast hlen _
    have hcast : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
    rw [hcast, blkStart_pred]
    omega

/-- With positive block lengths, every integer `n : ℤ` lies in a block
`[blkStart k, blkStart (k + 1))`. -/
theorem exists_blkStart_bracket {α : Type*} {len : α → ℕ} (hlen : ∀ a, 0 < len a)
    (y : ℤ → α) (n : ℤ) :
    ∃ k : ℤ, blkStart len y k ≤ n ∧ n < blkStart len y (k + 1) := by
  -- Use finite search from lo = -n.natAbs to hi = n.natAbs + 1
  have hlo : blkStart len y (-(n.natAbs : ℤ)) ≤ n :=
    le_trans (blkStart_le_self_neg hlen y n.natAbs) (by omega)
  have hhi : n < blkStart len y ((n.natAbs + 1 : ℕ) : ℤ) :=
    lt_of_lt_of_le (by omega) (blkStart_ge_self hlen y (n.natAbs + 1))
  have haux : ∀ (d : ℕ) (a : ℤ), blkStart len y a ≤ n → n < blkStart len y (a + (d : ℤ)) →
      ∃ k : ℤ, blkStart len y k ≤ n ∧ n < blkStart len y (k + 1) := by
    intro d
    induction d with
    | zero => intro a h1 h2; simp at h2; omega
    | succ d ih =>
      intro a h1 h2
      by_cases hmid : n < blkStart len y (a + 1)
      · exact ⟨a, h1, hmid⟩
      · have hge : blkStart len y (a + 1) ≤ n := not_lt.mp hmid
        have heq : a + ((d + 1 : ℕ) : ℤ) = (a + 1) + (d : ℤ) := by push_cast; ring
        rw [heq] at h2
        exact ih (a + 1) hge h2
  have hspan : -(n.natAbs : ℤ) + ((2 * n.natAbs + 1 : ℕ) : ℤ) = ((n.natAbs + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [← hspan] at hhi
  exact haux (2 * n.natAbs + 1) (-(n.natAbs : ℤ)) hlo hhi

/-- Two-sided morphism image relation: for some offset `s`, the block `f (y k)` occurs in `x` at
`s + blkStart (fun a => (f a).length) y k` for every integer `k`. For non-erasing `f` this makes
`x` a shift of `f(y)`. -/
def IsMorphImage {α β : Type*} (f : α → List β) (x : ℤ → β) (y : ℤ → α) : Prop :=
  ∃ s : ℤ, ∀ k : ℤ,
    sliceTwo x (s + blkStart (fun a => (f a).length) y k) (f (y k)).length = f (y k)

/-- Alternating-phase `H`-image relation: `x` is a shift of `H sp ph (y)`. -/
def IsHImage (sp : SuitablePair) (x : ℤ → Bool) (y : ℤ → SL) : Prop :=
  ∃ (s : ℤ) (ph : Bool), ∀ k : ℤ,
    sliceTwo x (s + blkStart (fun a => (blk sp a).length) y k) (blk sp (y k)).length =
      applyPhase (if k % 2 = 0 then ph else !ph) (blk sp (y k))

theorem isMorphImage_slice {α β : Type*} {f : α → List β} {x : ℤ → β} {y : ℤ → α}
    {s : ℤ}
    (h : ∀ k : ℤ, sliceTwo x (s + blkStart (fun a => (f a).length) y k) (f (y k)).length = f (y k))
    (k : ℤ) (m : ℕ) :
    sliceTwo x (s + blkStart (fun a => (f a).length) y k)
      (applyMorph f (sliceTwo y k m)).length = applyMorph f (sliceTwo y k m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstart : blkStart (fun a => (f a).length) y (k + (m : ℤ)) =
        blkStart (fun a => (f a).length) y k + (applyMorph f (sliceTwo y k m)).length := by
      clear ih
      induction m with
      | zero => simp
      | succ m' ihm =>
        have hadd : k + ((m' + 1 : ℕ) : ℤ) = (k + (m' : ℤ)) + 1 := by push_cast; ring
        rw [hadd, blkStart_succ, ihm, sliceTwo_succ, applyMorph_append, applyMorph_singleton,
            List.length_append]
        push_cast; ring
    rw [sliceTwo_succ, applyMorph_append, applyMorph_singleton, List.length_append,
        sliceTwo_add, ih]
    congr 1
    have hpos : s + blkStart (fun a => (f a).length) y k +
        ((applyMorph f (sliceTwo y k m)).length : ℤ) =
        s + blkStart (fun a => (f a).length) y (k + (m : ℤ)) := by omega
    rw [hpos]
    exact h (k + (m : ℤ))

theorem isMorphImage_factor {α β : Type*} {f : α → List β} {x : ℤ → β} {y : ℤ → α}
    (h : IsMorphImage f x y) {u : List α} (hu : IsFactorTwo y u) :
    IsFactorTwo x (applyMorph f u) := by
  rcases h with ⟨s, hs⟩
  rcases hu with ⟨k, hk⟩
  refine ⟨s + blkStart (fun a => (f a).length) y k, ?_⟩
  rw [← hk]
  exact isMorphImage_slice hs k u.length

theorem isHImage_slice_H {sp : SuitablePair} {x : ℤ → Bool} {y : ℤ → SL}
    {s : ℤ} {ph : Bool}
    (h : ∀ k : ℤ, sliceTwo x (s + blkStart (fun a => (blk sp a).length) y k) (blk sp (y k)).length =
      applyPhase (if k % 2 = 0 then ph else !ph) (blk sp (y k)))
    (k : ℤ) (m : ℕ) :
    let phk := if k % 2 = 0 then ph else !ph
    sliceTwo x (s + blkStart (fun a => (blk sp a).length) y k)
      (H sp phk (sliceTwo y k m)).length = H sp phk (sliceTwo y k m) := by
  intro phk
  induction m with
  | zero => simp
  | succ m ih =>
    have hstart : blkStart (fun a => (blk sp a).length) y (k + (m : ℤ)) =
        blkStart (fun a => (blk sp a).length) y k + (H sp phk (sliceTwo y k m)).length := by
      clear ih
      induction m with
      | zero => simp
      | succ m' ihm =>
        have hadd : k + ((m' + 1 : ℕ) : ℤ) = (k + (m' : ℤ)) + 1 := by push_cast; ring
        rw [hadd, blkStart_succ, ihm, sliceTwo_succ, H_append, H_singleton, List.length_append,
            applyPhase_length]
        push_cast; ring
    have hph_step : flipParity phk m = (if (k + (m : ℤ)) % 2 = 0 then ph else !ph) := by
      dsimp [phk]; unfold flipParity
      by_cases hk0 : k % 2 = 0 <;> by_cases hm1 : m % 2 = 1
      · have h1 : (k + (m : ℤ)) % 2 ≠ 0 := by omega
        simp [hk0, hm1, h1]
      · have h1 : (k + (m : ℤ)) % 2 = 0 := by omega
        simp [hk0, hm1, h1]
      · have h1 : (k + (m : ℤ)) % 2 = 0 := by omega
        simp [hk0, hm1, h1]
      · have h1 : (k + (m : ℤ)) % 2 ≠ 0 := by omega
        simp [hk0, hm1, h1]
    rw [sliceTwo_succ, H_append, H_singleton, sliceTwo_length, hph_step, List.length_append,
        sliceTwo_add, ih, applyPhase_length]
    congr 1
    have hpos : s + blkStart (fun a => (blk sp a).length) y k +
        ((H sp phk (sliceTwo y k m)).length : ℤ) =
        s + blkStart (fun a => (blk sp a).length) y (k + (m : ℤ)) := by omega
    rw [hpos]
    exact h (k + (m : ℤ))

/-- Consequence of Currie–Rampersad Lemma 4: if `H sp (y)` avoids `x x x^R`, then `y` avoids `B_set`. -/
theorem isHImage_avoids_B_set {sp : SuitablePair} {x : ℤ → Bool} {y : ℤ → SL}
    (hh : IsHImage sp x y) (hav : AvoidsXXXRTwo x) :
    ∀ b ∈ B_set, ¬ IsFactorTwo y b := by
  intro b hb ⟨k, hk⟩
  rcases hh with ⟨s, ph, hs⟩
  have hsl := isHImage_slice_H hs k b.length
  rw [hk] at hsl
  have hfac : IsFactorTwo x (H sp (if k % 2 = 0 then ph else !ph) b) :=
    ⟨s + blkStart (fun a => (blk sp a).length) y k, hsl⟩
  exact hav _ hfac (currie_rampersad_lemma4 sp b hb _)

/-- Any factor `v` of `H sp (y)` of length `≤ |blk sp S|` lies inside two consecutive blocks of `y`. -/
theorem isHImage_factor_in_two_blocks {sp : SuitablePair} {x : ℤ → Bool} {y : ℤ → SL}
    (hh : IsHImage sp x y) {v : List Bool} (hv : IsFactorTwo x v)
    (hlen : v.length ≤ (blk sp SL.S).length) :
    ∃ (k : ℤ) (ph : Bool), v <:+: H sp ph [y k, y (k + 1)] := by
  rcases hh with ⟨s, ph0, hs⟩
  rcases hv with ⟨i, hi⟩
  have hpos : ∀ a, 0 < (blk sp a).length := fun a => List.length_pos_of_ne_nil (blk_ne_nil sp a)
  rcases exists_blkStart_bracket hpos y (i - s) with ⟨k, hk1, hk2⟩
  set phk := if k % 2 = 0 then ph0 else !ph0
  have htwo : sliceTwo y k 2 = [y k, y (k + 1)] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hj' : j = 0 ∨ j = 1 := by simp at hj1; omega
      rcases hj' with rfl | rfl <;> simp [sliceTwo]
  have hsl := isHImage_slice_H hs k 2
  rw [htwo] at hsl
  set W := H sp phk [y k, y (k + 1)]
  have hWlen : W.length = (blk sp (y k)).length + (blk sp (y (k + 1))).length := by
    simp [W, H, applyPhase_length]
  set off : ℕ := Int.toNat (i - (s + blkStart (fun a => (blk sp a).length) y k))
  have hoff_cast : (off : ℤ) = i - (s + blkStart (fun a => (blk sp a).length) y k) :=
    Int.toNat_of_nonneg (by omega)
  have hblk_k : blkStart (fun a => (blk sp a).length) y (k + 1) =
      blkStart (fun a => (blk sp a).length) y k + (blk sp (y k)).length :=
    blkStart_succ _ _ _
  have hoff_lt : off < (blk sp (y k)).length := by omega
  have hbound : off + v.length ≤ W.length := by
    have h2 := blk_S_length_le sp (y (k + 1))
    omega
  refine ⟨k, phk, W.take off, W.drop (off + v.length), ?_⟩
  have hmid : (W.drop off).take v.length = v := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop]; omega
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_drop]
      have hWget := (sliceTwo_eq_iff x (s + blkStart (fun a => (blk sp a).length) y k) W).mp
        hsl (off + j) (by omega)
      rw [← hWget]
      have hvget := (sliceTwo_eq_iff x i v).mp hi j hj2
      rw [← hvget]
      congr 1; omega
  have hsplit : W = W.take off ++ (W.drop off).take v.length ++ W.drop (off + v.length) := by
    have h1 := (List.take_append_drop off W).symm
    have h2 : W.drop off = (W.drop off).take v.length ++ W.drop (off + v.length) := by
      have hdd : (W.drop off).drop v.length = W.drop (off + v.length) := List.drop_drop
      rw [← hdd, List.take_append_drop]
    conv_lhs => rw [h1, h2]
    simp [List.append_assoc]
  rw [hmid] at hsplit
  exact hsplit.symm

theorem blkStart_comp {α β γ : Type*} (f : β → List γ) (g : α → List β)
    {y : ℤ → β} {z : ℤ → α} {sg : ℤ}
    (hg : ∀ k : ℤ, sliceTwo y (sg + blkStart (fun a => (g a).length) z k) (g (z k)).length = g (z k))
    (k : ℤ) :
    blkStart (fun b => (f b).length) y (sg + blkStart (fun a => (g a).length) z k) =
      blkStart (fun b => (f b).length) y sg +
      blkStart (fun a => (applyMorph f (g a)).length) z k := by
  have hblock : ∀ (p : ℤ) (w : List β),
      sliceTwo y p w.length = w →
      blkStart (fun b => (f b).length) y (p + (w.length : ℤ)) =
        blkStart (fun b => (f b).length) y p + ((applyMorph f w).length : ℤ) := by
    intro p w hw
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
      have hw1 : sliceTwo y p w.length = w := by
        rw [List.length_append, List.length_singleton, sliceTwo_succ] at hw
        exact (List.append_inj hw (by simp)).1
      have hlast : y (p + (w.length : ℤ)) = a := by
        rw [List.length_append, List.length_singleton, sliceTwo_succ] at hw
        have := (List.append_inj hw (by simp)).2
        simpa using this
      have hlen : ((w ++ [a]).length : ℤ) = (w.length : ℤ) + 1 := by simp
      rw [hlen, ← add_assoc, blkStart_succ, ih hw1, hlast, applyMorph_append, applyMorph_singleton,
          List.length_append]
      push_cast; ring
  cases k with
  | ofNat n =>
    induction n with
    | zero => simp
    | succ n ih =>
      have hadd : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hadd, blkStart_succ, blkStart_succ, ← add_assoc,
          hblock (sg + blkStart (fun a => (g a).length) z (Int.ofNat n)) (g (z (Int.ofNat n)))
            (hg (Int.ofNat n)),
          ih]
      ring
  | negSucc n =>
    induction n with
    | zero =>
      have hstep := hblock (sg + blkStart (fun a => (g a).length) z (-1)) (g (z (-1))) (hg (-1))
      have h0 : sg + blkStart (fun a => (g a).length) z (-1) + ((g (z (-1))).length : ℤ) = sg := by
        have := blkStart_succ (fun a => (g a).length) z (-1)
        simp at this; omega
      have hb0 : blkStart (fun a => (applyMorph f (g a)).length) z (-1) +
          ((applyMorph f (g (z (-1)))).length : ℤ) = 0 := by
        have := blkStart_succ (fun a => (applyMorph f (g a)).length) z (-1)
        simp at this; omega
      change blkStart (fun b => (f b).length) y (sg + blkStart (fun a => (g a).length) z (-1)) =
        blkStart (fun b => (f b).length) y sg +
        blkStart (fun a => (applyMorph f (g a)).length) z (-1)
      rw [h0] at hstep
      omega
    | succ n ih =>
      set k' : ℤ := Int.negSucc (n + 1)
      have hk_succ : k' + 1 = Int.negSucc n := by omega
      have hstep := hblock (sg + blkStart (fun a => (g a).length) z k') (g (z k')) (hg k')
      have hs1 : sg + blkStart (fun a => (g a).length) z k' + ((g (z k')).length : ℤ) =
          sg + blkStart (fun a => (g a).length) z (Int.negSucc n) := by
        have := blkStart_succ (fun a => (g a).length) z k'
        rw [hk_succ] at this; omega
      have hs2 : blkStart (fun a => (applyMorph f (g a)).length) z k' +
          ((applyMorph f (g (z k'))).length : ℤ) =
          blkStart (fun a => (applyMorph f (g a)).length) z (Int.negSucc n) := by
        have := blkStart_succ (fun a => (applyMorph f (g a)).length) z k'
        rw [hk_succ] at this; omega
      rw [hs1] at hstep
      omega

/-- Composition of two-sided morphism images. -/
theorem isMorphImage_comp {α β γ : Type*} {f : β → List γ} {g : α → List β}
    {x : ℤ → γ} {y : ℤ → β} {z : ℤ → α}
    (hf : IsMorphImage f x y) (hg : IsMorphImage g y z) :
    IsMorphImage (fun a => applyMorph f (g a)) x z := by
  rcases hf with ⟨sf, hsf⟩
  rcases hg with ⟨sg, hsg⟩
  refine ⟨sf + blkStart (fun b => (f b).length) y sg, ?_⟩
  intro k
  have hcomp := blkStart_comp f g hsg k
  have hpos : sf + blkStart (fun b => (f b).length) y sg +
      blkStart (fun a => (applyMorph f (g a)).length) z k =
      sf + blkStart (fun b => (f b).length) y
        (sg + blkStart (fun a => (g a).length) z k) := by omega
  rw [hpos]
  have hsl := isMorphImage_slice hsf (sg + blkStart (fun a => (g a).length) z k) (g (z k)).length
  rw [hsg k] at hsl
  exact hsl

/-- `c = SLSL` conjugation on two-sided words: a `Φ³`-image is a `θ`-image (shifted by `+4`). -/
theorem isMorphImage_Phi_three_to_theta {y z : ℤ → SL}
    (h : IsMorphImage (fun a => iterMorph Phi 3 [a]) y z) :
    IsMorphImage theta y z := by
  rcases h with ⟨s, hs⟩
  have hlen_eq : ∀ a : SL, (theta a).length = (iterMorph Phi 3 [a]).length := by
    intro a; cases a <;> decide
  have hblk_eq : ∀ k : ℤ,
      blkStart (fun a => (theta a).length) z k =
      blkStart (fun a => (iterMorph Phi 3 [a]).length) z k := by
    intro k
    have hfun : (fun a => (theta a).length) = (fun a => (iterMorph Phi 3 [a]).length) :=
      funext hlen_eq
    rw [hfun]
  refine ⟨s + 4, ?_⟩
  intro k
  have h1 := hs k
  have h2 := hs (k + 1)
  have hstart_next : s + blkStart (fun a => (iterMorph Phi 3 [a]).length) z (k + 1) =
      s + blkStart (fun a => (iterMorph Phi 3 [a]).length) z k +
      ((iterMorph Phi 3 [z k]).length : ℤ) := by
    rw [blkStart_succ]; ring
  have hc_pre : sliceTwo y (s + blkStart (fun a => (iterMorph Phi 3 [a]).length) z (k + 1)) 4 =
      cWord := by
    rcases Phi_three_starts_with_cWord (z (k + 1)) with ⟨tail, htail⟩
    have hlen4 : (iterMorph Phi 3 [z (k + 1)]).length = 4 + tail.length := by
      rw [← htail, List.length_append]; rfl
    dsimp only at h2
    rw [hlen4, sliceTwo_add] at h2
    rw [← htail] at h2
    exact (List.append_inj h2 (by simp [cWord])).1
  have hcomb : sliceTwo y (s + blkStart (fun a => (iterMorph Phi 3 [a]).length) z k)
      ((iterMorph Phi 3 [z k]).length + 4) = cWord ++ theta (z k) := by
    rw [sliceTwo_add, h1, ← hstart_next, hc_pre, Phi_three_letter_conj]
  have hcomm : (iterMorph Phi 3 [z k]).length + 4 = 4 + (theta (z k)).length := by
    rw [hlen_eq]; omega
  rw [hcomm, sliceTwo_add] at hcomb
  have h4 : (sliceTwo y (s + blkStart (fun a => (iterMorph Phi 3 [a]).length) z k) 4).length =
      cWord.length := by simp [cWord]
  have htail_eq := (List.append_inj hcomb h4).2
  have hpos : s + 4 + blkStart (fun a => (theta a).length) z k =
      s + blkStart (fun a => (iterMorph Phi 3 [a]).length) z k + (4 : ℤ) := by
    rw [hblk_eq]; ring
  rw [hpos]
  exact htail_eq

/-- Lemma 10 lifting on two-sided words: `IsHImage sp x y ∧ IsMorphImage theta y z →
IsHImage (nextPair sp) x z`. -/
theorem isHImage_nextPair_of_theta {sp : SuitablePair} {x : ℤ → Bool} {y z : ℤ → SL}
    (hh : IsHImage sp x y) (ht : IsMorphImage theta y z) :
    IsHImage (nextPair sp) x z := by
  rcases hh with ⟨sh, ph, hsh⟩
  rcases ht with ⟨st, hst⟩
  have hblk_len : ∀ a : SL,
      (blk (nextPair sp) a).length = (H sp false (theta a)).length := by
    intro a; rw [nextPair_blk]
  -- Parity of `blkStart |theta| z k` equals parity of `k` because every `|theta a|` is odd!
  have hpar : ∀ k : ℤ, (blkStart (fun a => (theta a).length) z k) % 2 = k % 2 := by
    intro k
    cases k with
    | ofNat n =>
      induction n with
      | zero => simp
      | succ n ih =>
        have hadd : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
        have hodd : ((theta (z (Int.ofNat n))).length : ℤ) % 2 = 1 := by
          exact_mod_cast theta_length_odd (z (Int.ofNat n))
        rw [hadd, blkStart_succ]
        omega
    | negSucc n =>
      induction n with
      | zero =>
        have h := blkStart_succ (fun a => (theta a).length) z (-1)
        have hodd : ((theta (z (-1))).length : ℤ) % 2 = 1 := by
          exact_mod_cast theta_length_odd (z (-1))
        simp at h
        change (blkStart (fun a => (theta a).length) z (-1)) % 2 = (-1 : ℤ) % 2
        omega
      | succ n ih =>
        have h := blkStart_succ (fun a => (theta a).length) z (Int.negSucc (n + 1))
        have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
        rw [hsucc] at h
        have hodd : ((theta (z (Int.negSucc (n + 1)))).length : ℤ) % 2 = 1 := by
          exact_mod_cast theta_length_odd (z (Int.negSucc (n + 1)))
        omega
  -- Block boundary relation between level `sp` and `nextPair sp`
  have hblk_pos : ∀ k : ℤ,
      blkStart (fun b => (blk sp b).length) y (st + blkStart (fun a => (theta a).length) z k) =
      blkStart (fun b => (blk sp b).length) y st +
      blkStart (fun a => (blk (nextPair sp) a).length) z k := by
    have hcomp := blkStart_comp (fun b => blk sp b) theta hst
    have hlen_morph : ∀ a : SL,
        (applyMorph (fun b => blk sp b) (theta a)).length = (blk (nextPair sp) a).length := by
      intro a
      rw [nextPair_blk]
      have hHlen : ∀ (ph' : Bool) (u : List SL),
          (H sp ph' u).length = (applyMorph (fun b => blk sp b) u).length := by
        intro ph' u
        induction u generalizing ph' with
        | nil => rfl
        | cons b u ih => simp [H_cons, applyMorph_cons, applyPhase_length, ih]
      exact (hHlen false (theta a)).symm
    have hfun : (fun a => (applyMorph (fun b => blk sp b) (theta a)).length) =
        (fun a => (blk (nextPair sp) a).length) := funext hlen_morph
    intro k
    simpa [hfun] using hcomp k
  let ph' : Bool := if st % 2 = 0 then ph else !ph
  refine ⟨sh + blkStart (fun b => (blk sp b).length) y st, ph', ?_⟩
  intro k
  have hpos : sh + blkStart (fun b => (blk sp b).length) y st +
      blkStart (fun a => (blk (nextPair sp) a).length) z k =
      sh + blkStart (fun b => (blk sp b).length) y
        (st + blkStart (fun a => (theta a).length) z k) := by
    rw [hblk_pos k]; ring
  rw [hpos]
  have hsl := isHImage_slice_H hsh (st + blkStart (fun a => (theta a).length) z k) (theta (z k)).length
  rw [hst k] at hsl
  have hph_match : (if (st + blkStart (fun a => (theta a).length) z k) % 2 = 0 then ph else !ph) =
      (if k % 2 = 0 then ph' else !ph') := by
    have hp := hpar k
    dsimp [ph']
    by_cases hst0 : st % 2 = 0 <;> by_cases hk0 : k % 2 = 0
    · have h1 : (st + blkStart (fun a => (theta a).length) z k) % 2 = 0 := by omega
      simp [hst0, hk0, h1]
    · have h1 : (st + blkStart (fun a => (theta a).length) z k) % 2 ≠ 0 := by omega
      simp [hst0, hk0, h1]
    · have h1 : (st + blkStart (fun a => (theta a).length) z k) % 2 ≠ 0 := by omega
      simp [hst0, hk0, h1]
    · have h1 : (st + blkStart (fun a => (theta a).length) z k) % 2 = 0 := by omega
      simp [hst0, hk0, h1]
  rw [hph_match] at hsl
  have hH_blk : ∀ (phb : Bool) (a : SL),
      H sp phb (theta a) = applyPhase phb (blk (nextPair sp) a) := by
    intro phb a
    rw [nextPair_blk]
    cases phb with
    | false => rfl
    | true => simpa [applyPhase] using H_comp sp false (theta a)
  dsimp only at hsl
  rw [hH_blk] at hsl
  simpa [applyPhase_length] using hsl

/-- Periodicity lifts forward through `IsMorphImage` for non-erasing morphisms. -/
theorem periodicTwo_of_isMorphImage {α β : Type*} {f : α → List β}
    (hf : ∀ a, 0 < (f a).length) {x : ℤ → β} {y : ℤ → α}
    (hm : IsMorphImage f x y) (hpy : PeriodicTwo y) : PeriodicTwo x := by
  rcases hm with ⟨s, hs⟩
  rcases hpy with ⟨p, hp, hper⟩
  set P : ℤ := blkStart (fun a => (f a).length) y (p : ℤ)
  have hP_pos : 0 < P := by
    have := blkStart_strictMono hf y (show (0 : ℤ) < (p : ℤ) by omega)
    simpa [P] using this
  have hblk_shift : ∀ k : ℤ,
      blkStart (fun a => (f a).length) y (k + (p : ℤ)) =
        blkStart (fun a => (f a).length) y k + P := by
    intro k
    cases k with
    | ofNat n =>
      induction n with
      | zero => simp [P]
      | succ n ih =>
        have hadd : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
        have hcomm : Int.ofNat n + 1 + (p : ℤ) = (Int.ofNat n + (p : ℤ)) + 1 := by ring
        rw [hadd, hcomm, blkStart_succ, blkStart_succ, ih, hper (Int.ofNat n)]
        ring
    | negSucc n =>
      induction n with
      | zero =>
        have h1 := blkStart_succ (fun a => (f a).length) y (-1 + (p : ℤ))
        have h2 := blkStart_succ (fun a => (f a).length) y (-1)
        have hadd : (-1 : ℤ) + (p : ℤ) + 1 = (p : ℤ) := by ring
        rw [hadd] at h1
        simp only [Int.reduceNeg, neg_add_cancel, blkStart_zero] at h2
        rw [hper (-1)] at h1
        change blkStart (fun a => (f a).length) y (-1 + (p : ℤ)) =
          blkStart (fun a => (f a).length) y (-1) + P
        dsimp [P]; omega
      | succ n ih =>
        set k' : ℤ := Int.negSucc (n + 1)
        have hk_succ : k' + 1 = Int.negSucc n := by omega
        have h1 := blkStart_succ (fun a => (f a).length) y (k' + (p : ℤ))
        have h2 := blkStart_succ (fun a => (f a).length) y k'
        have hadd : k' + (p : ℤ) + 1 = Int.negSucc n + (p : ℤ) := by omega
        rw [hadd, hper k'] at h1
        rw [hk_succ] at h2
        omega
  refine ⟨Int.toNat P, by omega, ?_⟩
  intro n
  rcases exists_blkStart_bracket hf y (n - s) with ⟨k, hk1, hk2⟩
  set r : ℕ := Int.toNat (n - (s + blkStart (fun a => (f a).length) y k))
  have hr_cast : (r : ℤ) = n - (s + blkStart (fun a => (f a).length) y k) :=
    Int.toNat_of_nonneg (by omega)
  have hr_lt : r < (f (y k)).length := by
    have := blkStart_succ (fun a => (f a).length) y k
    omega
  have h1 := (sliceTwo_eq_iff x (s + blkStart (fun a => (f a).length) y k) (f (y k))).mp
    (hs k) r hr_lt
  have h2 := (sliceTwo_eq_iff x (s + blkStart (fun a => (f a).length) y (k + (p : ℤ)))
    (f (y (k + (p : ℤ))))).mp (hs (k + (p : ℤ))) r (by rw [hper k]; exact hr_lt)
  have harg1 : s + blkStart (fun a => (f a).length) y k + (r : ℤ) = n := by omega
  have harg2 : s + blkStart (fun a => (f a).length) y (k + (p : ℤ)) + (r : ℤ) =
      n + ((Int.toNat P : ℕ) : ℤ) := by
    rw [hblk_shift k]
    have hP_cast : ((Int.toNat P : ℕ) : ℤ) = P := Int.toNat_of_nonneg (by omega)
    omega
  rw [harg1] at h1
  rw [harg2] at h2
  rw [h1, h2]
  simp [hper k]

/-- Periodicity lifts forward through `IsHImage` (doubling the period to preserve alternating phase). -/
theorem periodicTwo_of_isHImage {sp : SuitablePair} {x : ℤ → Bool} {y : ℤ → SL}
    (hh : IsHImage sp x y) (hpy : PeriodicTwo y) : PeriodicTwo x := by
  rcases hh with ⟨s, ph, hs⟩
  rcases hpy with ⟨p, hp, hper⟩
  have hpos : ∀ a, 0 < (blk sp a).length := fun a => List.length_pos_of_ne_nil (blk_ne_nil sp a)
  set p2 : ℕ := 2 * p
  have hper2 : ∀ k : ℤ, y (k + (p2 : ℤ)) = y k := by
    intro k
    have : k + (p2 : ℤ) = (k + (p : ℤ)) + (p : ℤ) := by dsimp [p2]; ring
    rw [this, hper, hper]
  set P : ℤ := blkStart (fun a => (blk sp a).length) y (p2 : ℤ)
  have hP_pos : 0 < P := by
    have := blkStart_strictMono hpos y (show (0 : ℤ) < (p2 : ℤ) by dsimp [p2]; omega)
    simpa [P] using this
  have hblk_shift : ∀ k : ℤ,
      blkStart (fun a => (blk sp a).length) y (k + (p2 : ℤ)) =
        blkStart (fun a => (blk sp a).length) y k + P := by
    intro k
    cases k with
    | ofNat n =>
      induction n with
      | zero => simp [P]
      | succ n ih =>
        have hadd : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
        have hcomm : Int.ofNat n + 1 + (p2 : ℤ) = (Int.ofNat n + (p2 : ℤ)) + 1 := by ring
        rw [hadd, hcomm, blkStart_succ, blkStart_succ, ih, hper2 (Int.ofNat n)]
        ring
    | negSucc n =>
      induction n with
      | zero =>
        have h1 := blkStart_succ (fun a => (blk sp a).length) y (-1 + (p2 : ℤ))
        have h2 := blkStart_succ (fun a => (blk sp a).length) y (-1)
        have hadd : (-1 : ℤ) + (p2 : ℤ) + 1 = (p2 : ℤ) := by ring
        rw [hadd, hper2 (-1)] at h1
        simp only [Int.reduceNeg, neg_add_cancel, blkStart_zero] at h2
        change blkStart (fun a => (blk sp a).length) y (-1 + (p2 : ℤ)) =
          blkStart (fun a => (blk sp a).length) y (-1) + P
        dsimp [P]; omega
      | succ n ih =>
        set k' : ℤ := Int.negSucc (n + 1)
        have hk_succ : k' + 1 = Int.negSucc n := by omega
        have h1 := blkStart_succ (fun a => (blk sp a).length) y (k' + (p2 : ℤ))
        have h2 := blkStart_succ (fun a => (blk sp a).length) y k'
        have hadd : k' + (p2 : ℤ) + 1 = Int.negSucc n + (p2 : ℤ) := by omega
        rw [hadd, hper2 k'] at h1
        rw [hk_succ] at h2
        omega
  refine ⟨Int.toNat P, by omega, ?_⟩
  intro n
  rcases exists_blkStart_bracket hpos y (n - s) with ⟨k, hk1, hk2⟩
  set r : ℕ := Int.toNat (n - (s + blkStart (fun a => (blk sp a).length) y k))
  have hr_cast : (r : ℤ) = n - (s + blkStart (fun a => (blk sp a).length) y k) :=
    Int.toNat_of_nonneg (by omega)
  have hr_lt : r < (blk sp (y k)).length := by
    have := blkStart_succ (fun a => (blk sp a).length) y k
    omega
  have hpar_eq : (k + (p2 : ℤ)) % 2 = k % 2 := by dsimp [p2]; omega
  have h1 := (sliceTwo_eq_iff x (s + blkStart (fun a => (blk sp a).length) y k)
    (applyPhase (if k % 2 = 0 then ph else !ph) (blk sp (y k)))).mp
    (by simpa [applyPhase_length] using hs k) r (by simpa [applyPhase_length] using hr_lt)
  have h2 := (sliceTwo_eq_iff x (s + blkStart (fun a => (blk sp a).length) y (k + (p2 : ℤ)))
    (applyPhase (if (k + (p2 : ℤ)) % 2 = 0 then ph else !ph) (blk sp (y (k + (p2 : ℤ)))))).mp
    (by simpa [applyPhase_length] using hs (k + (p2 : ℤ))) r
    (by rw [applyPhase_length, hper2 k]; exact hr_lt)
  have harg1 : s + blkStart (fun a => (blk sp a).length) y k + (r : ℤ) = n := by omega
  have harg2 : s + blkStart (fun a => (blk sp a).length) y (k + (p2 : ℤ)) + (r : ℤ) =
      n + ((Int.toNat P : ℕ) : ℤ) := by
    rw [hblk_shift k]
    have hP_cast : ((Int.toNat P : ℕ) : ℤ) = P := Int.toNat_of_nonneg (by omega)
    omega
  rw [harg1] at h1
  rw [harg2] at h2
  rw [h1, h2]
  simp [hpar_eq, hper2 k]

/-! ## Section 4: Step 1 — Level-0 Structure Theorem -/

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Helper: build `ContainsXXXR` from an explicit witness `x` at the start of a word. -/
theorem containsXXXR_self (u : List Bool) (hu : u ≠ []) :
    ContainsXXXR (u ++ u ++ u.reverse) :=
  ⟨[], u, [], hu, by simp⟩

theorem avoidsXXXRTwo_no_pattern {x : ℤ → Bool} (hav : AvoidsXXXRTwo x)
    (u : List Bool) (hu : u ≠ []) (i : ℤ) :
    sliceTwo x i (u ++ u ++ u.reverse).length ≠ u ++ u ++ u.reverse := by
  intro h
  exact hav (u ++ u ++ u.reverse) ⟨i, h⟩ (containsXXXR_self u hu)

theorem avoidsXXXRTwo_no_triple {x : ℤ → Bool} (hav : AvoidsXXXRTwo x) (i : ℤ) (b : Bool) :
    ¬ (x i = b ∧ x (i + 1) = b ∧ x (i + 2) = b) := by
  rintro ⟨h0, h1, h2⟩
  apply avoidsXXXRTwo_no_pattern hav [b] (List.cons_ne_nil _ _) i
  apply sliceTwo_eq_of_len _ _ _ _ rfl
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
  rcases hk' with rfl | rfl | rfl <;> simp [h0, h1, h2]

theorem avoidsXXXRTwo_no_010110 {x : ℤ → Bool} (hav : AvoidsXXXRTwo x) (i : ℤ) (b : Bool) :
    ¬ (x i = b ∧ x (i + 1) = !b ∧ x (i + 2) = b ∧ x (i + 3) = !b ∧
       x (i + 4) = !b ∧ x (i + 5) = b) := by
  rintro ⟨h0, h1, h2, h3, h4, h5⟩
  apply avoidsXXXRTwo_no_pattern hav [b, !b] (List.cons_ne_nil _ _) i
  apply sliceTwo_eq_of_len _ _ _ _ rfl
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp at hk; omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4, h5]

theorem avoidsXXXRTwo_no_001001100 {x : ℤ → Bool} (hav : AvoidsXXXRTwo x) (i : ℤ) (b : Bool) :
    ¬ (x i = b ∧ x (i + 1) = b ∧ x (i + 2) = !b ∧ x (i + 3) = b ∧ x (i + 4) = b ∧
       x (i + 5) = !b ∧ x (i + 6) = !b ∧ x (i + 7) = b ∧ x (i + 8) = b) := by
  rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  apply avoidsXXXRTwo_no_pattern hav [b, b, !b] (List.cons_ne_nil _ _) i
  apply sliceTwo_eq_of_len _ _ _ _ rfl
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
    simp at hk; omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem avoidsXXXRTwo_no_010_cube {x : ℤ → Bool} (hav : AvoidsXXXRTwo x) (i : ℤ) (b : Bool) :
    ¬ (x i = b ∧ x (i + 1) = !b ∧ x (i + 2) = b ∧ x (i + 3) = b ∧ x (i + 4) = !b ∧
       x (i + 5) = b ∧ x (i + 6) = b ∧ x (i + 7) = !b ∧ x (i + 8) = b) := by
  rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  apply avoidsXXXRTwo_no_pattern hav [b, !b, b] (List.cons_ne_nil _ _) i
  apply sliceTwo_eq_of_len _ _ _ _ rfl
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
    simp at hk; omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem avoidsXXXRTwo_no_0110_cube {x : ℤ → Bool} (hav : AvoidsXXXRTwo x) (i : ℤ) (b : Bool) :
    ¬ (x i = b ∧ x (i + 1) = !b ∧ x (i + 2) = !b ∧ x (i + 3) = b ∧
       x (i + 4) = b ∧ x (i + 5) = !b ∧ x (i + 6) = !b ∧ x (i + 7) = b ∧
       x (i + 8) = b ∧ x (i + 9) = !b ∧ x (i + 10) = !b ∧ x (i + 11) = b) := by
  rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  apply avoidsXXXRTwo_no_pattern hav [b, !b, !b, b] (List.cons_ne_nil _ _) i
  apply sliceTwo_eq_of_len _ _ _ _ rfl
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by simp at hk; omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- `0101` (or `1010`) forces `01` (or `10`) immediately after it in any `xxx^R`-avoider. -/
theorem alt4_forces_next {x : ℤ → Bool} (hav : AvoidsXXXRTwo x) (i : ℤ) (b : Bool)
    (h0 : x i = b) (h1 : x (i + 1) = !b) (h2 : x (i + 2) = b) (h3 : x (i + 3) = !b) :
    x (i + 4) = b ∧ x (i + 5) = !b := by
  have h4 : x (i + 4) = b := by
    by_contra hne
    have h4' : x (i + 4) = !b := bool_eq_not_of_ne hne
    by_cases h5 : x (i + 5) = b
    · exact avoidsXXXRTwo_no_010110 hav i b ⟨h0, h1, h2, h3, h4', h5⟩
    · have h5' : x (i + 5) = !b := bool_eq_not_of_ne h5
      exact avoidsXXXRTwo_no_triple hav (i + 3) (!b)
        ⟨h3, by simpa [add_assoc] using h4', by simpa [add_assoc] using h5'⟩
  have h5 : x (i + 5) = !b := by
    by_contra hne
    have h5' : x (i + 5) = b := bool_eq_of_ne_not hne
    have h6 : x (i + 6) = !b := by
      by_contra hne6
      have h6' : x (i + 6) = b := bool_eq_of_ne_not hne6
      exact avoidsXXXRTwo_no_triple hav (i + 4) b
        ⟨h4, by simpa [add_assoc] using h5', by simpa [add_assoc] using h6'⟩
    exact avoidsXXXRTwo_no_010110 hav (i + 1) (!b)
      ⟨h1, by rw [Bool.not_not]; simpa [add_assoc] using h2,
       by simpa [add_assoc] using h3, by rw [Bool.not_not]; simpa [add_assoc] using h4,
       by rw [Bool.not_not]; simpa [add_assoc] using h5', by simpa [add_assoc] using h6⟩
  exact ⟨h4, h5⟩

theorem alt4_forces_tail {x : ℤ → Bool} (hav : AvoidsXXXRTwo x) (i : ℤ) (b : Bool)
    (h0 : x i = b) (h1 : x (i + 1) = !b) (h2 : x (i + 2) = b) (h3 : x (i + 3) = !b) :
    ∀ k : ℕ, x (i + (k : ℤ)) = if k % 2 = 0 then b else !b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2
    | 3 => simpa using h3
    | m + 4 =>
      have hm0 := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hm2 := ih (m + 2) (by omega)
      have hm3 := ih (m + 3) (by omega)
      by_cases hev : m % 2 = 0
      · have h1' : (m + 1) % 2 ≠ 0 := by omega
        have h2' : (m + 2) % 2 = 0 := by omega
        have h3' : (m + 3) % 2 ≠ 0 := by omega
        have h4' : (m + 4) % 2 = 0 := by omega
        simp only [hev, h1', h2', h3', ↓reduceIte] at hm0 hm1 hm2 hm3
        have hf := (alt4_forces_next hav (i + (m : ℤ)) b hm0
          (by simpa [add_assoc] using hm1)
          (by simpa [add_assoc] using hm2)
          (by simpa [add_assoc] using hm3)).1
        have harg : i + (m : ℤ) + 4 = i + ((m + 4 : ℕ) : ℤ) := by push_cast; ring
        rw [harg] at hf
        simpa [h4'] using hf
      · have h1' : (m + 1) % 2 = 0 := by omega
        have h2' : (m + 2) % 2 ≠ 0 := by omega
        have h3' : (m + 3) % 2 = 0 := by omega
        have h4' : (m + 4) % 2 ≠ 0 := by omega
        simp only [hev, h1', h2', h3', ↓reduceIte] at hm0 hm1 hm2 hm3
        have hf := (alt4_forces_next hav (i + (m : ℤ)) (!b) hm0
          (by rw [Bool.not_not]; simpa [add_assoc] using hm1)
          (by simpa [add_assoc] using hm2)
          (by rw [Bool.not_not]; simpa [add_assoc] using hm3)).1
        have harg : i + (m : ℤ) + 4 = i + ((m + 4 : ℕ) : ℤ) := by push_cast; ring
        rw [harg] at hf
        simpa [h4'] using hf

/-- Cut predicate for Level 0: `i` sits between `00|11` or `11|00`. -/
def isCutAt (x : ℤ → Bool) (i : ℤ) : Prop :=
  x (i - 2) = x (i - 1) ∧ x (i - 1) ≠ x i ∧ x i = x (i + 1)

theorem no_double_triple_chain {x : ℤ → Bool} (hav : AvoidsXXXRTwo x)
    (hno4 : ∀ j : ℤ, ¬ (x j ≠ x (j + 1) ∧ x (j + 1) ≠ x (j + 2) ∧ x (j + 2) ≠ x (j + 3)))
    (i : ℤ) (b : Bool) :
    ¬ (x i = b ∧ x (i + 1) = b ∧ x (i + 2) = !b ∧ x (i + 3) = !b ∧
       x (i + 4) = b ∧ x (i + 5) = b) := by
  -- One step left from `b b !b !b b b` forces `!b !b` immediately to its left!
  have hleft : ∀ (j : ℤ) (c : Bool),
      x j = c → x (j + 1) = c → x (j + 2) = !c → x (j + 3) = !c →
      x (j + 4) = c → x (j + 5) = c →
      x (j - 2) = !c ∧ x (j - 1) = !c := by
    intro j c h0 h1 h2 h3 h4 h5
    have hm1 : x (j - 1) = !c := by
      by_contra hne
      have hm1' : x (j - 1) = c := by cases h : x (j - 1) <;> cases c <;> simp_all
      exact avoidsXXXRTwo_no_triple hav (j - 1) c
        ⟨hm1', by simpa using h0, by simpa [show j - 1 + 2 = j + 1 by omega] using h1⟩
    have hm2 : x (j - 2) = !c := by
      by_contra hne
      have hm2' : x (j - 2) = c := by cases h : x (j - 2) <;> cases c <;> simp_all
      have hm3 : x (j - 3) = c := by
        by_contra hne3
        have hm3' : x (j - 3) = !c := by cases h : x (j - 3) <;> cases c <;> simp_all
        exact hno4 (j - 3) ⟨by rw [hm3', show j - 3 + 1 = j - 2 by omega, hm2']; cases c <;> decide,
          by rw [show j - 3 + 1 = j - 2 by omega, show j - 3 + 2 = j - 1 by omega, hm2', hm1]; cases c <;> decide,
          by rw [show j - 3 + 2 = j - 1 by omega, show j - 3 + 3 = j by omega, hm1, h0]; cases c <;> decide⟩
      exact avoidsXXXRTwo_no_001001100 hav (j - 3) c
        ⟨hm3, by simpa [show j - 3 + 1 = j - 2 by omega] using hm2',
         by simpa [show j - 3 + 2 = j - 1 by omega] using hm1,
         by simpa [show j - 3 + 3 = j by omega] using h0,
         by simpa [show j - 3 + 4 = j + 1 by omega] using h1,
         by simpa [show j - 3 + 5 = j + 2 by omega] using h2,
         by simpa [show j - 3 + 6 = j + 3 by omega] using h3,
         by simpa [show j - 3 + 7 = j + 4 by omega] using h4,
         by simpa [show j - 3 + 8 = j + 5 by omega] using h5⟩
    exact ⟨hm2, hm1⟩
  rintro ⟨h0, h1, h2, h3, h4, h5⟩
  rcases hleft i b h0 h1 h2 h3 h4 h5 with ⟨hm2, hm1⟩
  rcases hleft (i - 2) (!b) hm2 (by simpa [show i - 2 + 1 = i - 1 by omega] using hm1)
    (by rw [Bool.not_not]; simpa [show i - 2 + 2 = i by omega] using h0)
    (by rw [Bool.not_not]; simpa [show i - 2 + 3 = i + 1 by omega] using h1)
    (by simpa [show i - 2 + 4 = i + 2 by omega] using h2)
    (by simpa [show i - 2 + 5 = i + 3 by omega] using h3) with ⟨hm4, hm3⟩
  rw [Bool.not_not] at hm4 hm3
  have hm4' : x (i - 4) = b := by simpa [show i - 2 - 2 = i - 4 by omega] using hm4
  have hm3' : x (i - 3) = b := by simpa [show i - 2 - 1 = i - 3 by omega] using hm3
  rcases hleft (i - 4) b hm4' (by simpa [show i - 4 + 1 = i - 3 by omega] using hm3')
    (by simpa [show i - 4 + 2 = i - 2 by omega] using hm2)
    (by simpa [show i - 4 + 3 = i - 1 by omega] using hm1)
    (by simpa [show i - 4 + 4 = i by omega] using h0)
    (by simpa [show i - 4 + 5 = i + 1 by omega] using h1) with ⟨_, hm5⟩
  have hm5' : x (i - 5) = !b := by simpa [show i - 4 - 1 = i - 5 by omega] using hm5
  have h6 : x (i + 6) = !b := by
    by_contra hne
    have h6' : x (i + 6) = b := bool_eq_of_ne_not hne
    exact avoidsXXXRTwo_no_triple hav (i + 4) b
      ⟨h4, by simpa [add_assoc] using h5, by simpa [add_assoc] using h6'⟩
  exact avoidsXXXRTwo_no_0110_cube hav (i - 5) (!b)
    ⟨hm5', by rw [Bool.not_not]; simpa [show i - 5 + 1 = i - 4 by omega] using hm4',
     by rw [Bool.not_not]; simpa [show i - 5 + 2 = i - 3 by omega] using hm3',
     by simpa [show i - 5 + 3 = i - 2 by omega] using hm2,
     by simpa [show i - 5 + 4 = i - 1 by omega] using hm1,
     by rw [Bool.not_not]; simpa [show i - 5 + 5 = i by omega] using h0,
     by rw [Bool.not_not]; simpa [show i - 5 + 6 = i + 1 by omega] using h1,
     by simpa [show i - 5 + 7 = i + 2 by omega] using h2,
     by simpa [show i - 5 + 8 = i + 3 by omega] using h3,
     by rw [Bool.not_not]; simpa [show i - 5 + 9 = i + 4 by omega] using h4,
     by rw [Bool.not_not]; simpa [show i - 5 + 10 = i + 5 by omega] using h5,
     by simpa [show i - 5 + 11 = i + 6 by omega] using h6⟩

theorem cut_step_fwd {x : ℤ → Bool} (hav : AvoidsXXXRTwo x)
    (hno4 : ∀ j : ℤ, ¬ (x j ≠ x (j + 1) ∧ x (j + 1) ≠ x (j + 2) ∧ x (j + 2) ≠ x (j + 3)))
    {c : ℤ} (hc : isCutAt x c) :
    (sliceTwo x c 5 = applyPhase (x c) (blk level0Pair SL.S) ∧ isCutAt x (c + 5) ∧
      ∀ d : ℤ, c < d → d < c + 5 → ¬ isCutAt x d) ∨
    (sliceTwo x c 8 = applyPhase (x c) (blk level0Pair SL.L) ∧ isCutAt x (c + 8) ∧
      ∀ d : ℤ, c < d → d < c + 8 → ¬ isCutAt x d) := by
  generalize hb : x c = b
  rcases hc with ⟨hm21, hne, h01⟩
  have h0 : x c = b := hb
  have h1 : x (c + 1) = b := by rw [← hb]; exact h01.symm
  have hm1 : x (c - 1) = !b := bool_eq_not_of_ne (by rw [← hb]; exact hne)
  have hm2 : x (c - 2) = !b := by rw [hm21, hm1]
  have h2 : x (c + 2) = !b := by
    by_contra hne2
    have h2' : x (c + 2) = b := bool_eq_of_ne_not hne2
    exact avoidsXXXRTwo_no_triple hav c b ⟨h0, h1, h2'⟩
  have h3 : x (c + 3) = b := by
    by_contra hne3
    have h3' : x (c + 3) = !b := bool_eq_not_of_ne hne3
    exact no_double_triple_chain hav hno4 (c - 2) (!b)
      ⟨hm2, by simpa [show c - 2 + 1 = c - 1 by omega] using hm1,
       by rw [Bool.not_not]; simpa [show c - 2 + 2 = c by omega] using h0,
       by rw [Bool.not_not]; simpa [show c - 2 + 3 = c + 1 by omega] using h1,
       by simpa [show c - 2 + 4 = c + 2 by omega] using h2,
       by simpa [show c - 2 + 5 = c + 3 by omega] using h3'⟩
  have h4 : x (c + 4) = b := by
    by_contra hne4
    have h4' : x (c + 4) = !b := bool_eq_not_of_ne hne4
    exact hno4 (c + 1)
      ⟨by rw [h1, show c + 1 + 1 = c + 2 by omega, h2]; cases b <;> decide,
       by rw [show c + 1 + 1 = c + 2 by omega, show c + 1 + 2 = c + 3 by omega, h2, h3]; cases b <;> decide,
       by rw [show c + 1 + 2 = c + 3 by omega, show c + 1 + 3 = c + 4 by omega, h3, h4']; cases b <;> decide⟩
  have h5 : x (c + 5) = !b := by
    by_contra hne5
    have h5' : x (c + 5) = b := bool_eq_of_ne_not hne5
    exact avoidsXXXRTwo_no_triple hav (c + 3) b
      ⟨h3, by simpa [add_assoc] using h4, by simpa [add_assoc] using h5'⟩
  by_cases h6 : x (c + 6) = !b
  · left
    refine ⟨?_, ?_, ?_⟩
    · apply sliceTwo_eq_of_len _ _ _ _ (by cases b <;> rfl)
      intro k hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        rw [applyPhase_length] at hk; simp [level0Pair_blk_S] at hk; omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
        simp [level0Pair_blk_S, h0, h1, h2, h3, h4] <;>
        cases b <;> rfl
    · refine ⟨by rw [show c + 5 - 2 = c + 3 by omega, show c + 5 - 1 = c + 4 by omega, h3, h4],
              by rw [show c + 5 - 1 = c + 4 by omega, h4, h5]; cases b <;> decide,
              by rw [show c + 5 + 1 = c + 6 by omega, h5, h6]⟩
    · intro d hd1 hd2 hdc
      have hd' : d = c + 1 ∨ d = c + 2 ∨ d = c + 3 ∨ d = c + 4 := by omega
      rcases hd' with rfl | rfl | rfl | rfl
      · rcases hdc with ⟨_, hne', _⟩; rw [show c + 1 - 1 = c by omega, h0, h1] at hne'; exact hne' rfl
      · rcases hdc with ⟨_, _, heq'⟩; rw [show c + 2 + 1 = c + 3 by omega, h2, h3] at heq'; cases b <;> simp at heq'
      · rcases hdc with ⟨heq', _, _⟩; rw [show c + 3 - 2 = c + 1 by omega, show c + 3 - 1 = c + 2 by omega, h1, h2] at heq'; cases b <;> simp at heq'
      · rcases hdc with ⟨_, hne', _⟩; rw [show c + 4 - 1 = c + 3 by omega, h3, h4] at hne'; exact hne' rfl
  · right
    have h6' : x (c + 6) = b := bool_eq_of_ne_not h6
    have h7 : x (c + 7) = b := by
      by_contra hne7
      have h7' : x (c + 7) = !b := bool_eq_not_of_ne hne7
      exact hno4 (c + 4)
        ⟨by rw [h4, show c + 4 + 1 = c + 5 by omega, h5]; cases b <;> decide,
         by rw [show c + 4 + 1 = c + 5 by omega, show c + 4 + 2 = c + 6 by omega, h5, h6']; cases b <;> decide,
         by rw [show c + 4 + 2 = c + 6 by omega, show c + 4 + 3 = c + 7 by omega, h6', h7']; cases b <;> decide⟩
    have h8 : x (c + 8) = !b := by
      by_contra hne8
      have h8' : x (c + 8) = b := bool_eq_of_ne_not hne8
      exact avoidsXXXRTwo_no_triple hav (c + 6) b
        ⟨h6', by simpa [add_assoc] using h7, by simpa [add_assoc] using h8'⟩
    have h9 : x (c + 9) = !b := by
      by_contra hne9
      have h9' : x (c + 9) = b := bool_eq_of_ne_not hne9
      exact avoidsXXXRTwo_no_010_cube hav (c + 1) b
        ⟨h1, by simpa [add_assoc] using h2, by simpa [add_assoc] using h3,
         by simpa [add_assoc] using h4, by simpa [add_assoc] using h5,
         by simpa [add_assoc] using h6', by simpa [add_assoc] using h7,
         by simpa [add_assoc] using h8, by simpa [add_assoc] using h9'⟩
    refine ⟨?_, ?_, ?_⟩
    · apply sliceTwo_eq_of_len _ _ _ _ (by cases b <;> rfl)
      intro k hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
        rw [applyPhase_length] at hk; simp [level0Pair_blk_L] at hk; omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [level0Pair_blk_L, h0, h1, h2, h3, h4, h5, h6', h7] <;>
        cases b <;> rfl
    · refine ⟨by rw [show c + 8 - 2 = c + 6 by omega, show c + 8 - 1 = c + 7 by omega, h6', h7],
              by rw [show c + 8 - 1 = c + 7 by omega, h7, h8]; cases b <;> decide,
              by rw [show c + 8 + 1 = c + 9 by omega, h8, h9]⟩
    · intro d hd1 hd2 hdc
      have hd' : d = c + 1 ∨ d = c + 2 ∨ d = c + 3 ∨ d = c + 4 ∨
          d = c + 5 ∨ d = c + 6 ∨ d = c + 7 := by omega
      rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hdc with ⟨_, hne', _⟩; rw [show c + 1 - 1 = c by omega, h0, h1] at hne'; exact hne' rfl
      · rcases hdc with ⟨_, _, heq'⟩; rw [show c + 2 + 1 = c + 3 by omega, h2, h3] at heq'; cases b <;> simp at heq'
      · rcases hdc with ⟨heq', _, _⟩; rw [show c + 3 - 2 = c + 1 by omega, show c + 3 - 1 = c + 2 by omega, h1, h2] at heq'; cases b <;> simp at heq'
      · rcases hdc with ⟨_, hne', _⟩; rw [show c + 4 - 1 = c + 3 by omega, h3, h4] at hne'; exact hne' rfl
      · rcases hdc with ⟨_, _, heq'⟩; rw [show c + 5 + 1 = c + 6 by omega, h5, h6'] at heq'; cases b <;> simp at heq'
      · rcases hdc with ⟨heq', _, _⟩; rw [show c + 6 - 2 = c + 4 by omega, show c + 6 - 1 = c + 5 by omega, h4, h5] at heq'; cases b <;> simp at heq'
      · rcases hdc with ⟨_, hne', _⟩; rw [show c + 7 - 1 = c + 6 by omega, h6', h7] at hne'; exact hne' rfl

theorem cut_step_bwd {x : ℤ → Bool} (hav : AvoidsXXXRTwo x)
    (hno4 : ∀ j : ℤ, ¬ (x j ≠ x (j + 1) ∧ x (j + 1) ≠ x (j + 2) ∧ x (j + 2) ≠ x (j + 3)))
    {c : ℤ} (hc : isCutAt x c) :
    isCutAt x (c - 5) ∨ isCutAt x (c - 8) := by
  generalize hb : x (c - 1) = b
  rcases hc with ⟨hm21, hne, h01⟩
  have hm1 : x (c - 1) = b := hb
  have hm2 : x (c - 2) = b := by rw [hm21, hb]
  have h0 : x c = !b := bool_eq_not_of_ne (by rw [← hb]; exact hne.symm)
  have h1 : x (c + 1) = !b := by rw [← h01, h0]
  have hm3 : x (c - 3) = !b := by
    by_contra hne3
    have hm3' : x (c - 3) = b := bool_eq_of_ne_not hne3
    exact avoidsXXXRTwo_no_triple hav (c - 3) b
      ⟨hm3', by simpa [show c - 3 + 1 = c - 2 by omega] using hm2,
       by simpa [show c - 3 + 2 = c - 1 by omega] using hm1⟩
  have hm4 : x (c - 4) = b := by
    by_contra hne4
    have hm4' : x (c - 4) = !b := bool_eq_not_of_ne hne4
    exact no_double_triple_chain hav hno4 (c - 4) (!b)
      ⟨hm4', by simpa [show c - 4 + 1 = c - 3 by omega] using hm3,
       by rw [Bool.not_not]; simpa [show c - 4 + 2 = c - 2 by omega] using hm2,
       by rw [Bool.not_not]; simpa [show c - 4 + 3 = c - 1 by omega] using hm1,
       by simpa [show c - 4 + 4 = c by omega] using h0,
       by simpa [show c - 4 + 5 = c + 1 by omega] using h1⟩
  have hm5 : x (c - 5) = b := by
    by_contra hne5
    have hm5' : x (c - 5) = !b := bool_eq_not_of_ne hne5
    exact hno4 (c - 5)
      ⟨by rw [hm5', show c - 5 + 1 = c - 4 by omega, hm4]; cases b <;> decide,
       by rw [show c - 5 + 1 = c - 4 by omega, show c - 5 + 2 = c - 3 by omega, hm4, hm3]; cases b <;> decide,
       by rw [show c - 5 + 2 = c - 3 by omega, show c - 5 + 3 = c - 2 by omega, hm3, hm2]; cases b <;> decide⟩
  have hm6 : x (c - 6) = !b := by
    by_contra hne6
    have hm6' : x (c - 6) = b := bool_eq_of_ne_not hne6
    exact avoidsXXXRTwo_no_triple hav (c - 6) b
      ⟨hm6', by simpa [show c - 6 + 1 = c - 5 by omega] using hm5,
       by simpa [show c - 6 + 2 = c - 4 by omega] using hm4⟩
  by_cases hm7 : x (c - 7) = !b
  · left
    refine ⟨by rw [show c - 5 - 2 = c - 7 by omega, show c - 5 - 1 = c - 6 by omega, hm7, hm6],
            by rw [show c - 5 - 1 = c - 6 by omega, hm6, hm5]; cases b <;> decide,
            by rw [show c - 5 + 1 = c - 4 by omega, hm5, hm4]⟩
  · right
    have hm7' : x (c - 7) = b := bool_eq_of_ne_not hm7
    have hm8 : x (c - 8) = b := by
      by_contra hne8
      have hm8' : x (c - 8) = !b := bool_eq_not_of_ne hne8
      exact hno4 (c - 8)
        ⟨by rw [hm8', show c - 8 + 1 = c - 7 by omega, hm7']; cases b <;> decide,
         by rw [show c - 8 + 1 = c - 7 by omega, show c - 8 + 2 = c - 6 by omega, hm7', hm6]; cases b <;> decide,
         by rw [show c - 8 + 2 = c - 6 by omega, show c - 8 + 3 = c - 5 by omega, hm6, hm5]; cases b <;> decide⟩
    have hm9 : x (c - 9) = !b := by
      by_contra hne9
      have hm9' : x (c - 9) = b := bool_eq_of_ne_not hne9
      exact avoidsXXXRTwo_no_triple hav (c - 9) b
        ⟨hm9', by simpa [show c - 9 + 1 = c - 8 by omega] using hm8,
         by simpa [show c - 9 + 2 = c - 7 by omega] using hm7'⟩
    have hm10 : x (c - 10) = !b := by
      by_contra hne10
      have hm10' : x (c - 10) = b := bool_eq_of_ne_not hne10
      exact avoidsXXXRTwo_no_010_cube hav (c - 10) b
        ⟨hm10', by simpa [show c - 10 + 1 = c - 9 by omega] using hm9,
         by simpa [show c - 10 + 2 = c - 8 by omega] using hm8,
         by simpa [show c - 10 + 3 = c - 7 by omega] using hm7',
         by simpa [show c - 10 + 4 = c - 6 by omega] using hm6,
         by simpa [show c - 10 + 5 = c - 5 by omega] using hm5,
         by simpa [show c - 10 + 6 = c - 4 by omega] using hm4,
         by simpa [show c - 10 + 7 = c - 3 by omega] using hm3,
         by simpa [show c - 10 + 8 = c - 2 by omega] using hm2⟩
    refine ⟨by rw [show c - 8 - 2 = c - 10 by omega, show c - 8 - 1 = c - 9 by omega, hm10, hm9],
            by rw [show c - 8 - 1 = c - 9 by omega, hm9, hm8]; cases b <;> decide,
            by rw [show c - 8 + 1 = c - 7 by omega, hm8, hm7']⟩

theorem exists_cut_of_no_alt4 {x : ℤ → Bool} (hav : AvoidsXXXRTwo x)
    (hno4 : ∀ j : ℤ, ¬ (x j ≠ x (j + 1) ∧ x (j + 1) ≠ x (j + 2) ∧ x (j + 2) ≠ x (j + 3))) :
    ∃ c : ℤ, isCutAt x c := by
  have hex_pair : ∃ i : ℤ, x i = x (i + 1) := by
    by_contra hnone
    push Not at hnone
    exact hno4 0 ⟨hnone 0, hnone 1, hnone 2⟩
  rcases hex_pair with ⟨i, hi⟩
  generalize hb : x i = b
  have h0 : x i = b := hb
  have h1 : x (i + 1) = b := by rw [← hb]; exact hi.symm
  have h2 : x (i + 2) = !b := by
    by_contra hne; have h2' : x (i + 2) = b := bool_eq_of_ne_not hne
    exact avoidsXXXRTwo_no_triple hav i b ⟨h0, h1, h2'⟩
  by_cases h3 : x (i + 3) = !b
  · exact ⟨i + 2, by rw [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega, h0, h1],
           by rw [show i + 2 - 1 = i + 1 by omega, h1, h2]; cases b <;> decide,
           by rw [show i + 2 + 1 = i + 3 by omega, h2, h3]⟩
  · have h3' : x (i + 3) = b := bool_eq_of_ne_not h3
    have h4 : x (i + 4) = b := by
      by_contra hne; have h4' : x (i + 4) = !b := bool_eq_not_of_ne hne
      exact hno4 (i + 1)
        ⟨by rw [h1, show i + 1 + 1 = i + 2 by omega, h2]; cases b <;> decide,
         by rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega, h2, h3']; cases b <;> decide,
         by rw [show i + 1 + 2 = i + 3 by omega, show i + 1 + 3 = i + 4 by omega, h3', h4']; cases b <;> decide⟩
    have h5 : x (i + 5) = !b := by
      by_contra hne; have h5' : x (i + 5) = b := bool_eq_of_ne_not hne
      exact avoidsXXXRTwo_no_triple hav (i + 3) b
        ⟨h3', by simpa [add_assoc] using h4, by simpa [add_assoc] using h5'⟩
    by_cases h6 : x (i + 6) = !b
    · exact ⟨i + 5, by rw [show i + 5 - 2 = i + 3 by omega, show i + 5 - 1 = i + 4 by omega, h3', h4],
             by rw [show i + 5 - 1 = i + 4 by omega, h4, h5]; cases b <;> decide,
             by rw [show i + 5 + 1 = i + 6 by omega, h5, h6]⟩
    · have h6' : x (i + 6) = b := bool_eq_of_ne_not h6
      have h7 : x (i + 7) = b := by
        by_contra hne; have h7' : x (i + 7) = !b := bool_eq_not_of_ne hne
        exact hno4 (i + 4)
          ⟨by rw [h4, show i + 4 + 1 = i + 5 by omega, h5]; cases b <;> decide,
           by rw [show i + 4 + 1 = i + 5 by omega, show i + 4 + 2 = i + 6 by omega, h5, h6']; cases b <;> decide,
           by rw [show i + 4 + 2 = i + 6 by omega, show i + 4 + 3 = i + 7 by omega, h6', h7']; cases b <;> decide⟩
      have h8 : x (i + 8) = !b := by
        by_contra hne; have h8' : x (i + 8) = b := bool_eq_of_ne_not hne
        exact avoidsXXXRTwo_no_triple hav (i + 6) b
          ⟨h6', by simpa [add_assoc] using h7, by simpa [add_assoc] using h8'⟩
      by_cases h9 : x (i + 9) = !b
      · exact ⟨i + 8, by rw [show i + 8 - 2 = i + 6 by omega, show i + 8 - 1 = i + 7 by omega, h6', h7],
               by rw [show i + 8 - 1 = i + 7 by omega, h7, h8]; cases b <;> decide,
               by rw [show i + 8 + 1 = i + 9 by omega, h8, h9]⟩
      · have h9' : x (i + 9) = b := bool_eq_of_ne_not h9
        exfalso
        exact avoidsXXXRTwo_no_010_cube hav (i + 1) b
          ⟨h1, by simpa [add_assoc] using h2, by simpa [add_assoc] using h3',
           by simpa [add_assoc] using h4, by simpa [add_assoc] using h5,
           by simpa [add_assoc] using h6', by simpa [add_assoc] using h7,
           by simpa [add_assoc] using h8, by simpa [add_assoc] using h9'⟩

/-- **Step 1 of factor-language rigidity**: Every two-sided recurrent binary word avoiding `x x x^R` is
either periodic or an `H`-image at Level 0 of a two-sided recurrent `y : ℤ → SL`. The proof uses
period 2 in the alternating case. -/
theorem level0_structure {x : ℤ → Bool} (hrec : RecurrentTwo x) (hav : AvoidsXXXRTwo x) :
    PeriodicTwo x ∨ ∃ y : ℤ → SL, IsHImage level0Pair x y ∧ RecurrentTwo y := by
  by_cases halt : ∃ j : ℤ, x j ≠ x (j + 1) ∧ x (j + 1) ≠ x (j + 2) ∧ x (j + 2) ≠ x (j + 3)
  · -- Case 1: `0101` or `1010` occurs => `x` must be `(01)^ℤ` (period 2)
    left
    rcases halt with ⟨j₀, hj1, hj2, hj3⟩
    by_cases hall : ∀ i : ℤ, x i ≠ x (i + 1)
    · refine ⟨2, by decide, ?_⟩
      intro n
      have h1 := hall n
      have h2 := hall (n + 1)
      have harg : n + (2 : ℕ) = (n + 1) + 1 := by omega
      rw [harg]
      cases hxn : x n <;> cases hxn1 : x (n + 1) <;> cases hxn2 : x (n + 1 + 1) <;> simp_all
    · -- Otherwise some `j` has `x j = x (j + 1)`, while `x` alternates forever from `j₀`
      exfalso
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have htail := alt4_forces_tail hav j₀ (x j₀) rfl
        (by cases h0 : x j₀ <;> cases h1 : x (j₀ + 1) <;> simp_all)
        (by cases h0 : x j₀ <;> cases h1 : x (j₀ + 1) <;> cases h2 : x (j₀ + 2) <;> simp_all)
        (by cases h0 : x j₀ <;> cases h1 : x (j₀ + 1) <;> cases h2 : x (j₀ + 2) <;> cases h3 : x (j₀ + 3) <;> simp_all)
      have hi₀_lt : i₀ < j₀ := by
        by_contra hge
        have h1 := htail (Int.toNat (i₀ - j₀))
        have h2 := htail (Int.toNat (i₀ - j₀) + 1)
        have ha1 : j₀ + (Int.toNat (i₀ - j₀) : ℤ) = i₀ := by omega
        have ha2 : j₀ + ((Int.toNat (i₀ - j₀) + 1 : ℕ) : ℤ) = i₀ + 1 := by omega
        rw [ha1] at h1; rw [ha2] at h2
        rw [h1, h2] at hi₀
        by_cases hev : Int.toNat (i₀ - j₀) % 2 = 0
        · have hne : (Int.toNat (i₀ - j₀) + 1) % 2 ≠ 0 := by omega
          simp [hev, hne] at hi₀
        · have hev' : (Int.toNat (i₀ - j₀) + 1) % 2 = 0 := by omega
          simp [hev, hev'] at hi₀
      -- Find the largest `m < j₀` with `x m = x (m + 1)`
      have hex_max : ∃ m : ℤ, x m = x (m + 1) ∧ ∀ t : ℤ, m < t → x t ≠ x (t + 1) := by
        have haux : ∀ (d : ℕ) (a : ℤ), x a = x (a + 1) →
            (∀ t : ℤ, a + (d : ℤ) < t → x t ≠ x (t + 1)) →
            ∃ m : ℤ, x m = x (m + 1) ∧ ∀ t : ℤ, m < t → x t ≠ x (t + 1) := by
          intro d
          induction d with
          | zero => intro a ha hgt; exact ⟨a, ha, by simpa using hgt⟩
          | succ d ih =>
            intro a ha hgt
            by_cases hlast : x (a + ((d + 1 : ℕ) : ℤ)) = x (a + ((d + 1 : ℕ) : ℤ) + 1)
            · exact ⟨a + ((d + 1 : ℕ) : ℤ), hlast, hgt⟩
            · refine ih a ha ?_
              intro t ht
              by_cases hteq : t = a + ((d + 1 : ℕ) : ℤ)
              · subst hteq; exact hlast
              · exact hgt t (by omega)
        refine haux (Int.toNat (j₀ - i₀)) i₀ hi₀ ?_
        intro t ht
        have ht_ge : j₀ ≤ t := by omega
        have h1 := htail (Int.toNat (t - j₀))
        have h2 := htail (Int.toNat (t - j₀) + 1)
        have ha1 : j₀ + (Int.toNat (t - j₀) : ℤ) = t := by omega
        have ha2 : j₀ + ((Int.toNat (t - j₀) + 1 : ℕ) : ℤ) = t + 1 := by omega
        rw [ha1] at h1; rw [ha2] at h2
        rw [h1, h2]
        by_cases hev : Int.toNat (t - j₀) % 2 = 0
        · have hne : (Int.toNat (t - j₀) + 1) % 2 ≠ 0 := by omega
          simp [hev, hne]
        · have hev' : (Int.toNat (t - j₀) + 1) % 2 = 0 := by omega
          simp [hev, hev']
      rcases hex_max with ⟨m, hm_eq, hm_alt⟩
      set w := sliceTwo x m 5
      rcases hrec w ⟨m, by simp [w]⟩ with ⟨p₁, p₂, hp12, hp1, hp2⟩
      have hw_get : ∀ (k : ℕ) (hk : k < 5), w[k]'(by simp [w]; omega) = x (m + (k : ℤ)) :=
        fun k hk => by simpa [w] using sliceTwo_getElem x m 5 k hk
      have h1 : ∀ (k : ℕ), k < 5 → x (p₁ + (k : ℤ)) = x (m + (k : ℤ)) := by
        intro k hk
        have := (sliceTwo_eq_iff x p₁ w).mp hp1 k (by simp [w]; omega)
        rwa [hw_get k hk] at this
      have h2 : ∀ (k : ℕ), k < 5 → x (p₂ + (k : ℤ)) = x (m + (k : ℤ)) := by
        intro k hk
        have := (sliceTwo_eq_iff x p₂ w).mp hp2 k (by simp [w]; omega)
        rwa [hw_get k hk] at this
      -- From `p₁ + 1`, `x` starts with `alt4` (`m+1, m+2, m+3, m+4` alternate), so `x` alternates forever from `p₁ + 1`!
      generalize hb : x (m + 1) = b
      have hm2 : x (m + 2) = !b := by
        have := hm_alt (m + 1) (by omega)
        rw [show m + 1 + 1 = m + 2 by omega, hb] at this
        exact bool_eq_not_of_ne this.symm
      have hm3 : x (m + 3) = b := by
        have := hm_alt (m + 2) (by omega)
        rw [show m + 2 + 1 = m + 3 by omega, hm2] at this
        exact bool_eq_of_ne_not this.symm
      have hm4 : x (m + 4) = !b := by
        have := hm_alt (m + 3) (by omega)
        rw [show m + 3 + 1 = m + 4 by omega, hm3] at this
        exact bool_eq_not_of_ne this.symm
      have htail1 := alt4_forces_tail hav (p₁ + 1) b
        (by simpa [add_assoc, hb] using h1 1 (by decide))
        (by simpa [add_assoc, hm2] using h1 2 (by decide))
        (by simpa [add_assoc, hm3] using h1 3 (by decide))
        (by simpa [add_assoc, hm4] using h1 4 (by decide))
      -- Yet `x p₂ = x (p₂ + 1)` with `p₂ ≥ p₁ + 1`!
      have hp2_eq : x p₂ = x (p₂ + 1) := by
        have h20 : x p₂ = x m := by simpa using h2 0 (by decide)
        have h21 : x (p₂ + 1) = x (m + 1) := by simpa using h2 1 (by decide)
        rw [h20, h21, hm_eq]
      have hd1 := htail1 (Int.toNat (p₂ - (p₁ + 1)))
      have hd2 := htail1 (Int.toNat (p₂ - (p₁ + 1)) + 1)
      have ha1 : p₁ + 1 + (Int.toNat (p₂ - (p₁ + 1)) : ℤ) = p₂ := by omega
      have ha2 : p₁ + 1 + ((Int.toNat (p₂ - (p₁ + 1)) + 1 : ℕ) : ℤ) = p₂ + 1 := by omega
      rw [ha1] at hd1; rw [ha2] at hd2
      rw [hd1, hd2] at hp2_eq
      by_cases hev : Int.toNat (p₂ - (p₁ + 1)) % 2 = 0
      · have hne : (Int.toNat (p₂ - (p₁ + 1)) + 1) % 2 ≠ 0 := by omega
        simp [hev, hne] at hp2_eq
      · have hev' : (Int.toNat (p₂ - (p₁ + 1)) + 1) % 2 = 0 := by omega
        simp [hev, hev'] at hp2_eq
  · -- Case 2: No `0101` or `1010` => intrinsic Level-0 cut decomposition
    right
    push Not at halt
    have hno4 : ∀ j : ℤ, ¬ (x j ≠ x (j + 1) ∧ x (j + 1) ≠ x (j + 2) ∧ x (j + 2) ≠ x (j + 3)) :=
      fun j ⟨h1, h2, h3⟩ => h3 (halt j h1 h2)
    rcases exists_cut_of_no_alt4 hav hno4 with ⟨c₀, hc₀⟩
    -- Next and previous cut functions
    let nextCut (c : ℤ) : ℤ := if x (c + 5) = x (c + 6) then c + 5 else c + 8
    let prevCut (c : ℤ) : ℤ := if x (c - 6) = x (c - 7) then c - 5 else c - 8
    have hnext_spec : ∀ {c : ℤ}, isCutAt x c →
        isCutAt x (nextCut c) ∧
        (∀ d : ℤ, c < d → d < nextCut c → ¬ isCutAt x d) ∧
        ((nextCut c = c + 5 ∧ sliceTwo x c 5 = applyPhase (x c) (blk level0Pair SL.S)) ∨
         (nextCut c = c + 8 ∧ sliceTwo x c 8 = applyPhase (x c) (blk level0Pair SL.L))) ∧
        x (nextCut c) = !(x c) := by
      intro c hc
      rcases cut_step_fwd hav hno4 hc with ⟨hsl, hcut5, hnone⟩ | ⟨hsl, hcut8, hnone⟩
      · have h56 : x (c + 5) = x (c + 6) := by
          simpa [show c + 5 + 1 = c + 6 by omega] using hcut5.2.2
        have hnc : nextCut c = c + 5 := by dsimp [nextCut]; simp [h56]
        have hflip : x (c + 5) = !(x c) := by
          have h4 := (sliceTwo_eq_iff x c (applyPhase (x c) (blk level0Pair SL.S))).mp
            (by simpa [applyPhase_length, level0Pair_blk_S] using hsl) 4
            (by cases x c <;> decide)
          have h4' : x (c + 4) = x c := by
            cases hxc : x c <;> simp [hxc, level0Pair_blk_S] at h4 ⊢ <;> exact h4
          have hne := hcut5.2.1
          rw [show c + 5 - 1 = c + 4 by omega, h4'] at hne
          exact bool_eq_not_of_ne hne.symm
        rw [hnc]
        exact ⟨hcut5, hnone, Or.inl ⟨rfl, hsl⟩, hflip⟩
      · have h56_ne : x (c + 5) ≠ x (c + 6) := by
          have h5 := (sliceTwo_eq_iff x c (applyPhase (x c) (blk level0Pair SL.L))).mp
            (by simpa [applyPhase_length, level0Pair_blk_L] using hsl) 5
            (by cases x c <;> decide)
          have h6 := (sliceTwo_eq_iff x c (applyPhase (x c) (blk level0Pair SL.L))).mp
            (by simpa [applyPhase_length, level0Pair_blk_L] using hsl) 6
            (by cases x c <;> decide)
          cases hxc : x c <;> simp [hxc, level0Pair_blk_L] at h5 h6 <;> rw [h5, h6] <;> decide
        have hnc : nextCut c = c + 8 := by dsimp [nextCut]; simp [h56_ne]
        have hflip : x (c + 8) = !(x c) := by
          have h7 := (sliceTwo_eq_iff x c (applyPhase (x c) (blk level0Pair SL.L))).mp
            (by simpa [applyPhase_length, level0Pair_blk_L] using hsl) 7
            (by cases x c <;> decide)
          have h7' : x (c + 7) = x c := by
            cases hxc : x c <;> simp [hxc, level0Pair_blk_L] at h7 ⊢ <;> exact h7
          have hne := hcut8.2.1
          rw [show c + 8 - 1 = c + 7 by omega, h7'] at hne
          exact bool_eq_not_of_ne hne.symm
        rw [hnc]
        exact ⟨hcut8, hnone, Or.inr ⟨rfl, hsl⟩, hflip⟩
    have hprev_spec : ∀ {c : ℤ}, isCutAt x c →
        isCutAt x (prevCut c) ∧ nextCut (prevCut c) = c := by
      intro c hc
      rcases cut_step_bwd hav hno4 hc with hcut5 | hcut8
      · have h67 : x (c - 6) = x (c - 7) := by
          have := hcut5.1
          rw [show c - 5 - 2 = c - 7 by omega, show c - 5 - 1 = c - 6 by omega] at this
          exact this.symm
        have hpc : prevCut c = c - 5 := by dsimp [prevCut]; simp [h67]
        rw [hpc]
        refine ⟨hcut5, ?_⟩
        have h56 : x (c - 5 + 5) = x (c - 5 + 6) := by
          simpa [show c - 5 + 5 = c by omega, show c - 5 + 6 = c + 1 by omega] using hc.2.2
        dsimp [nextCut]; simp only [h56, ↓reduceIte]; omega
      · have h67_ne : x (c - 6) ≠ x (c - 7) := by
          rcases hnext_spec hcut8 with ⟨_, hnone, hcases, _⟩
          rcases hcases with ⟨h5, hsl⟩ | ⟨h8, hsl⟩
          · have h1 := (sliceTwo_eq_iff x (c - 8) (applyPhase (x (c - 8)) (blk level0Pair SL.S))).mp
              (by simpa [applyPhase_length, level0Pair_blk_S] using hsl) 1
              (by cases x (c - 8) <;> decide)
            have h2 := (sliceTwo_eq_iff x (c - 8) (applyPhase (x (c - 8)) (blk level0Pair SL.S))).mp
              (by simpa [applyPhase_length, level0Pair_blk_S] using hsl) 2
              (by cases x (c - 8) <;> decide)
            have ha1 : c - 8 + (1 : ℕ) = c - 7 := by omega
            have ha2 : c - 8 + (2 : ℕ) = c - 6 := by omega
            rw [ha1] at h1; rw [ha2] at h2
            cases hx8 : x (c - 8) <;> simp [hx8, level0Pair_blk_S] at h1 h2 <;> rw [h1, h2] <;> decide
          · have h1 := (sliceTwo_eq_iff x (c - 8) (applyPhase (x (c - 8)) (blk level0Pair SL.L))).mp
              (by simpa [applyPhase_length, level0Pair_blk_L] using hsl) 1
              (by cases x (c - 8) <;> decide)
            have h2 := (sliceTwo_eq_iff x (c - 8) (applyPhase (x (c - 8)) (blk level0Pair SL.L))).mp
              (by simpa [applyPhase_length, level0Pair_blk_L] using hsl) 2
              (by cases x (c - 8) <;> decide)
            have ha1 : c - 8 + (1 : ℕ) = c - 7 := by omega
            have ha2 : c - 8 + (2 : ℕ) = c - 6 := by omega
            rw [ha1] at h1; rw [ha2] at h2
            cases hx8 : x (c - 8) <;> simp [hx8, level0Pair_blk_L] at h1 h2 <;> rw [h1, h2] <;> decide
        have hpc : prevCut c = c - 8 := by dsimp [prevCut]; simp [h67_ne]
        rw [hpc]
        refine ⟨hcut8, ?_⟩
        rcases hnext_spec hcut8 with ⟨_, hnone, hcases, _⟩
        rcases hcases with ⟨h5, _⟩ | ⟨h8, _⟩
        · exfalso
          -- If `nextCut (c - 8) = c - 3`, then `c - 3` is a cut; stepping forward from `c - 3` gives `c + 2` or `c + 5` with NO cut strictly between `c - 3` and `nextCut (c - 3)`, contradicting `isCutAt x c`!
          have hcut3 : isCutAt x (c - 3) := by
            have := (hnext_spec hcut8).1; rw [h5] at this; simpa [show c - 8 + 5 = c - 3 by omega] using this
          rcases hnext_spec hcut3 with ⟨_, hnone3, hcases3, _⟩
          have hlt : c < nextCut (c - 3) := by
            rcases hcases3 with ⟨h', _⟩ | ⟨h', _⟩ <;> omega
          exact hnone3 c (by omega) hlt hc
        · omega
    -- Define the bi-infinite cut sequence `cut : ℤ → ℤ`
    let cutPos : ℕ → ℤ := fun n => nextCut^[n] c₀
    let cutNeg : ℕ → ℤ := fun n => prevCut^[n] c₀
    let cut : ℤ → ℤ
      | Int.ofNat n => cutPos n
      | Int.negSucc n => cutNeg (n + 1)
    have hcut_isCut : ∀ k : ℤ, isCutAt x (cut k) := by
      intro k
      cases k with
      | ofNat n =>
        induction n with
        | zero => exact hc₀
        | succ n ih =>
          change isCutAt x (nextCut^[n + 1] c₀)
          rw [Function.iterate_succ_apply']
          exact (hnext_spec ih).1
      | negSucc n =>
        induction n with
        | zero =>
          change isCutAt x (prevCut c₀)
          exact (hprev_spec hc₀).1
        | succ n ih =>
          change isCutAt x (prevCut^[n + 2] c₀)
          rw [Function.iterate_succ_apply']
          exact (hprev_spec ih).1
    have hcut_step : ∀ k : ℤ, cut (k + 1) = nextCut (cut k) := by
      intro k
      cases k with
      | ofNat n =>
        change nextCut^[n + 1] c₀ = nextCut (nextCut^[n] c₀)
        exact Function.iterate_succ_apply' nextCut n c₀
      | negSucc n =>
        cases n with
        | zero =>
          change c₀ = nextCut (prevCut c₀)
          exact (hprev_spec hc₀).2.symm
        | succ m =>
          have hadd : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
          rw [hadd]
          change prevCut^[m + 1] c₀ = nextCut (prevCut^[m + 2] c₀)
          rw [Function.iterate_succ_apply' prevCut (m + 1) c₀]
          have hcm : isCutAt x (prevCut^[m + 1] c₀) := hcut_isCut (Int.negSucc m)
          exact (hprev_spec hcm).2.symm
    let y : ℤ → SL := fun k => if cut (k + 1) = cut k + 5 then SL.S else SL.L
    have hy_step : ∀ k : ℤ,
        cut (k + 1) = cut k + ((blk level0Pair (y k)).length : ℤ) ∧
        sliceTwo x (cut k) (blk level0Pair (y k)).length =
          applyPhase (x (cut k)) (blk level0Pair (y k)) := by
      intro k
      rcases (hnext_spec (hcut_isCut k)).2.2.1 with ⟨h5, hsl⟩ | ⟨h8, hsl⟩
      · rw [← hcut_step k] at h5
        have hyk : y k = SL.S := by dsimp [y]; simp [h5]
        rw [hyk]
        exact ⟨by simpa [level0Pair_blk_S] using h5, by simpa [level0Pair_blk_S] using hsl⟩
      · rw [← hcut_step k] at h8
        have hne5 : cut (k + 1) ≠ cut k + 5 := by omega
        have hyk : y k = SL.L := by dsimp [y]; simp [hne5]
        rw [hyk]
        exact ⟨by simpa [level0Pair_blk_L] using h8, by simpa [level0Pair_blk_L] using hsl⟩
    have hcut_eq_blkStart : ∀ k : ℤ,
        cut k = c₀ + blkStart (fun a => (blk level0Pair a).length) y k := by
      intro k
      cases k with
      | ofNat n =>
        induction n with
        | zero => simp [cut, cutPos]
        | succ n ih =>
          have hadd : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
          rw [hadd, (hy_step (Int.ofNat n)).1, ih, blkStart_succ]; ring
      | negSucc n =>
        induction n with
        | zero =>
          have h1 := (hy_step (-1)).1
          have h2 := blkStart_succ (fun a => (blk level0Pair a).length) y (-1)
          simp only [Int.reduceNeg, neg_add_cancel, blkStart_zero] at h1 h2
          change cut (-1) = c₀ + blkStart (fun a => (blk level0Pair a).length) y (-1)
          have hc0' : cut 0 = c₀ := rfl
          rw [hc0'] at h1
          omega
        | succ n ih =>
          set k' : ℤ := Int.negSucc (n + 1)
          have hk_succ : k' + 1 = Int.negSucc n := by omega
          have h1 := (hy_step k').1
          have h2 := blkStart_succ (fun a => (blk level0Pair a).length) y k'
          rw [hk_succ] at h1 h2
          omega
    have hcut_color : ∀ k : ℤ, x (cut k) = if k % 2 = 0 then x c₀ else !(x c₀) := by
      intro k
      cases k with
      | ofNat n =>
        induction n with
        | zero => simp [cut, cutPos]
        | succ n ih =>
          have hadd : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
          rw [hadd, hcut_step, (hnext_spec (hcut_isCut (Int.ofNat n))).2.2.2, ih]
          by_cases h0 : (Int.ofNat n) % 2 = 0
          · have h1 : (Int.ofNat n + 1) % 2 ≠ 0 := by omega
            simp only [h0, h1, ↓reduceIte]
          · have h1 : (Int.ofNat n + 1) % 2 = 0 := by omega
            simp only [h0, h1, ↓reduceIte, Bool.not_not]
      | negSucc n =>
        induction n with
        | zero =>
          have hfl := (hnext_spec (hcut_isCut (-1))).2.2.2
          rw [← hcut_step (-1)] at hfl
          have hc0' : cut (-1 + 1) = c₀ := rfl
          rw [hc0'] at hfl
          have hodd : (Int.negSucc 0 : ℤ) % 2 ≠ 0 := by omega
          change x (cut (-1)) = if (Int.negSucc 0 : ℤ) % 2 = 0 then x c₀ else !(x c₀)
          simp only [hodd, ↓reduceIte]
          cases h1 : x (cut (-1)) <;> cases h2 : x c₀ <;> simp_all
        | succ n ih =>
          set k' : ℤ := Int.negSucc (n + 1)
          have hk_succ : k' + 1 = Int.negSucc n := by omega
          have hfl := (hnext_spec (hcut_isCut k')).2.2.2
          rw [← hcut_step k', hk_succ, ih] at hfl
          by_cases h0 : (Int.negSucc n : ℤ) % 2 = 0
          · have h1 : k' % 2 ≠ 0 := by omega
            simp only [h0, ↓reduceIte] at hfl
            simp only [h1, ↓reduceIte]
            cases h1' : x (cut k') <;> cases h2' : x c₀ <;> simp_all
          · have h1 : k' % 2 = 0 := by omega
            simp only [h0, ↓reduceIte] at hfl
            simp only [h1, ↓reduceIte]
            cases h1' : x (cut k') <;> cases h2' : x c₀ <;> simp_all
    have hh : IsHImage level0Pair x y := by
      refine ⟨c₀, x c₀, ?_⟩
      intro k
      rw [← hcut_eq_blkStart k, ← hcut_color k]
      exact (hy_step k).2
    -- Every cut in `x` is some `cut k`
    have hcut_surj : ∀ i : ℤ, isCutAt x i → ∃ k : ℤ, cut k = i := by
      intro i hi
      have hpos : ∀ a, 0 < (blk level0Pair a).length := fun a =>
        List.length_pos_of_ne_nil (blk_ne_nil level0Pair a)
      rcases exists_blkStart_bracket hpos y (i - c₀) with ⟨k, hk1, hk2⟩
      have hck : cut k ≤ i := by rw [hcut_eq_blkStart]; omega
      have hck1 : i < cut (k + 1) := by rw [hcut_eq_blkStart]; omega
      by_cases heq : cut k = i
      · exact ⟨k, heq⟩
      · exfalso
        have hlt : cut k < i := lt_of_le_of_ne hck heq
        have hnone := (hnext_spec (hcut_isCut k)).2.1
        rw [← hcut_step k] at hnone
        exact hnone i hlt hck1 hi
    -- Prove `RecurrentTwo y` via intrinsic cut decoding
    have hrec_y : RecurrentTwo y := by
      intro w ⟨k₀, hk₀⟩
      set L : ℕ := Int.toNat (cut (k₀ + (w.length : ℤ)) - cut k₀)
      have hmono : ∀ a b : ℤ, a ≤ b → cut a ≤ cut b := by
        intro a b hab
        rw [hcut_eq_blkStart, hcut_eq_blkStart]
        have hpos : ∀ t, 0 < (blk level0Pair t).length := fun t =>
          List.length_pos_of_ne_nil (blk_ne_nil level0Pair t)
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (by have := blkStart_strictMono hpos y hlt; omega)
      have hL_cast : (L : ℤ) = cut (k₀ + (w.length : ℤ)) - cut k₀ :=
        Int.toNat_of_nonneg (by have := hmono k₀ (k₀ + (w.length : ℤ)) (by omega); omega)
      set U := sliceTwo x (cut k₀ - 2) (L + 4)
      rcases hrec U ⟨cut k₀ - 2, by simp [U]⟩ with ⟨p₁, p₂, hp12, hp1, hp2⟩
      have hdecode : ∀ (p : ℤ), sliceTwo x p U.length = U →
          ∃ k : ℤ, cut k = p + 2 ∧ sliceTwo y k w.length = w := by
        intro p hp
        have hbit : ∀ t : ℤ, -2 ≤ t → t < (L : ℤ) + 2 → x (p + 2 + t) = x (cut k₀ + t) := by
          intro t ht1 ht2
          set idx : ℕ := Int.toNat (t + 2)
          have hidx_lt : idx < L + 4 := by
            have : (idx : ℤ) = t + 2 := Int.toNat_of_nonneg (by omega)
            omega
          have hg := (sliceTwo_eq_iff x p U).mp hp idx (by simpa [U] using hidx_lt)
          have hUg : U[idx]'(by simpa [U] using hidx_lt) = x (cut k₀ - 2 + (idx : ℤ)) := by
            simpa [U] using sliceTwo_getElem x (cut k₀ - 2) (L + 4) idx hidx_lt
          rw [hUg] at hg
          have ha1 : p + (idx : ℤ) = p + 2 + t := by omega
          have ha2 : cut k₀ - 2 + (idx : ℤ) = cut k₀ + t := by omega
          rwa [ha1, ha2] at hg
        have hp_cut : isCutAt x (p + 2) := by
          have hc0_k := hcut_isCut k₀
          have hm2 : x (p + 2 - 2) = x (cut k₀ - 2) := by
            simpa [show p + 2 + (-2) = p + 2 - 2 by omega, show cut k₀ + (-2) = cut k₀ - 2 by omega] using
              hbit (-2) (by omega) (by omega)
          have hm1 : x (p + 2 - 1) = x (cut k₀ - 1) := by
            simpa [show p + 2 + (-1) = p + 2 - 1 by omega, show cut k₀ + (-1) = cut k₀ - 1 by omega] using
              hbit (-1) (by omega) (by omega)
          have h0 : x (p + 2) = x (cut k₀) := by
            simpa using hbit 0 (by omega) (by omega)
          have h1 : x (p + 2 + 1) = x (cut k₀ + 1) := hbit 1 (by omega) (by omega)
          exact ⟨by rw [hm2, hm1]; exact hc0_k.1,
                 by rw [hm1, h0]; exact hc0_k.2.1,
                 by rw [h0, h1]; exact hc0_k.2.2⟩
        rcases hcut_surj (p + 2) hp_cut with ⟨k, hk⟩
        -- Induction gives `cut (k + j) - (p + 2) = cut (k₀ + j) - cut k₀` for `j ≤ w.length`.
        -- Consecutive cuts give `y (k + j) = y (k₀ + j)` for `j < w.length`.
        have hmatch : ∀ j : ℕ, j ≤ w.length →
            cut (k + (j : ℤ)) - (p + 2) = cut (k₀ + (j : ℤ)) - cut k₀ := by
          intro j hj
          induction j with
          | zero => simp [hk]
          | succ j ih =>
            have ih' := ih (by omega)
            have hadd1 : k + ((j + 1 : ℕ) : ℤ) = (k + (j : ℤ)) + 1 := by push_cast; ring
            have hadd2 : k₀ + ((j + 1 : ℕ) : ℤ) = (k₀ + (j : ℤ)) + 1 := by push_cast; ring
            rw [hadd1, hadd2, hcut_step, hcut_step]
            set d : ℤ := cut (k₀ + (j : ℤ)) - cut k₀
            have hd_nn : 0 ≤ d := by
              have := hmono k₀ (k₀ + (j : ℤ)) (by omega); omega
            have hd_le : d + 5 ≤ (L : ℤ) := by
              have hstep_ge : cut (k₀ + (j : ℤ)) + 5 ≤ cut (k₀ + (j : ℤ) + 1) := by
                rcases (hnext_spec (hcut_isCut (k₀ + (j : ℤ)))).2.2.1 with ⟨h5, _⟩ | ⟨h8, _⟩
                · rw [← hcut_step] at h5; omega
                · rw [← hcut_step] at h8; omega
              have hle_end := hmono (k₀ + (j : ℤ) + 1) (k₀ + (w.length : ℤ)) (by omega)
              omega
            have hb5 : x (cut (k + (j : ℤ)) + 5) = x (cut (k₀ + (j : ℤ)) + 5) := by
              simpa [show cut (k + (j : ℤ)) + 5 = p + 2 + (d + 5) by omega,
                     show cut (k₀ + (j : ℤ)) + 5 = cut k₀ + (d + 5) by omega] using
                hbit (d + 5) (by omega) (by omega)
            have hb6 : x (cut (k + (j : ℤ)) + 6) = x (cut (k₀ + (j : ℤ)) + 6) := by
              simpa [show cut (k + (j : ℤ)) + 6 = p + 2 + (d + 6) by omega,
                     show cut (k₀ + (j : ℤ)) + 6 = cut k₀ + (d + 6) by omega] using
                hbit (d + 6) (by omega) (by omega)
            dsimp [nextCut]
            rw [hb5, hb6]
            split <;> omega
        refine ⟨k, hk, ?_⟩
        rw [← hk₀]
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          have hj : j < w.length := by simpa using hj1
          rw [sliceTwo_getElem y k (sliceTwo y k₀ w.length).length j (by simpa using hj),
              sliceTwo_getElem y k₀ w.length j hj]
          have hm0 := hmatch j (by omega)
          have hm1 := hmatch (j + 1) (by omega)
          have hadd1 : k + ((j + 1 : ℕ) : ℤ) = (k + (j : ℤ)) + 1 := by push_cast; ring
          have hadd2 : k₀ + ((j + 1 : ℕ) : ℤ) = (k₀ + (j : ℤ)) + 1 := by push_cast; ring
          rw [hadd1, hadd2] at hm1
          dsimp [y]
          have hiff : cut (k + (j : ℤ) + 1) = cut (k + (j : ℤ)) + 5 ↔
              cut (k₀ + (j : ℤ) + 1) = cut (k₀ + (j : ℤ)) + 5 := by omega
          simp [hiff]
      rcases hdecode p₁ hp1 with ⟨k₁, hk1, hw1⟩
      rcases hdecode p₂ hp2 with ⟨k₂, hk2, hw2⟩
      have hk12 : k₁ < k₂ := by
        by_contra hge
        have hle := hmono k₂ k₁ (not_lt.mp hge)
        omega
      exact ⟨k₁, k₂, hk12, hw1, hw2⟩
    exact ⟨y, hh, hrec_y⟩

/-! ## Section 5: Step 3 — Three `Φ`-Parsings of a Recurrent `B`-Free Two-Sided Word -/

/-- General `Φ`-parsing lemma: any two-sided recurrent word `z : ℤ → SL` with no `SS` and no `LLL`
is a `Phi`-image of a two-sided recurrent word `z' : ℤ → SL`. -/
theorem phi_parse_of_no_SS_no_LLL {z : ℤ → SL} (hrec : RecurrentTwo z)
    (hnoSS : ∀ i : ℤ, ¬ (z i = SL.S ∧ z (i + 1) = SL.S))
    (hnoLLL : ∀ i : ℤ, ¬ (z i = SL.L ∧ z (i + 1) = SL.L ∧ z (i + 2) = SL.L)) :
    ∃ z' : ℤ → SL, IsMorphImage Phi z z' ∧ RecurrentTwo z' := by
  have hexS : ∃ c₀ : ℤ, z c₀ = SL.S := by
    by_contra hnone
    push Not at hnone
    have h0 : z 0 = SL.L := by cases h : z 0 <;> simp_all
    have h1 : z 1 = SL.L := by cases h : z 1 <;> simp_all
    have h2 : z 2 = SL.L := by cases h : z 2 <;> simp_all
    exact hnoLLL 0 ⟨h0, h1, h2⟩
  rcases hexS with ⟨c₀, hc₀⟩
  let nextS (c : ℤ) : ℤ := if z (c + 2) = SL.S then c + 2 else c + 3
  let prevS (c : ℤ) : ℤ := if z (c - 2) = SL.S then c - 2 else c - 3
  have hnext_spec : ∀ {c : ℤ}, z c = SL.S →
      z (nextS c) = SL.S ∧
      (∀ d : ℤ, c < d → d < nextS c → z d = SL.L) ∧
      ((nextS c = c + 2 ∧ sliceTwo z c 2 = Phi SL.S) ∨
       (nextS c = c + 3 ∧ sliceTwo z c 3 = Phi SL.L)) := by
    intro c hc
    have h1 : z (c + 1) = SL.L := by
      cases h : z (c + 1) with
      | S => exact absurd ⟨hc, h⟩ (hnoSS c)
      | L => rfl
    by_cases h2 : z (c + 2) = SL.S
    · have hnc : nextS c = c + 2 := by dsimp [nextS]; simp [h2]
      rw [hnc]
      refine ⟨h2, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · intro d hd1 hd2
        have : d = c + 1 := by omega
        subst this; exact h1
      · refine sliceTwo_eq_of_len _ _ _ _ rfl ?_
        intro k hk
        have hk' : k = 0 ∨ k = 1 := by simp [Phi] at hk; omega
        rcases hk' with rfl | rfl <;> simp [Phi, hc, h1]
    · have h2L : z (c + 2) = SL.L := by cases h : z (c + 2) <;> simp_all
      have h3 : z (c + 3) = SL.S := by
        cases h : z (c + 3) with
        | S => rfl
        | L =>
          exact absurd ⟨h1, by simpa [add_assoc] using h2L, by simpa [add_assoc] using h⟩
            (hnoLLL (c + 1))
      have hnc : nextS c = c + 3 := by dsimp [nextS]; simp [h2]
      rw [hnc]
      refine ⟨h3, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro d hd1 hd2
        have hd' : d = c + 1 ∨ d = c + 2 := by omega
        rcases hd' with rfl | rfl <;> assumption
      · refine sliceTwo_eq_of_len _ _ _ _ rfl ?_
        intro k hk
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simp [Phi] at hk; omega
        rcases hk' with rfl | rfl | rfl <;> simp [Phi, hc, h1, h2L]
  have hprev_spec : ∀ {c : ℤ}, z c = SL.S →
      z (prevS c) = SL.S ∧ nextS (prevS c) = c := by
    intro c hc
    have hm1 : z (c - 1) = SL.L := by
      cases h : z (c - 1) with
      | S => exact absurd ⟨h, by simpa using hc⟩ (hnoSS (c - 1))
      | L => rfl
    by_cases hm2 : z (c - 2) = SL.S
    · have hpc : prevS c = c - 2 := by dsimp [prevS]; simp [hm2]
      rw [hpc]
      refine ⟨hm2, ?_⟩
      dsimp [nextS]
      have hc' : z (c - 2 + 2) = SL.S := by simpa [show c - 2 + 2 = c by omega] using hc
      simp only [hc', ↓reduceIte]; omega
    · have hm2L : z (c - 2) = SL.L := by cases h : z (c - 2) <;> simp_all
      have hm3 : z (c - 3) = SL.S := by
        cases h : z (c - 3) with
        | S => rfl
        | L =>
          exact absurd ⟨h, by simpa [show c - 3 + 1 = c - 2 by omega] using hm2L,
            by simpa [show c - 3 + 2 = c - 1 by omega] using hm1⟩ (hnoLLL (c - 3))
      have hpc : prevS c = c - 3 := by dsimp [prevS]; simp [hm2]
      rw [hpc]
      refine ⟨hm3, ?_⟩
      dsimp [nextS]
      have hne : z (c - 3 + 2) ≠ SL.S := by
        rw [show c - 3 + 2 = c - 1 by omega, hm1]; decide
      simp [hne]
  let cut : ℤ → ℤ
    | Int.ofNat n => nextS^[n] c₀
    | Int.negSucc n => prevS^[n + 1] c₀
  have hcut_S : ∀ k : ℤ, z (cut k) = SL.S := by
    intro k
    cases k with
    | ofNat n =>
      induction n with
      | zero => exact hc₀
      | succ n ih =>
        change z (nextS^[n + 1] c₀) = SL.S
        rw [Function.iterate_succ_apply']
        exact (hnext_spec ih).1
    | negSucc n =>
      induction n with
      | zero => exact (hprev_spec hc₀).1
      | succ n ih =>
        change z (prevS^[n + 2] c₀) = SL.S
        rw [Function.iterate_succ_apply']
        exact (hprev_spec ih).1
  have hcut_step : ∀ k : ℤ, cut (k + 1) = nextS (cut k) := by
    intro k
    cases k with
    | ofNat n => exact Function.iterate_succ_apply' nextS n c₀
    | negSucc n =>
      cases n with
      | zero => exact (hprev_spec hc₀).2.symm
      | succ m =>
        have hadd : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
        rw [hadd]
        change prevS^[m + 1] c₀ = nextS (prevS^[m + 2] c₀)
        rw [Function.iterate_succ_apply' prevS (m + 1) c₀]
        exact (hprev_spec (hcut_S (Int.negSucc m))).2.symm
  let z' : ℤ → SL := fun k => if cut (k + 1) = cut k + 2 then SL.S else SL.L
  have hz'_step : ∀ k : ℤ,
      cut (k + 1) = cut k + ((Phi (z' k)).length : ℤ) ∧
      sliceTwo z (cut k) (Phi (z' k)).length = Phi (z' k) := by
    intro k
    rcases (hnext_spec (hcut_S k)).2.2 with ⟨h2, hsl⟩ | ⟨h3, hsl⟩
    · rw [← hcut_step k] at h2
      have hzk : z' k = SL.S := by dsimp [z']; simp [h2]
      rw [hzk]
      exact ⟨by simpa [Phi] using h2, hsl⟩
    · rw [← hcut_step k] at h3
      have hne2 : cut (k + 1) ≠ cut k + 2 := by omega
      have hzk : z' k = SL.L := by dsimp [z']; simp [hne2]
      rw [hzk]
      exact ⟨by simpa [Phi] using h3, hsl⟩
  have hcut_eq_blk : ∀ k : ℤ, cut k = c₀ + blkStart (fun a => (Phi a).length) z' k := by
    intro k
    cases k with
    | ofNat n =>
      induction n with
      | zero => simp [cut]
      | succ n ih =>
        have hadd : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
        rw [hadd, (hz'_step (Int.ofNat n)).1, ih, blkStart_succ]; ring
    | negSucc n =>
      induction n with
      | zero =>
        have h1 := (hz'_step (-1)).1
        have h2 := blkStart_succ (fun a => (Phi a).length) z' (-1)
        simp only [Int.reduceNeg, neg_add_cancel, blkStart_zero] at h1 h2
        have hc0' : cut 0 = c₀ := rfl
        rw [hc0'] at h1
        change cut (-1) = c₀ + blkStart (fun a => (Phi a).length) z' (-1)
        omega
      | succ n ih =>
        set k' : ℤ := Int.negSucc (n + 1)
        have hk_succ : k' + 1 = Int.negSucc n := by omega
        have h1 := (hz'_step k').1
        have h2 := blkStart_succ (fun a => (Phi a).length) z' k'
        rw [hk_succ] at h1 h2
        omega
  have hs : ∀ k : ℤ,
      sliceTwo z (c₀ + blkStart (fun a => (Phi a).length) z' k) (Phi (z' k)).length = Phi (z' k) := by
    intro k
    rw [← hcut_eq_blk k]
    exact (hz'_step k).2
  have hm : IsMorphImage Phi z z' := ⟨c₀, hs⟩
  have hcut_surj : ∀ i : ℤ, z i = SL.S → ∃ k : ℤ, cut k = i := by
    intro i hi
    have hpos : ∀ a, 0 < (Phi a).length := Phi_prolongable.1
    rcases exists_blkStart_bracket hpos z' (i - c₀) with ⟨k, hk1, hk2⟩
    have hck : cut k ≤ i := by rw [hcut_eq_blk]; omega
    have hck1 : i < cut (k + 1) := by rw [hcut_eq_blk]; omega
    by_cases heq : cut k = i
    · exact ⟨k, heq⟩
    · exfalso
      have hnone := (hnext_spec (hcut_S k)).2.1
      rw [← hcut_step k] at hnone
      have hL := hnone i (lt_of_le_of_ne hck heq) hck1
      rw [hi] at hL; exact SL.noConfusion hL
  have hrec' : RecurrentTwo z' := by
    intro w ⟨k₀, hk₀⟩
    have hsl := isMorphImage_slice hs k₀ w.length
    rw [hk₀] at hsl
    have hnext_pos : c₀ + blkStart (fun a => (Phi a).length) z' k₀ + ((applyMorph Phi w).length : ℤ) =
        cut (k₀ + (w.length : ℤ)) := by
      have hstart : ∀ m : ℕ,
          blkStart (fun a => (Phi a).length) z' (k₀ + (m : ℤ)) =
          blkStart (fun a => (Phi a).length) z' k₀ + ((applyMorph Phi (sliceTwo z' k₀ m)).length : ℤ) := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          have hadd : k₀ + ((m' + 1 : ℕ) : ℤ) = (k₀ + (m' : ℤ)) + 1 := by push_cast; ring
          rw [hadd, blkStart_succ, ihm, sliceTwo_succ, applyMorph_append, applyMorph_singleton,
              List.length_append]
          push_cast; ring
      have h := hstart w.length
      rw [hk₀] at h
      rw [hcut_eq_blk, h]; ring
    set U := applyMorph Phi w ++ [SL.S]
    have hU_fac : IsFactorTwo z U := by
      refine ⟨c₀ + blkStart (fun a => (Phi a).length) z' k₀, ?_⟩
      dsimp [U]
      rw [List.length_append, List.length_singleton, sliceTwo_succ, hsl, hnext_pos, hcut_S]
    rcases hrec U hU_fac with ⟨p₁, p₂, hp12, hp1, hp2⟩
    have hdec_word : ∀ (u : List SL) (k : ℤ),
        sliceTwo z (cut k) (applyMorph Phi u ++ [SL.S]).length = applyMorph Phi u ++ [SL.S] →
        sliceTwo z' k u.length = u := by
      intro u
      induction u with
      | nil => intro k _; simp
      | cons a u ih =>
        intro k hk
        cases a with
        | S =>
          have h2 := (sliceTwo_eq_iff z (cut k) (applyMorph Phi (SL.S :: u) ++ [SL.S])).mp
            hk 2 (by simp [Phi])
          have h2S : z (cut k + 2) = SL.S := by
            have hhead : (applyMorph Phi (SL.S :: u) ++ [SL.S])[2]'(by simp [Phi]) = SL.S := by
              cases u with
              | nil => rfl
              | cons b u' => cases b <;> rfl
            rwa [hhead] at h2
          have hstep2 : cut (k + 1) = cut k + 2 := by
            rw [hcut_step]; dsimp [nextS]; simp [h2S]
          have hzk : z' k = SL.S := by dsimp [z']; simp [hstep2]
          have htail : sliceTwo z (cut (k + 1)) (applyMorph Phi u ++ [SL.S]).length =
              applyMorph Phi u ++ [SL.S] := by
            have hlen : (applyMorph Phi (SL.S :: u) ++ [SL.S]).length =
                2 + (applyMorph Phi u ++ [SL.S]).length := by
              simp [Phi]; omega
            rw [hlen, sliceTwo_add] at hk
            have heq : applyMorph Phi (SL.S :: u) ++ [SL.S] =
                [SL.S, SL.L] ++ (applyMorph Phi u ++ [SL.S]) := by simp [Phi]
            rw [heq] at hk
            have h2' := (List.append_inj hk (by simp)).2
            rwa [show cut k + (2 : ℕ) = cut (k + 1) by omega] at h2'
          have ihu := ih (k + 1) htail
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            cases j with
            | zero => simp [sliceTwo, hzk]
            | succ j' =>
              have hj' : j' < u.length := by simp at hj2; omega
              rw [sliceTwo_getElem z' k (SL.S :: u).length (j' + 1) (by simp; omega),
                  List.getElem_cons_succ]
              have := (sliceTwo_eq_iff z' (k + 1) u).mp ihu j' hj'
              rw [← this]; congr 1; omega
        | L =>
          have h2 := (sliceTwo_eq_iff z (cut k) (applyMorph Phi (SL.L :: u) ++ [SL.S])).mp
            hk 2 (by simp [Phi])
          have h2L : z (cut k + 2) = SL.L := by simpa [Phi] using h2
          have hstep3 : cut (k + 1) = cut k + 3 := by
            rw [hcut_step]; dsimp [nextS]; simp [h2L]
          have hzk : z' k = SL.L := by dsimp [z']; simp [hstep3]
          have htail : sliceTwo z (cut (k + 1)) (applyMorph Phi u ++ [SL.S]).length =
              applyMorph Phi u ++ [SL.S] := by
            have hlen : (applyMorph Phi (SL.L :: u) ++ [SL.S]).length =
                3 + (applyMorph Phi u ++ [SL.S]).length := by
              simp [Phi]; omega
            rw [hlen, sliceTwo_add] at hk
            have heq : applyMorph Phi (SL.L :: u) ++ [SL.S] =
                [SL.S, SL.L, SL.L] ++ (applyMorph Phi u ++ [SL.S]) := by simp [Phi]
            rw [heq] at hk
            have h3' := (List.append_inj hk (by simp)).2
            rwa [show cut k + (3 : ℕ) = cut (k + 1) by omega] at h3'
          have ihu := ih (k + 1) htail
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            cases j with
            | zero => simp [sliceTwo, hzk]
            | succ j' =>
              have hj' : j' < u.length := by simp at hj2; omega
              rw [sliceTwo_getElem z' k (SL.L :: u).length (j' + 1) (by simp; omega),
                  List.getElem_cons_succ]
              have := (sliceTwo_eq_iff z' (k + 1) u).mp ihu j' hj'
              rw [← this]; congr 1; omega
    have hU_head : z p₁ = SL.S ∧ z p₂ = SL.S := by
      have hU0 : U[0]'(by simp [U]) = SL.S := by
        cases w with
        | nil => rfl
        | cons a w' => cases a <;> rfl
      have g1 := (sliceTwo_eq_iff z p₁ U).mp hp1 0 (by simp [U])
      have g2 := (sliceTwo_eq_iff z p₂ U).mp hp2 0 (by simp [U])
      simp only [Nat.cast_zero, add_zero, hU0] at g1 g2
      exact ⟨g1, g2⟩
    rcases hcut_surj p₁ hU_head.1 with ⟨k₁, hk1⟩
    rcases hcut_surj p₂ hU_head.2 with ⟨k₂, hk2⟩
    have hk12 : k₁ < k₂ := by
      by_contra hge
      have hpos : ∀ a, 0 < (Phi a).length := Phi_prolongable.1
      have hle : cut k₂ ≤ cut k₁ := by
        rw [hcut_eq_blk, hcut_eq_blk]
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (by have := blkStart_strictMono hpos z' hlt; omega)
      omega
    rw [← hk1] at hp1
    rw [← hk2] at hp2
    exact ⟨k₁, k₂, hk12, hdec_word w k₁ hp1, hdec_word w k₂ hp2⟩
  exact ⟨z', hm, hrec'⟩

/-- Membership helpers for each of the 9 families of `B_set`. -/
theorem mem_B_F1 (a : SL) (t : List SL)
    (ht : t = [SL.L] ∨ t = [SL.S, SL.S] ∨ t = [SL.S, SL.L]) :
    [a, SL.S, SL.S, SL.S, SL.L] ++ t ∈ B_set := by
  cases a <;> rcases ht with rfl | rfl | rfl <;> decide

theorem mem_B_F2 (t : List SL)
    (ht : t = [SL.L] ∨ t = [SL.S, SL.S] ∨ t = [SL.S, SL.L]) :
    [SL.L, SL.S, SL.S, SL.L] ++ t ∈ B_set := by
  rcases ht with rfl | rfl | rfl <;> decide

theorem mem_B_F3 (a c : SL) :
    [a, SL.L, SL.L, SL.L, SL.L, SL.L, c] ∈ B_set := by
  cases a <;> cases c <;> decide

theorem mem_B_F4 (a c : SL) :
    [a, SL.L, SL.S, SL.L, SL.L, SL.L, c] ∈ B_set := by
  cases a <;> cases c <;> decide

theorem mem_B_F5 (a c : SL) :
    applyMorph Phi [a, SL.S, SL.S, c] ∈ B_set := by
  cases a <;> cases c <;> decide

theorem mem_B_F6 (a : SL) (t : List SL)
    (ht : t = [SL.L] ∨ t = [SL.S, SL.S] ∨ t = [SL.S, SL.L]) :
    applyMorph Phi ([a, SL.L, SL.L, SL.L, SL.S, SL.L] ++ t) ∈ B_set := by
  cases a <;> rcases ht with rfl | rfl | rfl <;> decide

theorem mem_B_F7 (c : SL) :
    iterMorph Phi 2 [SL.L, SL.L, SL.L, c] ∈ B_set := by
  cases c <;> decide

theorem mem_B_F8 (a c : SL) :
    iterMorph Phi 2 [a, SL.L, SL.S, SL.S, c] ∈ B_set := by
  cases a <;> cases c <;> decide

theorem mem_B_F9 (a c : SL) :
    iterMorph Phi 2 [a, SL.S, SL.S, SL.S, SL.S, SL.S, c] ∈ B_set := by
  cases a <;> cases c <;> decide

/-- Helper: any two consecutive `SL` letters begin with `L`, `SS`, or `SL`. -/
theorem two_sl_tail_cases (y : ℤ → SL) (i : ℤ) :
    sliceTwo y i 1 = [SL.L] ∨ sliceTwo y i 2 = [SL.S, SL.S] ∨ sliceTwo y i 2 = [SL.S, SL.L] := by
  cases h0 : y i with
  | L =>
    left; refine sliceTwo_eq_of_len _ _ _ _ rfl ?_
    intro k hk; have : k = 0 := by simp at hk; omega
    subst this; simpa using h0
  | S =>
    cases h1 : y (i + 1) with
    | S =>
      right; left; refine sliceTwo_eq_of_len _ _ _ _ rfl ?_
      intro k hk; have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl <;> simp [h0, h1]
    | L =>
      right; right; refine sliceTwo_eq_of_len _ _ _ _ rfl ?_
      intro k hk; have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl <;> simp [h0, h1]

/-- **Step 3 of factor-language rigidity**: Every two-sided recurrent word `y : ℤ → SL` avoiding all 37 words
of `B_set` is either periodic (`PeriodicTwo y`) OR a `theta`-image of a two-sided
recurrent word `y₃ : ℤ → SL` (and in that branch `y` itself has no `SS`). -/
theorem three_phi_parsings {y : ℤ → SL} (hrec : RecurrentTwo y)
    (hnoB : ∀ b ∈ B_set, ¬ IsFactorTwo y b) :
    PeriodicTwo y ∨
      ((∀ i : ℤ, ¬ (y i = SL.S ∧ y (i + 1) = SL.S)) ∧
       ∃ y₃ : ℤ → SL, IsMorphImage theta y y₃ ∧ RecurrentTwo y₃) := by
  -- === FIRST PARSING ===
  -- Rule out any `L` after `SS`
  have hno_SS_then_L : ∀ i : ℤ, y i = SL.S → y (i + 1) = SL.S → ∀ j : ℤ, i + 1 < j → y j ≠ SL.L := by
    intro i h0 h1 j hij hjL
    -- Find first `L` strictly after `i + 1`
    have hex_first : ∃ m : ℤ, i + 1 < m ∧ y m = SL.L ∧ ∀ t : ℤ, i + 1 < t → t < m → y t = SL.S := by
      have haux : ∀ (d : ℕ), y (i + 1 + (d : ℤ)) = SL.L → 1 ≤ d →
          ∃ m : ℤ, i + 1 < m ∧ y m = SL.L ∧ ∀ t : ℤ, i + 1 < t → t < m → y t = SL.S := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro hdL hd1
          by_cases hprev : ∀ t : ℤ, i + 1 < t → t < i + 1 + (d : ℤ) → y t = SL.S
          · exact ⟨i + 1 + (d : ℤ), by omega, hdL, hprev⟩
          · push Not at hprev
            rcases hprev with ⟨t, ht1, ht2, htne⟩
            have htL : y t = SL.L := by cases h : y t <;> simp_all
            have hdt : Int.toNat (t - (i + 1)) < d := by omega
            have hdt1 : 1 ≤ Int.toNat (t - (i + 1)) := by omega
            have harg : i + 1 + (Int.toNat (t - (i + 1)) : ℤ) = t := by omega
            exact ih (Int.toNat (t - (i + 1))) hdt (by rwa [harg]) hdt1
      exact haux (Int.toNat (j - (i + 1))) (by rwa [show i + 1 + (Int.toNat (j - (i + 1)) : ℤ) = j by omega])
        (by omega)
    rcases hex_first with ⟨m, hm_gt, hmL, hbetween⟩
    have hm1 : y (m - 1) = SL.S := by
      by_cases heq : m - 1 = i + 1
      · rwa [heq]
      · exact hbetween (m - 1) (by omega) (by omega)
    have hm2 : y (m - 2) = SL.S := by
      by_cases heq1 : m - 2 = i
      · rwa [heq1]
      · by_cases heq2 : m - 2 = i + 1
        · rwa [heq2]
        · exact hbetween (m - 2) (by omega) (by omega)
    -- Split on `y (m - 3)`: if `S` => F1 `(S+L)SSSL(tail)`; if `L` => F2 `LSSL(tail)`
    cases hm3 : y (m - 3) with
    | S =>
      rcases two_sl_tail_cases y (m + 1) with ht | ht | ht
      · apply hnoB ([y (m - 4), SL.S, SL.S, SL.S, SL.L] ++ [SL.L]) (mem_B_F1 _ _ (Or.inl rfl))
        refine ⟨m - 4, ?_⟩
        rw [List.length_append, sliceTwo_add]
        congr 1
        · apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;>
            simp [show m - 4 + 1 = m - 3 by omega, show m - 4 + 2 = m - 2 by omega,
                  show m - 4 + 3 = m - 1 by omega, show m - 4 + 4 = m by omega, hm3, hm2, hm1, hmL]
        · simpa [show m - 4 + (5 : ℤ) = m + 1 by omega] using ht
      · apply hnoB ([y (m - 4), SL.S, SL.S, SL.S, SL.L] ++ [SL.S, SL.S])
          (mem_B_F1 _ _ (Or.inr (Or.inl rfl)))
        refine ⟨m - 4, ?_⟩
        rw [List.length_append, sliceTwo_add]
        congr 1
        · apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;>
            simp [show m - 4 + 1 = m - 3 by omega, show m - 4 + 2 = m - 2 by omega,
                  show m - 4 + 3 = m - 1 by omega, show m - 4 + 4 = m by omega, hm3, hm2, hm1, hmL]
        · simpa [show m - 4 + (5 : ℤ) = m + 1 by omega] using ht
      · apply hnoB ([y (m - 4), SL.S, SL.S, SL.S, SL.L] ++ [SL.S, SL.L])
          (mem_B_F1 _ _ (Or.inr (Or.inr rfl)))
        refine ⟨m - 4, ?_⟩
        rw [List.length_append, sliceTwo_add]
        congr 1
        · apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;>
            simp [show m - 4 + 1 = m - 3 by omega, show m - 4 + 2 = m - 2 by omega,
                  show m - 4 + 3 = m - 1 by omega, show m - 4 + 4 = m by omega, hm3, hm2, hm1, hmL]
        · simpa [show m - 4 + (5 : ℤ) = m + 1 by omega] using ht
    | L =>
      rcases two_sl_tail_cases y (m + 1) with ht | ht | ht
      · apply hnoB ([SL.L, SL.S, SL.S, SL.L] ++ [SL.L]) (mem_B_F2 _ (Or.inl rfl))
        refine ⟨m - 3, ?_⟩
        rw [List.length_append, sliceTwo_add]
        congr 1
        · apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl <;>
            simp [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega,
                  show m - 3 + 3 = m by omega, hm3, hm2, hm1, hmL]
        · simpa [show m - 3 + (4 : ℤ) = m + 1 by omega] using ht
      · apply hnoB ([SL.L, SL.S, SL.S, SL.L] ++ [SL.S, SL.S]) (mem_B_F2 _ (Or.inr (Or.inl rfl)))
        refine ⟨m - 3, ?_⟩
        rw [List.length_append, sliceTwo_add]
        congr 1
        · apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl <;>
            simp [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega,
                  show m - 3 + 3 = m by omega, hm3, hm2, hm1, hmL]
        · simpa [show m - 3 + (4 : ℤ) = m + 1 by omega] using ht
      · apply hnoB ([SL.L, SL.S, SL.S, SL.L] ++ [SL.S, SL.L]) (mem_B_F2 _ (Or.inr (Or.inr rfl)))
        refine ⟨m - 3, ?_⟩
        rw [List.length_append, sliceTwo_add]
        congr 1
        · apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl <;>
            simp [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega,
                  show m - 3 + 3 = m by omega, hm3, hm2, hm1, hmL]
        · simpa [show m - 3 + (4 : ℤ) = m + 1 by omega] using ht
  by_cases hAllS : ∀ i : ℤ, y i = SL.S
  · -- Branch 1: `y = S^ℤ` (periodic period 1)
    left
    exact ⟨1, by decide, fun n => by rw [hAllS, hAllS]⟩
  · -- `y` contains at least one `L`
    push Not at hAllS
    rcases hAllS with ⟨jL, hjL_ne⟩
    have hjL : y jL = SL.L := by cases h : y jL <;> simp_all
    -- Prove `y` has NO `SS`!
    have hnoSS : ∀ i : ℤ, ¬ (y i = SL.S ∧ y (i + 1) = SL.S) := by
      rintro i ⟨h0, h1⟩
      have hjL_lt : jL < i := by
        by_contra hge
        by_cases h1' : i + 1 < jL
        · exact hno_SS_then_L i h0 h1 jL h1' hjL
        · have : jL = i ∨ jL = i + 1 := by omega
          rcases this with rfl | rfl <;> rw [hjL] at * <;> simp_all
      -- Find largest `m < i` with `y m = SL.L`
      have hex_last : ∃ m : ℤ, m < i ∧ y m = SL.L ∧ ∀ t : ℤ, m < t → y t = SL.S := by
        have haux : ∀ (d : ℕ) (a : ℤ), y a = SL.L → (∀ t : ℤ, a + (d : ℤ) < t → y t = SL.S) →
            ∃ m : ℤ, m < i ∧ y m = SL.L ∧ ∀ t : ℤ, m < t → y t = SL.S := by
          intro d
          induction d with
          | zero =>
            intro a ha hgt
            have hai : a < i := by
              by_contra hge
              rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
              · rw [h0] at ha; exact SL.noConfusion ha
              · have h1' : i + 1 < a ∨ a = i + 1 := by omega
                rcases h1' with hlt' | rfl
                · exact hno_SS_then_L i h0 h1 a hlt' ha
                · rw [h1] at ha; exact SL.noConfusion ha
            exact ⟨a, hai, ha, by simpa using hgt⟩
          | succ d ih =>
            intro a ha hgt
            by_cases hdL : y (a + ((d + 1 : ℕ) : ℤ)) = SL.L
            · have hlti : a + ((d + 1 : ℕ) : ℤ) < i := by
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
                · rw [← heq, h0] at hdL; exact SL.noConfusion hdL
                · by_cases heq1 : a + ((d + 1 : ℕ) : ℤ) = i + 1
                  · rw [heq1, h1] at hdL; exact SL.noConfusion hdL
                  · exact hno_SS_then_L i h0 h1 _ (by omega) hdL
              exact ⟨a + ((d + 1 : ℕ) : ℤ), hlti, hdL, hgt⟩
            · refine ih a ha ?_
              intro t ht
              by_cases hteq : t = a + ((d + 1 : ℕ) : ℤ)
              · rw [hteq]; cases h : y _ <;> simp_all
              · exact hgt t (by omega)
        refine haux (Int.toNat (i - jL)) jL hjL ?_
        intro t ht
        have ht' : i + 1 < t ∨ t = i + 1 := by omega
        rcases ht' with hlt | rfl
        · cases h : y t with
          | S => rfl
          | L => exact absurd h (hno_SS_then_L i h0 h1 t hlt)
        · exact h1
      rcases hex_last with ⟨m, _, hmL, hm_allS⟩
      -- `LSS` occurs at `m` ONLY ONCE, contradicting `RecurrentTwo y`!
      have hLSS : IsFactorTwo y [SL.L, SL.S, SL.S] := by
        refine ⟨m, ?_⟩
        apply sliceTwo_eq_of_len _ _ _ _ rfl
        intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
        rcases this with rfl | rfl | rfl
        · simpa using hmL
        · simpa using hm_allS (m + 1) (by omega)
        · simpa using hm_allS (m + 2) (by omega)
      rcases hrec [SL.L, SL.S, SL.S] hLSS with ⟨p₁, p₂, hp12, hp1, hp2⟩
      have huniq : ∀ p : ℤ, sliceTwo y p 3 = [SL.L, SL.S, SL.S] → p = m := by
        intro p hp
        have gp0 := (sliceTwo_eq_iff y p [SL.L, SL.S, SL.S]).mp hp 0 (by decide)
        have gp1 := (sliceTwo_eq_iff y p [SL.L, SL.S, SL.S]).mp hp 1 (by decide)
        have gp2 := (sliceTwo_eq_iff y p [SL.L, SL.S, SL.S]).mp hp 2 (by decide)
        simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero,
                   Nat.cast_one, List.getElem_cons_succ] at gp0 gp1 gp2
        rcases lt_trichotomy p m with hlt | rfl | hgt
        · exfalso
          by_cases h1' : p + 2 < m
          · exact hno_SS_then_L (p + 1) gp1 (by simpa [add_assoc] using gp2) m (by omega) hmL
          · have : m = p + 1 ∨ m = p + 2 := by omega
            rcases this with rfl | rfl
            · exact SL.noConfusion (gp1.symm.trans hmL)
            · exact SL.noConfusion (gp2.symm.trans hmL)
        · rfl
        · exfalso
          have := hm_allS p hgt
          rw [gp0] at this; exact SL.noConfusion this
      have heq1 := huniq p₁ hp1
      have heq2 := huniq p₂ hp2
      omega
    -- Prove `y` has NO `LLL` (using F3 `(S+L)L^5(S+L)` and F4 `(S+L)LSLLL(S+L)`)
    have hnoLLL : ∀ i : ℤ, ¬ (y i = SL.L ∧ y (i + 1) = SL.L ∧ y (i + 2) = SL.L) := by
      rintro i ⟨h0, h1, h2⟩
      -- Look left up to 3 steps: cannot have `L^5`, so there is an `S` at `i-1`, `i-2`, or `i-3`
      have hex_S : ∃ m : ℤ, y m = SL.S ∧ y (m + 1) = SL.L ∧ y (m + 2) = SL.L ∧ y (m + 3) = SL.L := by
        cases hm1 : y (i - 1) with
        | S =>
          exact ⟨i - 1, hm1, by simpa using h0, by simpa [show i - 1 + 2 = i + 1 by omega] using h1,
                 by simpa [show i - 1 + 3 = i + 2 by omega] using h2⟩
        | L =>
          cases hm2 : y (i - 2) with
          | S =>
            exact ⟨i - 2, hm2, by simpa [show i - 2 + 1 = i - 1 by omega] using hm1,
                   by simpa [show i - 2 + 2 = i by omega] using h0,
                   by simpa [show i - 2 + 3 = i + 1 by omega] using h1⟩
          | L =>
            -- Now `y (i - 2 .. i + 2) = L L L L L`, contradicting F3!
            exfalso
            apply hnoB [y (i - 3), SL.L, SL.L, SL.L, SL.L, SL.L, y (i + 3)] (mem_B_F3 _ _)
            refine ⟨i - 3, ?_⟩
            apply sliceTwo_eq_of_len _ _ _ _ rfl
            intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
              simp at hk; omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [show i - 3 + 1 = i - 2 by omega, show i - 3 + 2 = i - 1 by omega,
                    show i - 3 + 3 = i by omega, show i - 3 + 4 = i + 1 by omega,
                    show i - 3 + 5 = i + 2 by omega, show i - 3 + 6 = i + 3 by omega,
                    hm2, hm1, h0, h1, h2]
      rcases hex_S with ⟨m, hmS, hL1, hL2, hL3⟩
      have hm1L : y (m - 1) = SL.L := by
        cases h : y (m - 1) with
        | S => exact absurd ⟨h, by simpa using hmS⟩ (hnoSS (m - 1))
        | L => rfl
      apply hnoB [y (m - 2), SL.L, SL.S, SL.L, SL.L, SL.L, y (m + 4)] (mem_B_F4 _ _)
      refine ⟨m - 2, ?_⟩
      apply sliceTwo_eq_of_len _ _ _ _ rfl
      intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        simp at hk; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega,
              show m - 2 + 3 = m + 1 by omega, show m - 2 + 4 = m + 2 by omega,
              show m - 2 + 5 = m + 3 by omega, show m - 2 + 6 = m + 4 by omega,
              hm1L, hmS, hL1, hL2, hL3]
    -- Perform first `Phi`-parsing: `y = Phi(y₁)`
    rcases phi_parse_of_no_SS_no_LLL hrec hnoSS hnoLLL with ⟨y₁, hm1, hrec1⟩
    -- === SECOND PARSING ===
    -- `y₁` avoids `SS` by F5 `Phi((S+L)SS(S+L))`
    have hnoSS1 : ∀ i : ℤ, ¬ (y₁ i = SL.S ∧ y₁ (i + 1) = SL.S) := by
      rintro i ⟨h0, h1⟩
      have hfac1 : IsFactorTwo y₁ [y₁ (i - 1), SL.S, SL.S, y₁ (i + 2)] := by
        refine ⟨i - 1, ?_⟩
        apply sliceTwo_eq_of_len _ _ _ _ rfl
        intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
        rcases this with rfl | rfl | rfl | rfl <;>
          simp [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
                show i - 1 + 3 = i + 2 by omega, h0, h1]
      exact hnoB _ (mem_B_F5 _ _) (isMorphImage_factor hm1 hfac1)
    -- Rule out any `S` after `LLL` in `y₁` by F6 `Phi((S+L)LLLSL(tail))`
    have hno_LLL_then_S : ∀ i : ℤ, y₁ i = SL.L → y₁ (i + 1) = SL.L → y₁ (i + 2) = SL.L →
        ∀ j : ℤ, i + 2 < j → y₁ j ≠ SL.S := by
      intro i h0 h1 h2 j hij hjS
      have hex_first : ∃ m : ℤ, i + 2 < m ∧ y₁ m = SL.S ∧
          ∀ t : ℤ, i + 2 < t → t < m → y₁ t = SL.L := by
        have haux : ∀ (d : ℕ), y₁ (i + 2 + (d : ℤ)) = SL.S → 1 ≤ d →
            ∃ m : ℤ, i + 2 < m ∧ y₁ m = SL.S ∧ ∀ t : ℤ, i + 2 < t → t < m → y₁ t = SL.L := by
          intro d
          induction d using Nat.strong_induction_on with
          | h d ih =>
            intro hdS hd1
            by_cases hprev : ∀ t : ℤ, i + 2 < t → t < i + 2 + (d : ℤ) → y₁ t = SL.L
            · exact ⟨i + 2 + (d : ℤ), by omega, hdS, hprev⟩
            · push Not at hprev
              rcases hprev with ⟨t, ht1, ht2, htne⟩
              have htS : y₁ t = SL.S := by cases h : y₁ t <;> simp_all
              have harg : i + 2 + (Int.toNat (t - (i + 2)) : ℤ) = t := by omega
              exact ih (Int.toNat (t - (i + 2))) (by omega) (by rwa [harg]) (by omega)
        exact haux (Int.toNat (j - (i + 2)))
          (by rwa [show i + 2 + (Int.toNat (j - (i + 2)) : ℤ) = j by omega]) (by omega)
      rcases hex_first with ⟨m, hm_gt, hmS, hbetween⟩
      have hm1L : y₁ (m - 1) = SL.L := by
        by_cases heq : m - 1 = i + 2
        · rwa [heq]
        · exact hbetween (m - 1) (by omega) (by omega)
      have hm2L : y₁ (m - 2) = SL.L := by
        by_cases heq1 : m - 2 = i + 1
        · rwa [heq1]
        · by_cases heq2 : m - 2 = i + 2
          · rwa [heq2]
          · exact hbetween (m - 2) (by omega) (by omega)
      have hm3L : y₁ (m - 3) = SL.L := by
        by_cases heq0 : m - 3 = i
        · rwa [heq0]
        · by_cases heq1 : m - 3 = i + 1
          · rwa [heq1]
          · by_cases heq2 : m - 3 = i + 2
            · rwa [heq2]
            · exact hbetween (m - 3) (by omega) (by omega)
      have hm_p1L : y₁ (m + 1) = SL.L := by
        cases h : y₁ (m + 1) with
        | S => exact absurd ⟨hmS, h⟩ (hnoSS1 m)
        | L => rfl
      have hbase : sliceTwo y₁ (m - 4) 6 = [y₁ (m - 4), SL.L, SL.L, SL.L, SL.S, SL.L] := by
        refine sliceTwo_eq_of_len _ _ _ _ rfl ?_
        intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp at hk; omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [show m - 4 + 1 = m - 3 by omega, show m - 4 + 2 = m - 2 by omega,
                show m - 4 + 3 = m - 1 by omega, show m - 4 + 4 = m by omega,
                show m - 4 + 5 = m + 1 by omega, hm3L, hm2L, hm1L, hmS, hm_p1L]
      rcases two_sl_tail_cases y₁ (m + 2) with ht | ht | ht
      · have hfac1 : IsFactorTwo y₁ ([y₁ (m - 4), SL.L, SL.L, SL.L, SL.S, SL.L] ++ [SL.L]) := by
          refine ⟨m - 4, ?_⟩
          rw [List.length_append, sliceTwo_add]
          congr 1
          simpa [show m - 4 + (6 : ℤ) = m + 2 by omega] using ht
        exact hnoB _ (mem_B_F6 _ _ (Or.inl rfl)) (isMorphImage_factor hm1 hfac1)
      · have hfac1 : IsFactorTwo y₁ ([y₁ (m - 4), SL.L, SL.L, SL.L, SL.S, SL.L] ++ [SL.S, SL.S]) := by
          refine ⟨m - 4, ?_⟩
          rw [List.length_append, sliceTwo_add]
          congr 1
          simpa [show m - 4 + (6 : ℤ) = m + 2 by omega] using ht
        exact hnoB _ (mem_B_F6 _ _ (Or.inr (Or.inl rfl))) (isMorphImage_factor hm1 hfac1)
      · have hfac1 : IsFactorTwo y₁ ([y₁ (m - 4), SL.L, SL.L, SL.L, SL.S, SL.L] ++ [SL.S, SL.L]) := by
          refine ⟨m - 4, ?_⟩
          rw [List.length_append, sliceTwo_add]
          congr 1
          simpa [show m - 4 + (6 : ℤ) = m + 2 by omega] using ht
        exact hnoB _ (mem_B_F6 _ _ (Or.inr (Or.inr rfl))) (isMorphImage_factor hm1 hfac1)
    by_cases hAllL1 : ∀ i : ℤ, y₁ i = SL.L
    · -- Branch 2: `y₁ = L^ℤ` => `y` is a shift of `(SLL)^ℤ` (periodic!)
      left
      exact periodicTwo_of_isMorphImage Phi_prolongable.1 hm1
        ⟨1, by decide, fun n => by rw [hAllL1, hAllL1]⟩
    · -- `y₁` contains at least one `S` => `y₁` has NO `LLL`
      push Not at hAllL1
      rcases hAllL1 with ⟨jS, hjS_ne⟩
      have hjS : y₁ jS = SL.S := by cases h : y₁ jS <;> simp_all
      have hnoLLL1 : ∀ i : ℤ, ¬ (y₁ i = SL.L ∧ y₁ (i + 1) = SL.L ∧ y₁ (i + 2) = SL.L) := by
        rintro i ⟨h0, h1, h2⟩
        have hjS_lt : jS < i := by
          by_contra hge
          by_cases hgt2 : i + 2 < jS
          · exact hno_LLL_then_S i h0 h1 h2 jS hgt2 hjS
          · have : jS = i ∨ jS = i + 1 ∨ jS = i + 2 := by omega
            rcases this with rfl | rfl | rfl <;> rw [hjS] at * <;> simp_all
        have hex_last : ∃ m : ℤ, m < i ∧ y₁ m = SL.S ∧ ∀ t : ℤ, m < t → y₁ t = SL.L := by
          have haux : ∀ (d : ℕ) (a : ℤ), y₁ a = SL.S → (∀ t : ℤ, a + (d : ℤ) < t → y₁ t = SL.L) →
              ∃ m : ℤ, m < i ∧ y₁ m = SL.S ∧ ∀ t : ℤ, m < t → y₁ t = SL.L := by
            intro d
            induction d with
            | zero =>
              intro a ha hgt
              have hai : a < i := by
                by_contra hge
                by_cases hgt2 : i + 2 < a
                · exact hno_LLL_then_S i h0 h1 h2 a hgt2 ha
                · have : a = i ∨ a = i + 1 ∨ a = i + 2 := by omega
                  rcases this with rfl | rfl | rfl
                  · exact SL.noConfusion (ha.symm.trans h0)
                  · exact SL.noConfusion (ha.symm.trans h1)
                  · exact SL.noConfusion (ha.symm.trans h2)
              exact ⟨a, hai, ha, by simpa using hgt⟩
            | succ d ih =>
              intro a ha hgt
              by_cases hdS : y₁ (a + ((d + 1 : ℕ) : ℤ)) = SL.S
              · have hlti : a + ((d + 1 : ℕ) : ℤ) < i := by
                  by_contra hge
                  by_cases hgt2 : i + 2 < a + ((d + 1 : ℕ) : ℤ)
                  · exact hno_LLL_then_S i h0 h1 h2 _ hgt2 hdS
                  · have : a + ((d + 1 : ℕ) : ℤ) = i ∨ a + ((d + 1 : ℕ) : ℤ) = i + 1 ∨
                        a + ((d + 1 : ℕ) : ℤ) = i + 2 := by omega
                    rcases this with h' | h' | h' <;> rw [h'] at hdS
                    · exact SL.noConfusion (hdS.symm.trans h0)
                    · exact SL.noConfusion (hdS.symm.trans h1)
                    · exact SL.noConfusion (hdS.symm.trans h2)
                exact ⟨a + ((d + 1 : ℕ) : ℤ), hlti, hdS, hgt⟩
              · refine ih a ha ?_
                intro t ht
                by_cases hteq : t = a + ((d + 1 : ℕ) : ℤ)
                · rw [hteq]; cases h : y₁ _ <;> simp_all
                · exact hgt t (by omega)
          refine haux (Int.toNat (i - jS)) jS hjS ?_
          intro t ht
          have ht' : i + 2 < t ∨ t = i + 1 ∨ t = i + 2 := by omega
          rcases ht' with hlt | rfl | rfl
          · cases h : y₁ t with
            | L => rfl
            | S => exact absurd h (hno_LLL_then_S i h0 h1 h2 t hlt)
          · exact h1
          · exact h2
        rcases hex_last with ⟨m, _, hmS, hm_allL⟩
        have hSLLL : IsFactorTwo y₁ [SL.S, SL.L, SL.L, SL.L] := by
          refine ⟨m, ?_⟩
          apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl
          · simpa using hmS
          · simpa using hm_allL (m + 1) (by omega)
          · simpa using hm_allL (m + 2) (by omega)
          · simpa using hm_allL (m + 3) (by omega)
        rcases hrec1 [SL.S, SL.L, SL.L, SL.L] hSLLL with ⟨p₁, p₂, hp12, hp1, hp2⟩
        have huniq : ∀ p : ℤ, sliceTwo y₁ p 4 = [SL.S, SL.L, SL.L, SL.L] → p = m := by
          intro p hp
          have gp0 := (sliceTwo_eq_iff y₁ p [SL.S, SL.L, SL.L, SL.L]).mp hp 0 (by decide)
          have gp1 := (sliceTwo_eq_iff y₁ p [SL.S, SL.L, SL.L, SL.L]).mp hp 1 (by decide)
          have gp2 := (sliceTwo_eq_iff y₁ p [SL.S, SL.L, SL.L, SL.L]).mp hp 2 (by decide)
          have gp3 := (sliceTwo_eq_iff y₁ p [SL.S, SL.L, SL.L, SL.L]).mp hp 3 (by decide)
          simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero,
                     Nat.cast_one, List.getElem_cons_succ] at gp0 gp1 gp2 gp3
          rcases lt_trichotomy p m with hlt | rfl | hgt
          · exfalso
            by_cases hgt3 : p + 3 < m
            · exact hno_LLL_then_S (p + 1) gp1 (by simpa [add_assoc] using gp2)
                (by simpa [add_assoc] using gp3) m (by omega) hmS
            · have : m = p + 1 ∨ m = p + 2 ∨ m = p + 3 := by omega
              rcases this with rfl | rfl | rfl
              · exact SL.noConfusion (hmS.symm.trans gp1)
              · exact SL.noConfusion (hmS.symm.trans gp2)
              · exact SL.noConfusion (hmS.symm.trans gp3)
          · rfl
          · exfalso
            have := hm_allL p hgt
            rw [gp0] at this; exact SL.noConfusion this
        have heq1 := huniq p₁ hp1
        have heq2 := huniq p₂ hp2
        omega
      -- Perform second `Phi`-parsing: `y₁ = Phi(y₂)`
      rcases phi_parse_of_no_SS_no_LLL hrec1 hnoSS1 hnoLLL1 with ⟨y₂, hm2, hrec2⟩
      have hm12 : IsMorphImage (fun a => iterMorph Phi 2 [a]) y y₂ := by
        have hc := isMorphImage_comp hm1 hm2
        have hfun : (fun a => applyMorph Phi (Phi a)) = (fun a => iterMorph Phi 2 [a]) := by
          funext a; simp [iterMorph]
        rwa [hfun] at hc
      -- === THIRD PARSING ===
      have hnoLLL2 : ∀ i : ℤ, ¬ (y₂ i = SL.L ∧ y₂ (i + 1) = SL.L ∧ y₂ (i + 2) = SL.L) := by
        rintro i ⟨h0, h1, h2⟩
        have hfac2 : IsFactorTwo y₂ [SL.L, SL.L, SL.L, y₂ (i + 3)] := by
          refine ⟨i, ?_⟩
          apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2]
        have hfac_y := isMorphImage_factor hm12 hfac2
        have heq_m : applyMorph (fun a => iterMorph Phi 2 [a]) [SL.L, SL.L, SL.L, y₂ (i + 3)] =
            iterMorph Phi 2 [SL.L, SL.L, SL.L, y₂ (i + 3)] := by
          cases y₂ (i + 3) <;> decide
        rw [heq_m] at hfac_y
        exact hnoB _ (mem_B_F7 _) hfac_y
      have hnoLSS2 : ∀ i : ℤ, ¬ (y₂ i = SL.L ∧ y₂ (i + 1) = SL.S ∧ y₂ (i + 2) = SL.S) := by
        rintro i ⟨h0, h1, h2⟩
        have hfac2 : IsFactorTwo y₂ [y₂ (i - 1), SL.L, SL.S, SL.S, y₂ (i + 3)] := by
          refine ⟨i - 1, ?_⟩
          apply sliceTwo_eq_of_len _ _ _ _ rfl
          intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk; omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;>
            simp [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
                  show i - 1 + 3 = i + 2 by omega, show i - 1 + 4 = i + 3 by omega, h0, h1, h2]
        have hfac_y := isMorphImage_factor hm12 hfac2
        have heq_m : applyMorph (fun a => iterMorph Phi 2 [a]) [y₂ (i - 1), SL.L, SL.S, SL.S, y₂ (i + 3)] =
            iterMorph Phi 2 [y₂ (i - 1), SL.L, SL.S, SL.S, y₂ (i + 3)] := by
          cases y₂ (i - 1) <;> cases y₂ (i + 3) <;> decide
        rw [heq_m] at hfac_y
        exact hnoB _ (mem_B_F8 _ _) hfac_y
      have hnoSS2 : ∀ i : ℤ, ¬ (y₂ i = SL.S ∧ y₂ (i + 1) = SL.S) := by
        rintro i ⟨h0, h1⟩
        cases hm1' : y₂ (i - 1) with
        | L => exact hnoLSS2 (i - 1) ⟨hm1', by simpa using h0, by simpa [show i - 1 + 2 = i + 1 by omega] using h1⟩
        | S =>
          cases hm2' : y₂ (i - 2) with
          | L => exact hnoLSS2 (i - 2) ⟨hm2', by simpa [show i - 2 + 1 = i - 1 by omega] using hm1',
                  by simpa [show i - 2 + 2 = i by omega] using h0⟩
          | S =>
            cases hm3' : y₂ (i - 3) with
            | L => exact hnoLSS2 (i - 3) ⟨hm3', by simpa [show i - 3 + 1 = i - 2 by omega] using hm2',
                    by simpa [show i - 3 + 2 = i - 1 by omega] using hm1'⟩
            | S =>
              -- Now `y₂ (i - 3 .. i + 1) = S S S S S`, contradicting F9!
              have hfac2 : IsFactorTwo y₂ [y₂ (i - 4), SL.S, SL.S, SL.S, SL.S, SL.S, y₂ (i + 2)] := by
                refine ⟨i - 4, ?_⟩
                apply sliceTwo_eq_of_len _ _ _ _ rfl
                intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
                  simp at hk; omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [show i - 4 + 1 = i - 3 by omega, show i - 4 + 2 = i - 2 by omega,
                        show i - 4 + 3 = i - 1 by omega, show i - 4 + 4 = i by omega,
                        show i - 4 + 5 = i + 1 by omega, show i - 4 + 6 = i + 2 by omega,
                        hm3', hm2', hm1', h0, h1]
              have hfac_y := isMorphImage_factor hm12 hfac2
              have heq_m : applyMorph (fun a => iterMorph Phi 2 [a])
                  [y₂ (i - 4), SL.S, SL.S, SL.S, SL.S, SL.S, y₂ (i + 2)] =
                  iterMorph Phi 2 [y₂ (i - 4), SL.S, SL.S, SL.S, SL.S, SL.S, y₂ (i + 2)] := by
                cases y₂ (i - 4) <;> cases y₂ (i + 2) <;> decide
              rw [heq_m] at hfac_y
              exact hnoB _ (mem_B_F9 _ _) hfac_y
      -- Perform third `Phi`-parsing: `y₂ = Phi(y₃)`
      rcases phi_parse_of_no_SS_no_LLL hrec2 hnoSS2 hnoLLL2 with ⟨y₃, hm3, hrec3⟩
      have hm123 : IsMorphImage (fun a => iterMorph Phi 3 [a]) y y₃ := by
        have hc := isMorphImage_comp hm12 hm3
        have hfun : (fun a => applyMorph (fun b => iterMorph Phi 2 [b]) (Phi a)) =
            (fun a => iterMorph Phi 3 [a]) := by
          funext a; cases a <;> decide
        rwa [hfun] at hc
      right
      exact ⟨hnoSS, y₃, isMorphImage_Phi_three_to_theta hm123, hrec3⟩

end RoteFibonacciReversal
