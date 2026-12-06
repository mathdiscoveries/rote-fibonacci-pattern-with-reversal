/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Order.Zorn
public import Mathlib.Data.EReal.Basic
public import RoteFibonacciReversal.Level0AndPhiParsing

/-!
# Step 5 Descent (`μ² ∘ τ = τ ∘ Φ`), Main Rigidity Theorem factor-language rigidity, and Checked Conjecture 46 Corollary

This module completes the 100% unconditional pure-kernel formalization of **Factor-Language Rigidity** with
**ZERO Walnut or external hypotheses**:

1. **Algebraic `r`-Hierarchy (`μ² ∘ τ = τ ∘ Φ`)**:
   With `τ(S) = 010`, `τ(L) = 01010`, and `phiInf = Φ^∞(S)`, we prove `μ² ∘ τ = τ ∘ Φ`, hence
   `fibWord = τ(phiInf)` and `H level0Pair false (prefixOf phiInf n)` is a prefix of `roteFib`
   for every `n : ℕ`. Conjugation `Φ³(u) c = c θ(u)` closes `Fact(phiInf)` under `θ`, so by
   induction on `i`, every factor `u` of `phiInf` satisfies `IsFactorOne roteFib (H (levelPair i) ph u)`
   for some phase `ph`. No appeal to Du et al. Theorem 37 (Walnut) is needed!
2. **Infinite Descent (`descent_level`)** and **Main Theorem factor-language rigidity**:
   - `rote_fib_rigidity_two_sided`: every two-sided recurrent `x : ℤ → Bool` avoiding `x x x^R`
     is either periodic or satisfies `∀ u, IsFactorTwo x u ↔ IsFactorOne roteFib u`.
   - `rote_fib_rigidity_one_sided`: every one-sided recurrent `x : ℕ → Bool` avoiding `x x x^R`
     is either periodic or satisfies `HasSameFactorsOne x roteFib`.
   - `rote_fib_rigidity_grf_b5`: same theorem stated directly for Badkobeh–Ochem's `wGrf = g_rf(b_5)`.
3. **Checked Conjecture 46 Corollary**:
   Via Zorn's lemma on bi-extendable factorial subshift languages (`exists_recurrentTwo_in_factors`),
   every arbitrary (not necessarily recurrent) infinite binary `x x x^R`-avoider `w : ℕ → Bool`
   either contains arbitrarily high integer powers or contains every factor of `roteFib`
   (`arbitrary_avoider_dichotomy`), and unconditionally satisfies
   `((2 + φ : ℝ) : EReal) ≤ critExpEReal w` (`arbitrary_avoider_critExpEReal_ge_two_add_phi`).
-/

@[expose] public section

namespace RoteFibonacciReversal

/-! ## Section 1: Algebraic `r`-Hierarchy via `μ² ∘ τ = τ ∘ Φ` (Zero Walnut Needed) -/

/-- The fixed point `Φ^∞(S)` of `Φ : S ↦ SL, L ↦ SLL`. -/
def phiInf : ℕ → SL := fixedPoint Phi SL.S Phi_prolongable

/-- Connecting morphism `τ : S ↦ 010, L ↦ 01010` satisfying `μ² ∘ τ = τ ∘ Φ`. -/
def tau : SL → List Bool
  | SL.S => [false, true, false]
  | SL.L => [false, true, false, true, false]

theorem tau_length_odd (a : SL) : (tau a).length % 2 = 1 := by
  cases a <;> decide

theorem fibMorph2_tau_eq_tau_Phi (a : SL) :
    iterMorph fibMorph 2 (tau a) = applyMorph tau (Phi a) := by
  cases a <;> decide

theorem fibMorph2_applyMorph_tau (u : List SL) :
    iterMorph fibMorph 2 (applyMorph tau u) = applyMorph tau (applyMorph Phi u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [applyMorph_cons, iterMorph_append, applyMorph_append, fibMorph2_tau_eq_tau_Phi, ih]

/-- Exact algebraic identity: `τ(Φ^k(S)) = μ^{2k+2}(0)` for every `k : ℕ`. -/
theorem applyMorph_tau_iterMorph_Phi (k : ℕ) :
    applyMorph tau (iterMorph Phi k [SL.S]) = iterMorph fibMorph (2 * k + 2) [false] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [iterMorph_succ, ← fibMorph2_applyMorph_tau, ih, ← iterMorph_add]
    congr 1; omega

/-- Every `τ(prefixOf phiInf n)` is a prefix of `fibWord`. -/
theorem applyMorph_tau_prefix_eq_fibWord (n : ℕ) :
    applyMorph tau (prefixOf phiInf n) =
      prefixOf fibWord (applyMorph tau (prefixOf phiInf n)).length := by
  have hpre : applyMorph tau (prefixOf phiInf n) <+: iterMorph fibMorph (2 * n + 2) [false] := by
    rw [← applyMorph_tau_iterMorph_Phi n]
    exact applyMorph_prefix_of_prefix tau (fixedPoint_prefix_isPrefix Phi_prolongable n)
  symm
  rw [prefixOf, sliceOne_eq_iff]
  intro k hk
  simp only [Nat.zero_add]
  have hk' : k < (iterMorph fibMorph (2 * n + 2) [false]).length := lt_of_lt_of_le hk hpre.length_le
  unfold fibWord
  rw [fixedPoint_eq_iterMorph_getElem fibMorph_prolongable hk']
  exact getElem_eq_of_prefix hpre k hk

/-- Run-length transducer of Du–Mousavi–Schaeffer–Shallit Theorem 35 Description 0:
maps bit `b` to a run of `2 - b.toNat` copies of `ph`, flipping `ph` after each letter. -/
def runMap : Bool → List Bool → List Bool
  | _, [] => []
  | ph, b :: u => List.replicate (2 - b.toNat) ph ++ runMap (!ph) u

@[simp] theorem runMap_nil (ph : Bool) : runMap ph [] = [] := rfl
@[simp] theorem runMap_cons (ph b : Bool) (u : List Bool) :
    runMap ph (b :: u) = List.replicate (2 - b.toNat) ph ++ runMap (!ph) u := rfl

theorem runMap_append (ph : Bool) (u v : List Bool) :
    runMap ph (u ++ v) = runMap ph u ++ runMap (flipParity ph u.length) v := by
  induction u generalizing ph with
  | nil => simp
  | cons b u ih =>
    simp only [List.cons_append, runMap_cons, ih, List.append_assoc, List.length_cons]
    rw [flipParity_succ]

theorem runMap_tau (ph : Bool) (a : SL) :
    runMap ph (tau a) = applyPhase ph (blk level0Pair a) := by
  cases ph <;> cases a <;> decide

/-- Exact algebraic factorization: `runMap ph (τ(u)) = H level0Pair ph u`. -/
theorem runMap_applyMorph_tau (ph : Bool) (u : List SL) :
    runMap ph (applyMorph tau u) = H level0Pair ph u := by
  induction u generalizing ph with
  | nil => rfl
  | cons a u ih =>
    simp only [applyMorph_cons, runMap_append, runMap_tau, H_cons]
    have hfp : flipParity ph (tau a).length = !ph := by
      unfold flipParity; simp [tau_length_odd a]
    rw [hfp, ih]

theorem runMap_prefixOf_fibWord (k : ℕ) :
    runMap false (prefixOf fibWord k) = prefixOf roteFib (fibBeattyStep k) := by
  rw [← roteFib_run_description]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixOf_succ, runMap_append, ih, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
    have hfp : flipParity false (prefixOf fibWord k).length = decide (k % 2 = 1) := by
      rw [prefixOf_length]
      unfold flipParity
      by_cases h : k % 2 = 1 <;> simp [h]
    rw [hfp]
    simp [runMap]

/-- Every `H level0Pair false (prefixOf phiInf n)` is an exact prefix of `roteFib`. -/
theorem H_level0_prefix_phiInf_eq_roteFib (n : ℕ) :
    H level0Pair false (prefixOf phiInf n) =
      prefixOf roteFib (H level0Pair false (prefixOf phiInf n)).length := by
  have h1 : H level0Pair false (prefixOf phiInf n) =
      prefixOf roteFib (fibBeattyStep (applyMorph tau (prefixOf phiInf n)).length) := by
    conv_lhs =>
      rw [← runMap_applyMorph_tau, applyMorph_tau_prefix_eq_fibWord, runMap_prefixOf_fibWord]
  have hlen : (H level0Pair false (prefixOf phiInf n)).length =
      fibBeattyStep (applyMorph tau (prefixOf phiInf n)).length := by
    rw [h1, prefixOf_length]
  rw [hlen]
  exact h1

/-- `Fact(phiInf)` is closed under `theta` (via `Φ³(u) c = c θ(u)`). -/
theorem phiInf_factor_theta {u : List SL} (hu : IsFactorOne phiInf u) :
    IsFactorOne phiInf (applyMorph theta u) := by
  rcases hu with ⟨i, hi⟩
  set m : ℕ := i + u.length
  have hu_in_pre : u <:+: prefixOf phiInf m := by
    refine ⟨prefixOf phiInf i, [], ?_⟩
    have h := prefixOf_add phiInf i u.length
    simp only [m, h, hi, List.append_nil]
  have hu_in_iter : u <:+: iterMorph Phi m [SL.S] := by
    rcases fixedPoint_prefix_isPrefix Phi_prolongable m with ⟨t, ht⟩
    rcases hu_in_pre with ⟨p, s, hps⟩
    refine ⟨p, s ++ t, ?_⟩
    rw [← ht]
    change p ++ u ++ (s ++ t) = prefixOf phiInf m ++ t
    rw [← hps]; simp [List.append_assoc]
  have hth_in : applyMorph theta u <:+: cWord ++ applyMorph theta (iterMorph Phi m [SL.S]) := by
    rcases applyMorph_infix_of_infix theta hu_in_iter with ⟨p, s, hps⟩
    exact ⟨cWord ++ p, s, by rw [← hps]; simp [List.append_assoc]⟩
  rw [← iterMorph_Phi_three_conj, ← iterMorph_add] at hth_in
  -- Show `iterMorph Phi (3 + m) [S] ++ cWord <+: iterMorph Phi (3 + (m + 1)) [S]`
  have hstep_ne : ∃ a : SL, ∃ rest : List SL,
      iterMorph Phi (m + 1) [SL.S] = iterMorph Phi m [SL.S] ++ a :: rest := by
    rcases iterMorph_prefix_step Phi_prolongable m with ⟨t, ht⟩
    have ht_ne : t ≠ [] := by
      intro hemp
      rw [hemp, List.append_nil] at ht
      have h1 : iterMorph Phi (m + 1) [SL.S] =
          iterMorph Phi m [SL.S] ++ iterMorph Phi m [SL.L] := by
        rw [iterMorph_comm, applyMorph_singleton]
        change iterMorph Phi m ([SL.S] ++ [SL.L]) = _
        rw [iterMorph_append]
      have hlen1 := congrArg List.length ht
      rw [h1, List.length_append] at hlen1
      have hpos : 1 ≤ (iterMorph Phi m [SL.L]).length :=
        iterMorph_length_ge Phi Phi_prolongable.1 m [SL.L]
      omega
    cases t with
    | nil => exact absurd rfl ht_ne
    | cons a rest => exact ⟨a, rest, ht.symm⟩
  rcases hstep_ne with ⟨a, rest, hstep⟩
  have hpre_c : iterMorph Phi (3 + m) [SL.S] ++ cWord <+: iterMorph Phi (3 + (m + 1)) [SL.S] := by
    rw [iterMorph_add Phi 3 (m + 1), hstep, iterMorph_append, ← iterMorph_add]
    have hsplit : iterMorph Phi 3 (a :: rest) = iterMorph Phi 3 [a] ++ iterMorph Phi 3 rest := by
      simp
    rw [hsplit]
    rcases Phi_three_starts_with_cWord a with ⟨tc, htc⟩
    refine ⟨tc ++ iterMorph Phi 3 rest, ?_⟩
    rw [← htc]
    simp [List.append_assoc]
  have hth_in_big : applyMorph theta u <:+: iterMorph Phi (3 + (m + 1)) [SL.S] := by
    rcases hth_in with ⟨p, s, hps⟩
    rcases hpre_c with ⟨t, ht⟩
    exact ⟨p, s ++ t, by rw [← ht, ← hps]; simp [List.append_assoc]⟩
  exact isFactorOne_of_infix hth_in_big
    (isFactorOne_of_prefix (fixedPoint_prefix_eq Phi_prolongable (3 + (m + 1))))

/-- **Algebraic Level-`i` Hierarchy of `roteFib` (ZERO Walnut Needed):**
For EVERY level `i : ℕ` and EVERY factor `u` of `phiInf`, there exists a phase `ph : Bool`
such that `H (levelPair i) ph u` is a factor of `roteFib`. -/
theorem roteFib_contains_H_levelPair (i : ℕ) :
    ∀ u : List SL, IsFactorOne phiInf u →
      ∃ ph : Bool, IsFactorOne roteFib (H (levelPair i) ph u) := by
  induction i with
  | zero =>
    intro u ⟨a, ha⟩
    refine ⟨flipParity false a, ?_⟩
    have hpre_split : prefixOf phiInf (a + u.length) = prefixOf phiInf a ++ u := by
      rw [prefixOf_add, ha]
    have hH_split : H level0Pair false (prefixOf phiInf (a + u.length)) =
        H level0Pair false (prefixOf phiInf a) ++ H level0Pair (flipParity false a) u := by
      rw [hpre_split, H_append, prefixOf_length]
    have hinf : H level0Pair (flipParity false a) u <:+:
        H level0Pair false (prefixOf phiInf (a + u.length)) :=
      ⟨H level0Pair false (prefixOf phiInf a), [], by rw [hH_split, List.append_nil]⟩
    exact isFactorOne_of_infix hinf
      (isFactorOne_of_prefix (H_level0_prefix_phiInf_eq_roteFib (a + u.length)).symm)
  | succ i ih =>
    intro u hu
    rcases ih (applyMorph theta u) (phiInf_factor_theta hu) with ⟨ph, hfac⟩
    refine ⟨ph, ?_⟩
    change IsFactorOne roteFib (H (nextPair (levelPair i)) ph u)
    rwa [H_nextPair]

/-- All three non-`SS` 2-factors (`SL`, `LS`, `LL`) occur in `phiInf` (inside `Φ²(S) = SLSLL`). -/
theorem phiInf_has_non_SS_pair (a b : SL) (h : ¬ (a = SL.S ∧ b = SL.S)) :
    IsFactorOne phiInf [a, b] := by
  have hpre : prefixOf phiInf 5 = [SL.S, SL.L, SL.S, SL.L, SL.L] :=
    fixedPoint_prefix_eq Phi_prolongable 2
  have hfac5 : IsFactorOne phiInf [SL.S, SL.L, SL.S, SL.L, SL.L] := isFactorOne_of_prefix hpre
  cases a <;> cases b
  · exact absurd ⟨rfl, rfl⟩ h
  · exact isFactorOne_of_infix ⟨[], [SL.S, SL.L, SL.L], rfl⟩ hfac5
  · exact isFactorOne_of_infix ⟨[SL.S], [SL.L, SL.L], rfl⟩ hfac5
  · exact isFactorOne_of_infix ⟨[SL.S, SL.L, SL.S], [], rfl⟩ hfac5

/-! ## Section 2: Infinite Descent and Main Rigidity Theorems (factor-language rigidity) -/

/-- Step 5 inductive descent: every two-sided recurrent aperiodic `x x x^R`-avoider decomposes
at EVERY level `i : ℕ` as `IsHImage (levelPair i) x y_i` with `y_i` recurrent and `SS`-free. -/
theorem descent_level {x : ℤ → Bool} (hrec : RecurrentTwo x) (hav : AvoidsXXXRTwo x)
    (haper : ¬ PeriodicTwo x) (i : ℕ) :
    ∃ y : ℤ → SL, IsHImage (levelPair i) x y ∧ RecurrentTwo y ∧
      (∀ k : ℤ, ¬ (y k = SL.S ∧ y (k + 1) = SL.S)) := by
  have hcore : ∀ n : ℕ, ∃ y : ℤ → SL, IsHImage (levelPair n) x y ∧ RecurrentTwo y := by
    intro n
    induction n with
    | zero =>
      rcases level0_structure hrec hav with hper | h0
      · exact absurd hper haper
      · exact h0
    | succ n ih =>
      rcases ih with ⟨y, hhy, hrecy⟩
      have hnoB := isHImage_avoids_B_set hhy hav
      rcases three_phi_parsings hrecy hnoB with hpery | ⟨_, y', hth, hrec'⟩
      · exact absurd (periodicTwo_of_isHImage hhy hpery) haper
      · exact ⟨y', isHImage_nextPair_of_theta hhy hth, hrec'⟩
  rcases hcore i with ⟨y, hhy, hrecy⟩
  have hnoB := isHImage_avoids_B_set hhy hav
  rcases three_phi_parsings hrecy hnoB with hpery | ⟨hnoSS, _⟩
  · exact absurd (periodicTwo_of_isHImage hhy hpery) haper
  · exact ⟨y, hhy, hrecy, hnoSS⟩

/-- **factor-language rigidity Main Rigidity Theorem (Two-Sided, 100% Unconditional):**
Every two-sided recurrent binary word `x : ℤ → Bool` avoiding `x x x^R` is either periodic
or has the exact same set of finite factors as the Rote–Fibonacci word `r`. -/
theorem rote_fib_rigidity_two_sided {x : ℤ → Bool} (hrec : RecurrentTwo x) (hav : AvoidsXXXRTwo x) :
    PeriodicTwo x ∨ ∀ u : List Bool, IsFactorTwo x u ↔ IsFactorOne roteFib u := by
  by_cases hper : PeriodicTwo x
  · exact Or.inl hper
  · right
    -- Inclusion 1: `Fact(x) ⊆ Fact(roteFib)`
    have hsub : ∀ v : List Bool, IsFactorTwo x v → IsFactorOne roteFib v := by
      intro v hv
      rcases descent_level hrec hav hper v.length with ⟨y, hhy, _, hnoSS⟩
      have hlen_le : v.length ≤ (blk (levelPair v.length) SL.S).length := by
        have hgrow := levelPair_blk_S_length_ge v.length
        have hpow : v.length ≤ 2 ^ v.length := le_of_lt Nat.lt_two_pow_self
        omega
      rcases isHImage_factor_in_two_blocks hhy hv hlen_le with ⟨k, ph_x, hv_in⟩
      have hpair_phi : IsFactorOne phiInf [y k, y (k + 1)] :=
        phiInf_has_non_SS_pair (y k) (y (k + 1)) (hnoSS k)
      rcases roteFib_contains_H_levelPair v.length [y k, y (k + 1)] hpair_phi with ⟨ph_r, hr_fac⟩
      by_cases hph : ph_x = ph_r
      · subst hph
        exact isFactorOne_of_infix hv_in hr_fac
      · have hph_not : ph_r = !ph_x := by cases ph_x <;> cases ph_r <;> simp_all
        rw [hph_not, H_comp] at hr_fac
        have hcomp_in : compWord v <:+: compWord (H (levelPair v.length) ph_x [y k, y (k + 1)]) := by
          rcases hv_in with ⟨p, s, hps⟩
          exact ⟨compWord p, compWord s, by rw [← hps]; simp [List.append_assoc]⟩
        exact (roteFib_factors_closed_comp v).mpr (isFactorOne_of_infix hcomp_in hr_fac)
    -- Inclusion 2: `Fact(roteFib) ⊆ Fact(x)` via uniform recurrence of `roteFib`
    intro u
    refine ⟨hsub u, ?_⟩
    intro hu_r
    rcases roteFib_uniformly_recurrent u hu_r with ⟨R, hR⟩
    set w := sliceTwo x 0 (R + u.length)
    have hw_r : IsFactorOne roteFib w := hsub w ⟨0, by simp [w]⟩
    rcases hw_r with ⟨n, hn⟩
    rcases hR n with ⟨k, hkR, hk⟩
    have hu_in_w : u <:+: w := by
      refine ⟨sliceOne roteFib n k, sliceOne roteFib (n + k + u.length) (R - k), ?_⟩
      have hsplit : sliceOne roteFib n (R + u.length) =
          sliceOne roteFib n k ++ sliceOne roteFib (n + k) u.length ++
          sliceOne roteFib (n + k + u.length) (R - k) := by
        have h1 : R + u.length = (k + u.length) + (R - k) := by omega
        rw [h1, sliceOne_add, sliceOne_add]
        simp [Nat.add_assoc]
      rw [← hn]
      have hwlen : w.length = R + u.length := sliceTwo_length _ _ _
      rw [hwlen, hsplit, hk]
    exact isFactorTwo_of_infix hu_in_w ⟨0, by simp [w]⟩

/-- **factor-language rigidity Main Rigidity Theorem (One-Sided, 100% Unconditional):**
Every one-sided recurrent binary word `x : ℕ → Bool` avoiding `x x x^R` is either strictly
periodic or has the exact same set of finite factors as the Rote–Fibonacci word `r`. -/
theorem rote_fib_rigidity_one_sided {x : ℕ → Bool} (hrec : RecurrentOne x) (hav : AvoidsXXXROne x) :
    PeriodicOne x ∨ HasSameFactorsOne x roteFib := by
  rcases oneSided_to_twoSided x hrec with ⟨y, hfac, hrecy, hpery, havy⟩
  rcases rote_fib_rigidity_two_sided hrecy (havy hav) with hpy | hsame
  · exact Or.inl (hpery hpy)
  · right
    intro u
    rw [← hfac u]
    exact hsame u

/-- **Combined Rigidity Theorem for Badkobeh–Ochem's `g_rf(b_5)`:**
Every one-sided recurrent binary word avoiding `x x x^R` is either strictly periodic or has
the exact same set of finite factors as `g_rf(b_5)`. -/
theorem rote_fib_rigidity_grf_b5 {x : ℕ → Bool} (hrec : RecurrentOne x) (hav : AvoidsXXXROne x) :
    PeriodicOne x ∨ HasSameFactorsOne x wGrf := by
  rcases rote_fib_rigidity_one_sided hrec hav with hper | hsame
  · exact Or.inl hper
  · right
    intro u
    exact (hsame u).trans (wGrf_hasSameFactors_roteFib u).symm

/-! ## Section 3: Minimal Subshift via Zorn's Lemma and Checked Conjecture 46 Corollary -/

/-- A nonempty factorial bi-extendable binary language (the language of a nonempty subshift). -/
def IsSubshiftLang (L : Set (List Bool)) : Prop :=
  ([] ∈ L) ∧
  (∀ u v : List Bool, u <:+: v → v ∈ L → u ∈ L) ∧
  (∀ u : List Bool, u ∈ L → ∃ a b : Bool, a :: u ++ [b] ∈ L)

/-- Every one-sided infinite binary word `w` has a two-sided recurrent word `x` in its
orbit closure (`∀ u, IsFactorTwo x u → IsFactorOne w u`), constructed via Zorn's lemma
on minimal bi-extendable factorial languages. -/
theorem exists_recurrentTwo_in_factors (w : ℕ → Bool) :
    ∃ x : ℤ → Bool, RecurrentTwo x ∧ ∀ u : List Bool, IsFactorTwo x u → IsFactorOne w u := by
  -- Initial subshift language `L₀`: factors occurring at arbitrarily large positions in `w`
  let L₀ : Set (List Bool) := { u | ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ sliceOne w i u.length = u }
  have hL₀_sub : IsSubshiftLang L₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro N; exact ⟨N, le_refl N, rfl⟩
    · intro u v huv hv N
      rcases huv with ⟨pre, suf, rfl⟩
      rcases hv N with ⟨i, hiN, hi⟩
      refine ⟨i + pre.length, by omega, ?_⟩
      rw [sliceOne_eq_iff] at hi ⊢
      intro k hk
      have hk' : pre.length + k < (pre ++ u ++ suf).length := by simp; omega
      have hget := hi (pre.length + k) hk'
      have hidx : (pre ++ u ++ suf)[pre.length + k]'hk' = u[k]'hk := by
        have h1 : (pre ++ u ++ suf)[pre.length + k]'hk' = (pre ++ u)[pre.length + k]'(by simp; omega) :=
          List.getElem_append_left (by simp; omega)
        rw [h1, List.getElem_append_right (by omega)]; simp
      rw [← hidx, ← hget]; congr 1; omega
    · intro u hu
      by_contra hnone
      push Not at hnone
      have hfin : ∀ a b : Bool, ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
          sliceOne w i (a :: u ++ [b]).length ≠ a :: u ++ [b] := by
        intro a b
        have h := hnone a b
        dsimp [L₀] at h
        push Not at h
        exact h
      rcases hfin false false with ⟨N00, h00⟩
      rcases hfin false true with ⟨N01, h01⟩
      rcases hfin true false with ⟨N10, h10⟩
      rcases hfin true true with ⟨N11, h11⟩
      let M : ℕ := max (max N00 N01) (max N10 N11) + 1
      rcases hu M with ⟨i, hiM, hi⟩
      have hi1 : 1 ≤ i := by omega
      let a := w (i - 1)
      let b := w (i + u.length)
      have hext : sliceOne w (i - 1) (a :: u ++ [b]).length = a :: u ++ [b] := by
        have hlen : (a :: u ++ [b]).length = 1 + u.length + 1 := by simp; omega
        rw [hlen, sliceOne_succ, sliceOne_add]
        have h1 : sliceOne w (i - 1) 1 = [a] := by
          refine sliceOne_eq_of_len _ _ _ _ rfl ?_
          intro k hk; have : k = 0 := by simp at hk; omega
          subst this; simp [a]
        have hmid : i - 1 + 1 = i := by omega
        have hend : i - 1 + (1 + u.length) = i + u.length := by omega
        rw [h1, hmid, hi, hend]
        rfl
      cases ha : a <;> cases hb : b
      · exact h00 (i - 1) (by omega) (by simpa [ha, hb] using hext)
      · exact h01 (i - 1) (by omega) (by simpa [ha, hb] using hext)
      · exact h10 (i - 1) (by omega) (by simpa [ha, hb] using hext)
      · exact h11 (i - 1) (by omega) (by simpa [ha, hb] using hext)
  -- Apply Zorn's lemma to find a minimal `IsSubshiftLang` contained in `L₀`
  let S : Set (Set (List Bool)) := { L | IsSubshiftLang L ∧ L ⊆ L₀ }
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ lb ∈ S, ∀ L ∈ C, lb ⊆ L := by
    intro C hCS hCchain hCne
    refine ⟨⋂₀ C, ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun L hL => Set.sInter_subset_of_mem hL⟩
    · intro L hL; exact (hCS hL).1.1
    · intro u v huv hv L hL; exact (hCS hL).1.2.1 u v huv (hv L hL)
    · intro u hu
      by_contra hnone
      push Not at hnone
      have hexL : ∀ a b : Bool, ∃ L ∈ C, a :: u ++ [b] ∉ L := by
        intro a b
        have h := hnone a b
        simp only [Set.mem_sInter, not_forall] at h
        rcases h with ⟨L, hLC, hnL⟩
        exact ⟨L, hLC, hnL⟩
      rcases hexL false false with ⟨L00, hL00, hn00⟩
      rcases hexL false true with ⟨L01, hL01, hn01⟩
      rcases hexL true false with ⟨L10, hL10, hn10⟩
      rcases hexL true true with ⟨L11, hL11, hn11⟩
      -- Find minimum among 4 sets in the chain
      have hmin2 : ∀ {A B : Set (List Bool)}, A ∈ C → B ∈ C →
          ∃ M ∈ C, M ⊆ A ∧ M ⊆ B := by
        intro A B hA hB
        rcases hCchain.total hA hB with hAB | hBA
        · exact ⟨A, hA, Set.Subset.rfl, hAB⟩
        · exact ⟨B, hB, hBA, Set.Subset.rfl⟩
      rcases hmin2 hL00 hL01 with ⟨M1, hM1, hM1_00, hM1_01⟩
      rcases hmin2 hL10 hL11 with ⟨M2, hM2, hM2_10, hM2_11⟩
      rcases hmin2 hM1 hM2 with ⟨M, hM, hM_1, hM_2⟩
      have huM : u ∈ M := hu M hM
      rcases (hCS hM).1.2.2 u huM with ⟨a, b, hab⟩
      cases a <;> cases b
      · exact hn00 (hM1_00 (hM_1 hab))
      · exact hn01 (hM1_01 (hM_1 hab))
      · exact hn10 (hM2_10 (hM_2 hab))
      · exact hn11 (hM2_11 (hM_2 hab))
    · rcases hCne with ⟨L, hL⟩
      exact (Set.sInter_subset_of_mem hL).trans (hCS hL).2
  rcases zorn_superset_nonempty S hchain L₀ ⟨hL₀_sub, Set.Subset.rfl⟩ with ⟨Lmin, hLmin_sub, hLmin_min⟩
  have hLmin_mem : Lmin ∈ S := hLmin_min.prop
  -- Build a bi-infinite word `x : ℤ → Bool` whose finite factors all lie in `Lmin`
  let stepWord : (v : { u : List Bool // u ∈ Lmin }) → { u : List Bool // u ∈ Lmin } := fun ⟨u, hu⟩ =>
    let a := Classical.choose (hLmin_mem.1.2.2 u hu)
    let b := Classical.choose (Classical.choose_spec (hLmin_mem.1.2.2 u hu))
    ⟨a :: u ++ [b], Classical.choose_spec (Classical.choose_spec (hLmin_mem.1.2.2 u hu))⟩
  let seq : ℕ → { u : List Bool // u ∈ Lmin } := fun k => stepWord^[k] ⟨[], hLmin_mem.1.1⟩
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = stepWord (seq k) := fun k =>
    Function.iterate_succ_apply' stepWord k ⟨[], hLmin_mem.1.1⟩
  have hseq_len : ∀ k : ℕ, (seq k).val.length = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hseq_succ k]
      simp only [stepWord, List.length_cons, List.length_append, List.length_nil, ih]
      omega
  have hseq_step : ∀ k : ℕ, ∃ a b : Bool, (seq (k + 1)).val = a :: (seq k).val ++ [b] := by
    intro k
    rw [hseq_succ k]
    exact ⟨_, _, rfl⟩
  have hseq_agree : ∀ (k : ℕ) (t : ℤ) (ht1 : -(k : ℤ) ≤ t) (ht2 : t < (k : ℤ)),
      (seq (k + 1)).val[Int.toNat ((k + 1 : ℤ) + t)]'(by rw [hseq_len]; omega) =
      (seq k).val[Int.toNat ((k : ℤ) + t)]'(by rw [hseq_len]; omega) := by
    intro k t ht1 ht2
    rcases hseq_step k with ⟨a, b, hab⟩
    have hidx : Int.toNat ((k + 1 : ℤ) + t) = Int.toNat ((k : ℤ) + t) + 1 := by omega
    have hlt : Int.toNat ((k : ℤ) + t) < (seq k).val.length := by rw [hseq_len]; omega
    have hget : ∀ (l : List Bool) (hl : l = a :: (seq k).val ++ [b]) (idx : ℕ)
        (h1 : idx < l.length) (h2 : idx = Int.toNat ((k : ℤ) + t) + 1),
        l[idx]'h1 = (seq k).val[Int.toNat ((k : ℤ) + t)]'hlt := by
      intro l hl idx h1 h2
      subst hl; subst h2
      simp [List.getElem_append_left hlt]
    exact hget (seq (k + 1)).val hab _ _ hidx
  have hseq_agree_le : ∀ {k m : ℕ} (_ : k ≤ m) (t : ℤ) (ht1 : -(k : ℤ) ≤ t) (ht2 : t < (k : ℤ)),
      (seq m).val[Int.toNat ((m : ℤ) + t)]'(by rw [hseq_len]; omega) =
      (seq k).val[Int.toNat ((k : ℤ) + t)]'(by rw [hseq_len]; omega) := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _ _; rfl
    | @step m' hle ih =>
      intro t ht1 ht2
      have hle' : (k : ℤ) ≤ (m' : ℤ) := Int.ofNat_le.mpr hle
      have harg : ((m'.succ : ℕ) : ℤ) = (m' : ℤ) + 1 := by push_cast; ring
      have h1 := hseq_agree m' t (by omega) (by omega)
      have h2 := ih t ht1 ht2
      simpa [harg] using h1.trans h2
  let x : ℤ → Bool := fun t =>
    (seq (t.natAbs + 1)).val[Int.toNat (((t.natAbs + 1 : ℕ) : ℤ) + t)]'(by rw [hseq_len]; omega)
  have hx_eq : ∀ (k : ℕ) (t : ℤ) (ht1 : -(k : ℤ) ≤ t) (ht2 : t < (k : ℤ)),
      x t = (seq k).val[Int.toNat ((k : ℤ) + t)]'(by rw [hseq_len]; omega) := by
    intro k t ht1 ht2
    dsimp [x]
    rcases le_total (t.natAbs + 1) k with hle | hge
    · exact (hseq_agree_le hle t (by omega) (by omega)).symm
    · exact hseq_agree_le hge t ht1 ht2
  -- Every factor of `x` lies in `Lmin`
  have hfac_in_Lmin : ∀ u : List Bool, IsFactorTwo x u → u ∈ Lmin := by
    rintro u ⟨i, hi⟩
    let k : ℕ := i.natAbs + u.length + 1
    have hu_in_seq : u <:+: (seq k).val := by
      set off : ℕ := Int.toNat ((k : ℤ) + i)
      have hoff : (off : ℤ) = (k : ℤ) + i := Int.toNat_of_nonneg (by omega)
      have hbound : off + u.length ≤ (seq k).val.length := by rw [hseq_len]; omega
      refine ⟨(seq k).val.take off, (seq k).val.drop (off + u.length), ?_⟩
      have hmid : ((seq k).val.drop off).take u.length = u := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_drop]; omega
        · intro j hj1 hj2
          rw [List.getElem_take, List.getElem_drop]
          have hx' := hx_eq k (i + (j : ℤ)) (by omega) (by omega)
          have harg : Int.toNat ((k : ℤ) + (i + (j : ℤ))) = off + j := by omega
          have hget := (sliceTwo_eq_iff x i u).mp hi j hj2
          rw [← hget, hx']
          exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, harg])
      have hsplit : (seq k).val =
          (seq k).val.take off ++ ((seq k).val.drop off).take u.length ++
          (seq k).val.drop (off + u.length) := by
        have h1 := (List.take_append_drop off (seq k).val).symm
        have h2 : (seq k).val.drop off =
            ((seq k).val.drop off).take u.length ++ (seq k).val.drop (off + u.length) := by
          have hdd : ((seq k).val.drop off).drop u.length = (seq k).val.drop (off + u.length) :=
            List.drop_drop
          rw [← hdd, List.take_append_drop]
        conv_lhs => rw [h1, h2]
        simp [List.append_assoc]
      rw [hmid] at hsplit
      exact hsplit.symm
    exact hLmin_mem.1.2.1 u (seq k).val hu_in_seq (seq k).property
  -- Now let `Lx` be the factors occurring at arbitrarily large positive positions in `x`
  let Lx : Set (List Bool) := { u | ∀ N : ℕ, ∃ i : ℤ, (N : ℤ) ≤ i ∧ sliceTwo x i u.length = u }
  have hLx_sub_Lmin : Lx ⊆ Lmin := by
    intro u hu
    rcases hu 0 with ⟨i, _, hi⟩
    exact hfac_in_Lmin u ⟨i, hi⟩
  have hLx_isSub : IsSubshiftLang Lx := by
    refine ⟨?_, ?_, ?_⟩
    · intro N; exact ⟨(N : ℤ), le_refl _, rfl⟩
    · intro u v huv hv N
      rcases huv with ⟨pre, suf, rfl⟩
      rcases hv N with ⟨i, hiN, hi⟩
      refine ⟨i + (pre.length : ℤ), by omega, ?_⟩
      rw [sliceTwo_eq_iff] at hi ⊢
      intro k hk
      have hk' : pre.length + k < (pre ++ u ++ suf).length := by simp; omega
      have hget := hi (pre.length + k) hk'
      have hidx : (pre ++ u ++ suf)[pre.length + k]'hk' = u[k]'hk := by
        have h1 : (pre ++ u ++ suf)[pre.length + k]'hk' = (pre ++ u)[pre.length + k]'(by simp; omega) :=
          List.getElem_append_left (by simp; omega)
        rw [h1, List.getElem_append_right (by omega)]; simp
      rw [← hidx, ← hget]; congr 1; omega
    · intro u hu
      by_contra hnone
      push Not at hnone
      have hfin : ∀ a b : Bool, ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i →
          sliceTwo x i (a :: u ++ [b]).length ≠ a :: u ++ [b] := by
        intro a b
        have h := hnone a b
        dsimp [Lx] at h
        push Not at h
        exact h
      rcases hfin false false with ⟨N00, h00⟩
      rcases hfin false true with ⟨N01, h01⟩
      rcases hfin true false with ⟨N10, h10⟩
      rcases hfin true true with ⟨N11, h11⟩
      let M : ℕ := max (max N00 N01) (max N10 N11) + 1
      rcases hu M with ⟨i, hiM, hi⟩
      let a := x (i - 1)
      let b := x (i + (u.length : ℤ))
      have hext : sliceTwo x (i - 1) (a :: u ++ [b]).length = a :: u ++ [b] := by
        have hlen : (a :: u ++ [b]).length = 1 + u.length + 1 := by simp; omega
        rw [hlen, sliceTwo_succ, sliceTwo_add]
        have h1 : sliceTwo x (i - 1) 1 = [a] := by
          refine sliceTwo_eq_of_len _ _ _ _ rfl ?_
          intro k hk; have : k = 0 := by simp at hk; omega
          subst this; simp [a]
        have hmid : i - 1 + (1 : ℕ) = i := by omega
        have hend : i - 1 + ((1 + u.length : ℕ) : ℤ) = i + (u.length : ℤ) := by push_cast; ring
        rw [h1, hmid, hi, hend]
        rfl
      cases ha : a <;> cases hb : b
      · exact h00 (i - 1) (by omega) (by simpa [ha, hb] using hext)
      · exact h01 (i - 1) (by omega) (by simpa [ha, hb] using hext)
      · exact h10 (i - 1) (by omega) (by simpa [ha, hb] using hext)
      · exact h11 (i - 1) (by omega) (by simpa [ha, hb] using hext)
  -- By minimality of `Lmin`, `Lx = Lmin`, so every factor of `x` occurs infinitely often!
  have hLx_eq_Lmin : Lx = Lmin :=
    hLmin_min.eq_of_le ⟨hLx_isSub, hLx_sub_Lmin.trans hLmin_mem.2⟩ hLx_sub_Lmin
  refine ⟨x, ?_, ?_⟩
  · intro u hu
    have hu_Lx : u ∈ Lx := by rw [hLx_eq_Lmin]; exact hfac_in_Lmin u hu
    rcases hu_Lx 0 with ⟨i₁, _, hi₁⟩
    rcases hu_Lx (i₁.natAbs + 1) with ⟨i₂, hi₂_ge, hi₂⟩
    exact ⟨i₁, i₂, by omega, hi₁, hi₂⟩
  · intro u hu
    have hu_L0 : u ∈ L₀ := hLmin_mem.2 (hfac_in_Lmin u hu)
    rcases hu_L0 0 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩

/-- **Arbitrary-Avoider Dichotomy**: Every infinite binary word `w : ℕ → Bool` avoiding `x x x^R`
either contains arbitrarily high integer powers of some nonempty period `p ≥ 1`, OR contains
every factor of the Rote–Fibonacci word `r`. -/
theorem arbitrary_avoider_dichotomy {w : ℕ → Bool} (hav : AvoidsXXXROne w) :
    (∃ p : ℕ, 1 ≤ p ∧ ∀ k : ℕ, ∃ u : List Bool,
        u.length = k * p ∧ IsFactorOne w u ∧ IsPeriod u p) ∨
    (∀ u : List Bool, IsFactorOne roteFib u → IsFactorOne w u) := by
  rcases exists_recurrentTwo_in_factors w with ⟨x, hrecx, hx_sub⟩
  have havx : AvoidsXXXRTwo x := fun u hu => hav u (hx_sub u hu)
  rcases rote_fib_rigidity_two_sided hrecx havx with ⟨p, hp, hper⟩ | hsame
  · left
    refine ⟨p, hp, ?_⟩
    intro k
    set u := sliceTwo x 0 (k * p)
    refine ⟨u, sliceTwo_length _ _ _, hx_sub u ⟨0, by simp [u]⟩, hp, ?_⟩
    intro i hi
    have hi' : i + p < k * p := by simpa [u] using hi
    rw [sliceTwo_getElem x 0 (k * p) (i + p) hi', sliceTwo_getElem x 0 (k * p) i (by omega)]
    have harg : (0 : ℤ) + ((i + p : ℕ) : ℤ) = (0 + (i : ℤ)) + (p : ℤ) := by push_cast; ring
    rw [harg, hper]
  · right
    intro u hu
    exact hx_sub u ((hsame u).mpr hu)

/-- **Checked Conjecture 46 Corollary (Elementary Form):**
For every infinite binary word `w : ℕ → Bool` avoiding `x x x^R` and every `ε > 0`,
`w` contains a nonempty factor `u` with period `p ≥ 1` and exponent `(u.length : ℝ) / p > 2 + φ - ε`. -/
theorem arbitrary_avoider_critExp_ge_two_add_phi {w : ℕ → Bool} (hav : AvoidsXXXROne w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (u : List Bool) (p : ℕ), u ≠ [] ∧ 1 ≤ p ∧ IsFactorOne w u ∧ IsPeriod u p ∧
      2 + φ - ε < (u.length : ℝ) / (p : ℝ) := by
  rcases arbitrary_avoider_dichotomy hav with ⟨p, hp, hpow⟩ | hsub
  · rcases hpow 4 with ⟨u, hulen, hufac, huper⟩
    have hu_ne : u ≠ [] := by
      intro h; rw [h] at hulen; simp at hulen; omega
    refine ⟨u, p, hu_ne, hp, hufac, huper, ?_⟩
    rw [hulen]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hdiv : ((4 * p : ℕ) : ℝ) / (p : ℝ) = 4 := by
      push_cast; field_simp [ne_of_gt hp_pos]
    rw [hdiv]
    linarith [phi_lt_two]
  · rcases roteFib_has_pow_approaching_two_add_phi ε hε with ⟨u, p, hu_ne, hp, hufac, huper, hexp⟩
    exact ⟨u, p, hu_ne, hp, hsub u hufac, huper, hexp⟩

/-- Extended-real critical exponent of an infinite binary word `w : ℕ → Bool`:
the supremum in `EReal` of `|u| / p` over all nonempty factors `u` of `w` and periods `p ≥ 1`. -/
noncomputable def critExpEReal (w : ℕ → Bool) : EReal :=
  sSup { e : EReal | ∃ (u : List Bool) (p : ℕ), u ≠ [] ∧ 1 ≤ p ∧
    IsFactorOne w u ∧ IsPeriod u p ∧ e = (((u.length : ℝ) / (p : ℝ) : ℝ) : EReal) }

/-- **Checked Conjecture 46 Corollary (`EReal` Form):**
Every infinite binary word `w : ℕ → Bool` avoiding `x x x^R` has critical exponent
`critExpEReal w ≥ 2 + φ`. -/
theorem arbitrary_avoider_critExpEReal_ge_two_add_phi {w : ℕ → Bool} (hav : AvoidsXXXROne w) :
    ((2 + φ : ℝ) : EReal) ≤ critExpEReal w := by
  by_contra hlt
  have hlt' : critExpEReal w < ((2 + φ : ℝ) : EReal) := not_le.mp hlt
  -- Either critExpEReal w = ⊥ or it is a finite real `< 2 + φ`
  cases hc : critExpEReal w with
  | bot =>
    rcases arbitrary_avoider_critExp_ge_two_add_phi hav 1 (by norm_num) with
      ⟨u, p, hu_ne, hp, hufac, huper, _⟩
    have hle : (((u.length : ℝ) / (p : ℝ) : ℝ) : EReal) ≤ critExpEReal w :=
      le_sSup ⟨u, p, hu_ne, hp, hufac, huper, rfl⟩
    rw [hc] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  | top =>
    rw [hc] at hlt'
    exact not_top_lt hlt'
  | coe r =>
    rw [hc] at hlt'
    have hr_lt : r < 2 + φ := EReal.coe_lt_coe_iff.mp hlt'
    rcases arbitrary_avoider_critExp_ge_two_add_phi hav (2 + φ - r) (by linarith) with
      ⟨u, p, hu_ne, hp, hufac, huper, hexp⟩
    have hle : (((u.length : ℝ) / (p : ℝ) : ℝ) : EReal) ≤ critExpEReal w :=
      le_sSup ⟨u, p, hu_ne, hp, hufac, huper, rfl⟩
    rw [hc] at hle
    have hle_real : (u.length : ℝ) / (p : ℝ) ≤ r := EReal.coe_le_coe_iff.mp hle
    linarith

end RoteFibonacciReversal
