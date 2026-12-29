# `RoteFibonacciReversal` — Rote–Fibonacci Reversal Pattern `x x x^R` Rigidity, Conjecture 46 Corollary, and Badkobeh–Ochem `g_rf(b_5)` Factor Equality

**Author:** Tyler B. Hughes

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization (`Solution.lean` and the audited `RoteFibonacciReversal` library contain zero `sorry`, zero `native_decide`, and standard axioms only, while `Challenge.lean` intentionally holds the 6 Palomar Comparator `sorry` placeholders) of:
1. **Factor language of `g_rf(b_5)`** (the equality `Fact(g_rf(b_5)) = Fact(r)` was remarked by Badkobeh & Ochem, *Theoret. Comput. Sci.* 588, 2015, Section 5, and first proved as Theorem 3 of our earlier paper on `b_5`, doi:10.5281/zenodo.24681181; this is a second, direct proof): here the binary projection `g_rf(b_5)` of the 5-letter fixed point `b_5 = f_5^ω(0)` satisfies `g_rf(b_5)[n] = ⌊(n + 1) / φ⌋ mod 2 = (0 · comp(r))[n]` for all `n : ℕ`, which gives `Fact(g_rf(b_5)) = Fact(r)` (where `r` is the Rote–Fibonacci word of Du–Mousavi–Schaeffer–Shallit, arXiv:1406.0670), with exact factor complexity `|Fact_n(r)| = 2n` for all `n ≥ 1`.
2. **Rigidity** (Rote–Fibonacci rigidity for `x x x^R`): every one-sided or two-sided recurrent binary word avoiding nonempty factors of the form `x x x^R` is either strictly periodic or has the **exact same factor language** as the Rote–Fibonacci word `r` (equivalently `g_rf(b_5)`).
3. **Checked Corollary — Du–Mousavi–Schaeffer–Shallit Conjecture 46:** every infinite binary word `w` avoiding `x x x^R` either contains arbitrarily large powers of some fixed period `p ≥ 1` or contains every factor of `r`; in either case its critical exponent satisfies `critExp(w) ≥ 2 + φ = (5 + √5) / 2` (and `((2 + φ : ℝ) : EReal) ≤ critExpEReal w`).

The formalization does not rely on Du–Mousavi–Schaeffer–Shallit Theorem 37 (Walnut): using `τ(S) = 010`, `τ(L) = 01010` and the exact algebraic identity `μ² ∘ τ = τ ∘ Φ`, the level-`i` suitable-pair hierarchy of `r` is proved purely algebraically from first principles.

---

## Module Architecture

| File | Mathematical Content |
|---|---|
| `RoteFibonacciReversal/RoteFibonacciWord.lean` | Golden ratio `φ = (1 + √5) / 2`, irrationality of `φ` and `1 / (2φ)`, prolongable morphism framework, Fibonacci word `fibWord = μ^ω(0)` with unconditional Sturmian/Beatty closed forms, Rote–Fibonacci word `roteFib` (`r[n] = (1 + ⌊(n+2)/φ⌋) mod 2`), Du et al. Corollary 36 (`eqDiff roteFib j = fibWord (j + 1)`) & Theorem 35 Description 0 (alternating runs of lengths `2 - fibWord i`), the factor-language theorem for `g_rf(b_5)` (`f5`, `b5`, `gRf`, `wGrf`, 9-pair 2-factor closure, 9 delay relations in pure `List Bool`, `eqDiff wGrf = fibWord`, `wGrf[n] = ⌊(n+1)/φ⌋ mod 2`, `wGrf (n+1) = !(roteFib n)`), uniform 1D Kronecker density on `ℝ / 2ℤ`, `HasSameFactorsOne wGrf roteFib`, complement closure, uniform recurrence and aperiodicity of `roteFib`, exact factor complexities `|Fact_m(fibWord)| = m + 1` and `|Fact_n(roteFib)| = 2n` (`n ≥ 1`), and unconditional asymptotic powers approaching `2 + φ` in `roteFib`. |
| `RoteFibonacciReversal/SuitablePairsAndLemma4.lean` | Block-type alphabet `SL = {S, L}`, morphisms `Phi` (`S ↦ SL, L ↦ SLL`) and `theta` (`S ↦ Σ, L ↦ Λ`), conjugation word `cWord = SLSL` (`iterMorph Phi 3 u ++ cWord = cWord ++ applyMorph theta u`), Currie–Rampersad `SuitablePair (l, m, p)`, alternating-phase block transducer `H sp ph u`, reversal pattern `ContainsXXXR`, free monoid with two involutions (`SymAtom`), all **37 symbolic certificates** of **Currie–Rampersad Lemma 4** verified in pure kernel via `decide +kernel` (`currie_rampersad_lemma4`), and **Currie–Rampersad Lemma 10** (`nextPair`, `levelPair`, `H_nextPair`, and exponential block-length growth `5 * 2^i ≤ |blk (levelPair i) S|`). |
| `RoteFibonacciReversal/Level0AndPhiParsing.lean` | Two-sided words/slices, recurrence/periodicity/avoidance (`RecurrentOne`, `RecurrentTwo`, `PeriodicTwo`, `AvoidsXXXRTwo`), **Step 0** (`oneSided_to_twoSided` via nested center recursion), two-sided block boundaries `blkStart`, `IsMorphImage`, `IsHImage`, conjugation `Φ³ → θ`, Lemma 10 lifting, forward periodicity lifting, **Step 1** (`level0_structure`: every recurrent `x x x^R`-avoider is either period 2 or an `H`-image at Level 0 of a recurrent `y : ℤ → SL`), and **Step 3** (`phi_parse_of_no_SS_no_LLL` and `three_phi_parsings`: 3-stage `Φ`-parsing proving every recurrent `B_set`-avoider over `{S, L}` is either periodic or a `θ`-image with no `SS`). |
| `RoteFibonacciReversal/MainRigidity.lean` | Algebraic `r`-hierarchy (`phiInf = Φ^ω(S)`, `tau`, `μ² ∘ τ = τ ∘ Φ`, `H_level0_prefix_phiInf_eq_roteFib`, `phiInf_factor_theta`, `roteFib_contains_H_levelPair`, `phiInf_has_non_SS_pair` — **zero Walnut**), **Step 5** (`descent_level`: arbitrary-depth `levelPair i` factorization), **Main Rigidity Theorems** (`rote_fib_rigidity_two_sided`, `rote_fib_rigidity_one_sided`, `rote_fib_rigidity_grf_b5`), Zorn minimal-subshift extraction (`exists_recurrentTwo_in_factors`), arbitrary-avoider dichotomy (`arbitrary_avoider_dichotomy`), and **checked Conjecture 46 corollaries** (`arbitrary_avoider_critExp_ge_two_add_phi`, `arbitrary_avoider_critExpEReal_ge_two_add_phi`). |
| `RoteFibonacciReversal.lean` | Public library root re-exporting all four submodules. |
| `RoteFibonacciReversal/Verify.lean` | Imports `RoteFibonacciReversal` and runs `#print axioms` on `306` explicitly listed declarations. |

---

## English-to-Lean Theorem Mapping Table

| Claim / Theorem | Lean Declaration | Exact Meaning |
|---|---|---|
| Irrationality of `φ` & `1 / (2φ)` | `RoteFibonacciReversal.irrational_phi`, `RoteFibonacciReversal.irrational_inv_two_phi` | `Irrational φ` and `Irrational (1 / (2 * φ))` |
| Unconditional Sturmian / Beatty closed forms for Fibonacci word `f` | `RoteFibonacciReversal.fibWord_one_sub_toNat`, `RoteFibonacciReversal.fibWord_beatty_phi` | `1 - (fibWord j).toNat = ⌊(j+2)/φ⌋ - ⌊(j+1)/φ⌋` and `(fibWord j).toNat = 2 + ⌊(j+1)φ⌋ - ⌊(j+2)φ⌋` |
| Du et al. Cor. 36 & Thm. 35 Desc. 0 for Rote–Fibonacci word `r` | `RoteFibonacciReversal.roteFib_eqDiff_eq_fibWord_succ`, `RoteFibonacciReversal.roteFib_run_description` | `eqDiff roteFib j = fibWord (j + 1)` and run-length concatenation of `2 - (fibWord i).toNat` alternating runs |
| **`g_rf(b_5)` steps 1–3: 2-factors of `b_5` & `E(g_rf(b_5)) = f`** | `RoteFibonacciReversal.b5_valid2`, `RoteFibonacciReversal.eqDiff_wGrf_eq_fibWord` | Every 2-factor of `b5` lies in the 9-pair set, and `eqDiff wGrf j = fibWord j` for all `j : ℕ` |
| **`g_rf(b_5)` steps 4–5: Closed form `g_rf(b_5) = 0 · comp(r)`** | `RoteFibonacciReversal.wGrf_eq_floor_mod2`, `RoteFibonacciReversal.wGrf_succ_eq_not_roteFib` | `wGrf n = decide (⌊(n+1)/φ⌋ % 2 = 1)` and `wGrf (n + 1) = !(roteFib n)` for all `n : ℕ` |
| **`g_rf(b_5)` step 6: Badkobeh–Ochem Sec. 5 factor equality** | `RoteFibonacciReversal.wGrf_hasSameFactors_roteFib` | `HasSameFactorsOne wGrf roteFib` (`Fact(g_rf(b_5)) = Fact(r)`) |
| Complement closure, uniform recurrence, aperiodicity of `r` | `RoteFibonacciReversal.roteFib_factors_closed_comp`, `RoteFibonacciReversal.roteFib_uniformly_recurrent`, `RoteFibonacciReversal.roteFib_not_eventuallyPeriodic` | `IsFactorOne roteFib u ↔ IsFactorOne roteFib (compWord u)`, `UniformlyRecurrentOne roteFib`, `¬ EventuallyPeriodicOne roteFib` |
| Exact factor complexities `m + 1` and `2n` (Du et al. Thm. 43) | `RoteFibonacciReversal.fibWord_factor_complexity`, `RoteFibonacciReversal.roteFib_factor_complexity` | `factorComplexity fibWord m = m + 1` and `1 ≤ n → factorComplexity roteFib n = 2 * n` |
| Unconditional asymptotic `2 + φ` powers in `r` | `RoteFibonacciReversal.roteFib_fib_power`, `RoteFibonacciReversal.roteFib_has_pow_approaching_two_add_phi` | For every `ε > 0`, `roteFib` has a nonempty factor `u` with period `p ≥ 1` and `2 + φ - ε < u.length / p` |
| `c = SLSL` conjugation identity | `RoteFibonacciReversal.iterMorph_Phi_three_conj` | `iterMorph Phi 3 u ++ cWord = cWord ++ applyMorph theta u` |
| **Currie–Rampersad Lemma 4 (all 37 symbolic certificates)** | `RoteFibonacciReversal.lem4Certs_words_eq`, `RoteFibonacciReversal.lem4Certs_all_valid`, `RoteFibonacciReversal.currie_rampersad_lemma4` | For every `SuitablePair sp`, every `b ∈ B_set` (`|B_set| = 37`), and every phase `ph`, `ContainsXXXR (H sp ph b)` |
| **Currie–Rampersad Lemma 10 & exponential block growth** | `RoteFibonacciReversal.nextPair_blk`, `RoteFibonacciReversal.H_nextPair`, `RoteFibonacciReversal.levelPair_blk_S_length_ge` | `H (nextPair sp) ph u = H sp ph (applyMorph theta u)` and `5 * 2^i ≤ (blk (levelPair i) SL.S).length` |
| **Rigidity step 0: One-sided to two-sided recurrent lift** | `RoteFibonacciReversal.oneSided_to_twoSided` | One-sided recurrent `x` lifts to two-sided recurrent `y` with identical factors, preserving `AvoidsXXXR` and reflecting `Periodic` |
| **Rigidity step 1: Level-0 structure theorem** | `RoteFibonacciReversal.level0_structure` | Every recurrent two-sided `x x x^R`-avoider is either periodic or `IsHImage level0Pair x y` for recurrent `y` |
| **Rigidity step 3: Three-stage `Φ`-parsing to `θ`** | `RoteFibonacciReversal.phi_parse_of_no_SS_no_LLL`, `RoteFibonacciReversal.three_phi_parsings` | Every recurrent two-sided `B_set`-avoider `y` is either periodic or has no `SS` and `IsMorphImage theta y y₃` for recurrent `y₃` |
| **Algebraic `r`-hierarchy (eliminating Walnut / Thm. 37)** | `RoteFibonacciReversal.fibMorph2_tau_eq_tau_Phi`, `RoteFibonacciReversal.H_level0_prefix_phiInf_eq_roteFib`, `RoteFibonacciReversal.roteFib_contains_H_levelPair` | `μ² ∘ τ = τ ∘ Φ`, `H level0Pair false (prefixOf phiInf n)` is a prefix of `roteFib`, and every `H (levelPair i) ph u` (`u ∈ Fact(phiInf)`) occurs in `roteFib` |
| **Rigidity step 5: Arbitrary-depth descent** | `RoteFibonacciReversal.descent_level` | Every recurrent aperiodic `x x x^R`-avoider admits an `H (levelPair i)`-preimage with no `SS` at every level `i : ℕ` |
| **Main rigidity theorems (two-sided, one-sided, and `g_rf(b_5)`)** | `RoteFibonacciReversal.rote_fib_rigidity_two_sided`, `RoteFibonacciReversal.rote_fib_rigidity_one_sided`, `RoteFibonacciReversal.rote_fib_rigidity_grf_b5` | Every recurrent binary `x x x^R`-avoider is either periodic or has the exact same factor set as `roteFib` (and `wGrf`) |
| Minimal subshift extraction & arbitrary-avoider dichotomy | `RoteFibonacciReversal.exists_recurrentTwo_in_factors`, `RoteFibonacciReversal.arbitrary_avoider_dichotomy` | Every one-sided binary `x x x^R`-avoider either contains arbitrarily large powers of a fixed period `p ≥ 1` or contains every factor of `roteFib` |
| **Checked Corollary: Du–Mousavi–Schaeffer–Shallit Conjecture 46** | `RoteFibonacciReversal.arbitrary_avoider_critExp_ge_two_add_phi`, `RoteFibonacciReversal.arbitrary_avoider_critExpEReal_ge_two_add_phi` | Every one-sided binary `x x x^R`-avoider `w` has factors of exponent arbitrarily close to (or exceeding) `2 + φ`, and `((2 + φ : ℝ) : EReal) ≤ critExpEReal w` |

---

## Trust Boundary & Verification Receipt

- **No external hypotheses:** Every theorem takes **zero** unproved computational certificates or external hypotheses (in particular, **zero** dependence on Walnut or Du–Mousavi–Schaeffer–Shallit Theorem 37). All mathematical objects (`φ`, `fibWord`, `roteFib`, `b5`, `wGrf`, `SuitablePair`, `H`, `ContainsXXXR`, `B_set`, `RecurrentOne`/`Two`, `IsPeriod`, `critExpEReal`) are defined directly from first principles over Mathlib.
- **Pure Kernel Only (`allow_native_decide: false`):** All 37 symbolic certificates of Currie–Rampersad Lemma 4 (`lem4Certs_words_eq`, `lem4Certs_all_valid`) are checked in Lean's pure kernel via `decide +kernel`.
- **Standard 3 Axioms Only:** Each of the `306` explicitly listed declarations in `RoteFibonacciReversal/Verify.lean` depends at most on `[propext, Classical.choice, Quot.sound]`.
- **Zero Shortcuts & Zero Warnings:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `opaque`, zero `unsafe`, zero `implemented_by`, zero `@[extern]`, zero `partial`, zero `native_decide`, zero `set_option`, and `0` compiler warnings under `autoImplicit = false` and `relaxedAutoImplicit = false`.
- **Verification Receipt (`lean/RoteFibonacciReversal/receipt.json`):**
  - Produced by the axiom audit of `RoteFibonacciReversal/Verify.lean`
  - Status: `PASS` (`Verify.lean` axiom-audits `306` theorems and lemmas from the `4` proof modules `RoteFibonacciWord.lean`, `SuitablePairsAndLemma4.lean`, `Level0AndPhiParsing.lean`, and `MainRigidity.lean`, `allow_native_decide: false`; the receipt hashes all `7` target Lean source files, adding the library root `RoteFibonacciReversal.lean`, `Sanity.lean`, and `Verify.lean`)
  - `axioms_stdout_sha256`: `f4f72f2d86c07d476864e791f01bf782a0612a26d2d1079e20029fd2492fa276`
  - Source `receipt.json` SHA-256 (internal build record): `c4635b645c216491ea66c369ac1d6a6ea7446bb668da7f65337bcfa5ebd03d02`; sanitized reader-copy `receipt.json` SHA-256: `01161d6ba4f25c1633a2af4015c96ba8c73ba445a79923ed5f1ca7804638c9a2` (as recorded in `READER_CHECKSUMS.json`)

---

## Scope

1. **Conjecture 46 & Conjecture 47 framing:** Du–Mousavi–Schaeffer–Shallit (arXiv:1406.0670) **Conjecture 46** is framed honestly as a **checked corollary** of the rigidity theorems (together with the unconditional lower bound `critExp(r) ≥ 2 + φ` proved in `RoteFibonacciWord.lean`). The first assertion of **Conjecture 47** (which restricts to *least* periods) is **not** claimed as proved here.
