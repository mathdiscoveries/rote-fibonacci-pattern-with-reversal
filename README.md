# Factor-Language Rigidity of the Rote–Fibonacci Word Under Avoidance of $x x x^R$

Lean 4 (`v4.35.0`) + Mathlib formalization of the main results of the companion preprint. 6 of 6 main results are proved in Lean, and 6 of 6 abstract claims are proved in Lean; the preprint also states Conjecture 7 on periodic avoiders, which is not formalized (a Zenodo preprint by Z. He of 2026-12-10, record 25027632, removed by Zenodo on 2026-12-18, claimed a proof of Conjecture 7; it is unrefereed and not machine-checked, and nothing here relies on it). The package exposes **6** compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`, and `RoteFibonacciReversal/Verify.lean` axiom-audits **306** explicitly listed library theorems and lemmas (`Solution.lean` and the audited library contain `0 sorry`, `0 native_decide`, and standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, while `Challenge.lean` holds the 6 intentional Palomar Comparator `sorry` placeholders). Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

- **Companion result page and preprint:** https://mathdiscoveries.org/results/rote-fibonacci-pattern-with-reversal
- **Author:** Tyler B. Hughes. AI systems generated and checked this work.
- **Review status:** Unrefereed. No human mathematician has yet refereed the proof.

## Compared theorems (`Challenge.lean` / `Solution.lean`)

1. **One-sided rigidity** (`rote_fib_rigidity_one_sided`): a recurrent word `x : ℕ → Bool` avoiding $x x x^R$ for every nonempty $x$ is periodic or has exactly the finite factors of the Rote–Fibonacci word `roteFib`.
2. **Two-sided rigidity** (`rote_fib_rigidity_two_sided`): the same dichotomy for recurrent words `x : ℤ → Bool`.
3. **Critical exponent at least $2 + \varphi$** (`arbitrary_avoider_critExpEReal_ge_two_add_phi`): every infinite binary avoider, recurrent or not, has `((2 + φ : ℝ) : EReal) ≤ critExpEReal w`. This is the lower bound conjectured by Du, Mousavi, Schaeffer, and Shallit.
4. **Factor language of $g_{\mathrm{rf}}(b_5)$** (`wGrf_hasSameFactors_roteFib`): the Badkobeh–Ochem projection has the same finite factors as the Rote–Fibonacci word. Our earlier paper on $b_5$ already proved this (its Theorem 3); this package gives a second, direct proof.
5. **Rigidity relative to $g_{\mathrm{rf}}(b_5)$** (`rote_fib_rigidity_grf_b5`): a recurrent one-sided avoider is periodic or has exactly the factors of `wGrf`.
6. **Currie–Rampersad Lemma 4** (`currie_rampersad_lemma4`): for every suitable pair, every forbidden block word `b ∈ B_set`, and either phase, the block image `H sp ph b` contains $y y y^R$ for some nonempty $y$.

`Challenge.lean` restates every definition these statements use, verbatim as in `Solution.lean` and in the same namespace. `Solution.lean` imports the library `RoteFibonacciReversal`, which proves the statements for its own definitions, and proves the two forms equivalent where they differ.

## Building and verifying locally

```sh
lake build RoteFibonacciReversal Challenge Solution
lake env lean RoteFibonacciReversal/Verify.lean
lake env lean RoteFibonacciReversal/Sanity.lean
```

`lake build RoteFibonacciReversal Challenge Solution` builds the proved library together with the `Challenge` and `Solution` targets. `lake env lean RoteFibonacciReversal/Verify.lean` reproduces the 306-declaration `#print axioms` transcript (`RoteFibonacciReversal/axioms.out`), and `lake env lean RoteFibonacciReversal/Sanity.lean` (which imports `Challenge`) replays the 68 local sanity declarations (`5` hypothesis-satisfiability witnesses for the 5 quantified compared theorems, `1` helper lemma, and `62` positive/negative definition tests across all 31 specification definitions; the hypothesis-free compared theorem `wGrf_hasSameFactors_roteFib` is marked `witness_coverage: inapplicable` in the receipt and fidelity manifest). Independent `Challenge`/`Solution` comparison against `comparator.json` takes place in the Palomar submission pipeline (`lakefile.toml` does not bundle the external Palomar `comparator` tool, and no completed external Comparator run is shipped in this archive).

## Prior work

- **C. F. Du, H. Mousavi, L. Schaeffer, and J. Shallit**, *Decision Algorithms for Fibonacci-Automatic Words, with Applications to Pattern Avoidance* (arXiv:1406.0670v4): the Rote–Fibonacci word and Conjecture 46, the $2 + \varphi$ lower bound.
- **G. Badkobeh and P. Ochem**, *Characterization of some binary words with few squares*, Theoretical Computer Science 588 (2015), 73–80 (doi:10.1016/j.tcs.2015.03.044): the fixed point $b_5$ and the projection $g_{\mathrm{rf}}$.
- **Our earlier paper on $b_5$**, *Badkobeh–Ochem's Word b5: Interval-Exchange Coding, Complexity 4n+1, Rote–Fibonacci, and Critical Exponent*, preprint (2026, doi:10.5281/zenodo.24681181), current edition at https://mathdiscoveries.org/results/badkobeh-ochem-word-b5: its Theorem 3 is the factor equality that compared theorem 4 proves again here by a direct argument.
- **G. Badkobeh and P. Ochem**, *More characterizations of morphic words*, Theoretical Computer Science 1072 (2026), 115875 (doi:10.1016/j.tcs.2026.115875, arXiv:2312.10757): characterizations of two other images of $b_5$.
- **J. D. Currie and N. Rampersad**, *Growth rate of binary words avoiding $xxx^R$*, Theoretical Computer Science 609 (2016), 456–468 (arXiv:1502.07014, doi:10.1016/j.tcs.2015.11.004): suitable pairs and Lemma 4.
- **C. F. Du, H. Mousavi, E. Rowland, L. Schaeffer, and J. Shallit**, *Decision algorithms for Fibonacci-automatic words, II: Related sequences and avoidability*, Theoretical Computer Science 657 (2017), 146–162 (doi:10.1016/j.tcs.2016.10.005): the journal form of the construction and of the lower-bound conjecture.
- **G. Rote**, *Sequences with subword complexity 2n*, Journal of Number Theory 46 (1994), 196–213 (doi:10.1006/jnth.1994.1012): the difference characterization of complement-symmetric words of complexity $2n$.
- **R. Mercaş**, *On the aperiodic avoidability of binary patterns with variables and reversals*, Theoretical Computer Science 682 (2017), 180–189 (arXiv:1508.04571, doi:10.1016/j.tcs.2016.12.022): which binary patterns with reversal are avoided by aperiodic words.
- **N. Ollinger and J. Shallit**, *The Repetition Threshold for Rote Sequences* (arXiv:2406.17867, 2024): the least critical exponent over all binary words of complexity $2n$ is $5/2$.
- **Z. He**, *Primitive periodic reversal avoiders and the exact Rote–Fibonacci prefix return*, Zenodo preprint of 2026-12-10 (record 25027632): claimed a proof of Conjecture 7 on periodic avoiders of $x x x^R$. Zenodo removed the record on 2026-12-18. We had read it before then and found no gap in its argument for the direction that Conjecture 7 states; the proof is unrefereed and not machine-checked, and nothing here relies on it.
- **J. D. Currie and P. Lafrance**, *"Avoidability index for binary patterns with reversal"* (`https://arxiv.org/abs/1508.02101`, 2015) — a neighbouring result: the avoidability index of every binary pattern with reversal, not the words that avoid x x x^R.
- **J. D. Currie and N. Rampersad**, *"Binary words avoiding xx^Rx and strongly unimodal sequences"* (`https://arxiv.org/abs/1508.02964`, 2015) — a neighbouring result: growth of the number of binary words avoiding a different pattern, x x^R x.
- **L. Fleischer and J. Shallit**, *"Words Avoiding Reversed Factors, Revisited"* (`https://arxiv.org/abs/1911.11704`, 2019) — a neighbouring result: infinite words whose long factors never occur reversed, a different reversal condition.
- **L. Dvořáková, K. Medková and E. Pelantová**, *"Complementary symmetric Rote sequences: the critical exponent and the recurrence function"* (`https://arxiv.org/abs/2003.06916`, doi:10.23638/DMTCS-22-1-20, 2020) — a neighbouring result: the critical exponent and recurrence function of complementary symmetric Rote sequences, without reversal-pattern avoidance.
- **A. Domenech and P. Ochem**, *"Doubled patterns with reversal and square-free doubled patterns"* (`https://arxiv.org/abs/2105.04673`, 2021) — a neighbouring result: doubled patterns with reversal are 3-avoidable; an avoidability index, not the binary avoiders of x x x^R.
- **J. Currie and N. Rampersad**, *"Low complexity binary words avoiding (5/2)^+-powers"* (`https://arxiv.org/abs/2506.19050`, doi:10.46298/dmtcs.15939, 2025) — a neighbouring result: a structure theorem for Rote words avoiding (5/2)^+-powers, not x x x^R.
- **A. Blažek, L. Dvořáková and E. Pelantová**, *"Generalized reflection complexity"* (`https://arxiv.org/abs/2610.14637`, 2026) — a neighbouring result: reflection complexity of complementary symmetric Rote sequences, without pattern avoidance.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
