# Factor-Language Rigidity of the Rote–Fibonacci Word Under Avoidance of $x x x^R$

Lean 4 (`v4.35.0`) + Mathlib formalization of the main results of the companion preprint. 6 of 6 main results are proved in Lean, and 6 of 6 abstract claims are proved in Lean; the preprint also states an open conjecture on periodic avoiders, which is not formalized. The package exposes **6** compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`, and `RoteFibonacciReversal/Verify.lean` axiom-audits **306** explicitly listed declarations (`Solution.lean` and the audited library contain `0 sorry`, `0 native_decide`, and standard axioms `propext`, `Classical.choice`, and `Quot.sound` only, while `Challenge.lean` holds the 6 intentional Palomar Comparator `sorry` placeholders). Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

- **Companion result page and preprint:** https://mathdiscoveries.org/results/rote-fibonacci-pattern-with-reversal
- **Author:** Tyler B. Hughes. AI systems generated and checked this work.
- **Review status:** Unrefereed. No human mathematician has yet refereed the proof.

## Compared theorems (`Challenge.lean` / `Solution.lean`)

1. **One-sided rigidity** (`rote_fib_rigidity_one_sided`): a recurrent word `x : ℕ → Bool` avoiding $x x x^R$ for every nonempty $x$ is periodic or has exactly the finite factors of the Rote–Fibonacci word `roteFib`.
2. **Two-sided rigidity** (`rote_fib_rigidity_two_sided`): the same dichotomy for recurrent words `x : ℤ → Bool`.
3. **Critical exponent at least $2 + \varphi$** (`arbitrary_avoider_critExpEReal_ge_two_add_phi`): every infinite binary avoider, recurrent or not, has `((2 + φ : ℝ) : EReal) ≤ critExpEReal w`. This is the lower bound conjectured by Du, Mousavi, Schaeffer, and Shallit.
4. **Factor language of $g_{\mathrm{rf}}(b_5)$** (`wGrf_hasSameFactors_roteFib`): the Badkobeh–Ochem projection has the same finite factors as the Rote–Fibonacci word.
5. **Rigidity relative to $g_{\mathrm{rf}}(b_5)$** (`rote_fib_rigidity_grf_b5`): a recurrent one-sided avoider is periodic or has exactly the factors of `wGrf`.
6. **Currie–Rampersad Lemma 4** (`currie_rampersad_lemma4`): for every suitable pair, every forbidden block word `b ∈ B_set`, and either phase, the block image `H sp ph b` contains $y y y^R$ for some nonempty $y$.

`Challenge.lean` restates, verbatim and in the same namespace, every definition these statements use. `Solution.lean` imports the library `RoteFibonacciReversal`, which proves them.

## Building and verifying locally

```sh
lake build RoteFibonacciReversal Challenge Solution
lake env lean RoteFibonacciReversal/Verify.lean
```

## Prior work

- **C. F. Du, H. Mousavi, L. Schaeffer, and J. Shallit**, *Decision Algorithms for Fibonacci-Automatic Words, with Applications to Pattern Avoidance* (arXiv:1406.0670v4): the Rote–Fibonacci word and Conjecture 46, the $2 + \varphi$ lower bound.
- **G. Badkobeh and P. Ochem**, *Characterization of some binary words with few squares*, Theoretical Computer Science 588 (2015), 73–80: the fixed point $b_5$ and the projection $g_{\mathrm{rf}}$.
- **J. D. Currie and N. Rampersad**, *Growth rate of binary words avoiding $xxx^R$*, Theoretical Computer Science 609 (2016), 456–468: suitable pairs and Lemma 4.
- **C. F. Du, H. Mousavi, E. Rowland, L. Schaeffer, and J. Shallit**, *Decision algorithms for Fibonacci-automatic words, II: Related sequences and avoidability*, Theoretical Computer Science 657 (2017), 146–162.
- **G. Rote**, *Sequences with subword complexity 2n*, Journal of Number Theory 46 (1994), 196–213.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
