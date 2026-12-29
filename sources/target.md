# Factor-language rigidity of the Rote–Fibonacci word under avoidance of $x x x^R$

## Definitions

- **Words.** All words are over $\{0,1\}$ unless another alphabet is named. $w^R$ is the
  reversal of a finite word $w$ and $\overline{w}$ its letterwise complement. An infinite word
  is one-sided, $x:\mathbb{N}\to\{0,1\}$ with $0\in\mathbb{N}$, or two-sided,
  $x:\mathbb{Z}\to\{0,1\}$. $\mathrm{Fact}(x)$ is the set of finite words that occur in $x$ as
  blocks of consecutive letters.
- **Avoidance.** A finite word contains $x x x^R$ if it equals $u\,x\,x\,x^R\,v$ for finite
  words $u,x,v$ with $x$ nonempty. An infinite word avoids $x x x^R$ if no word in its factor
  set contains $x x x^R$.
- **Recurrence and periodicity.** An infinite word is recurrent if each of its finite factors
  occurs at two or more different positions. It is periodic if some integer $p\ge1$ satisfies
  $x(n+p)=x(n)$ for every index $n$. For a one-sided word this is strict periodicity, from
  index $0$ on.
- **Critical exponent.** An integer $p\ge1$ is a period of a finite word $u$ if
  $u[i+p]=u[i]$ whenever $i+p<|u|$. For a one-sided word $w$, $\mathrm{ce}(w)$ is the supremum
  in the extended reals of $|u|/p$ over all nonempty $u\in\mathrm{Fact}(w)$ and all periods
  $p$ of $u$.
- **Rote–Fibonacci word.** Put $\varphi=(1+\sqrt5)/2$. The word $r$ is given by
  $r[n]=(1+\lfloor(n+2)/\varphi\rfloor)\bmod 2$ for $n\ge0$.
- **Badkobeh–Ochem words.** $b_5$ is the fixed point beginning with $0$ of
  $f_5:0\mapsto01,\ 1\mapsto23,\ 2\mapsto4,\ 3\mapsto21,\ 4\mapsto0$. The word
  $g_{\mathrm{rf}}(b_5)$ is its image under
  $g_{\mathrm{rf}}:0\mapsto01,\ 1\mapsto10,\ 2\mapsto\varepsilon,\ 3\mapsto11,\ 4\mapsto00$.
- **Suitable pairs** (Currie and Rampersad). A suitable pair is a triple $(l,m,p)$ of nonempty
  binary words with $lm=m^Rl^R$ and $l\,l^R=l\,m\,\overline{m^R}\,p$. Its blocks are
  $\mathrm{blk}(S)=lm$ and $\mathrm{blk}(L)=l\,l^R$. For a phase $\mathrm{ph}\in\{0,1\}$ and a
  word $u=u_0\cdots u_{k-1}$ over $\{S,L\}$, the word $H((l,m,p),\mathrm{ph},u)$ is the
  concatenation, for $j=0,\ldots,k-1$ in order, of $\mathrm{blk}(u_j)$ if $\mathrm{ph}+j$ is
  even and of $\overline{\mathrm{blk}(u_j)}$ if $\mathrm{ph}+j$ is odd.
- **The set $B$** (Currie and Rampersad). Let $\Phi:S\mapsto SL,\ L\mapsto SLL$. Then $B$ is
  the set of 37 words over $\{S,L\}$ in the nine families
  $F_1=\{S,L\}SSSL\{L,SS,SL\}$, $F_2=LSSL\{L,SS,SL\}$, $F_3=\{S,L\}LLLLL\{S,L\}$,
  $F_4=\{S,L\}LSLLL\{S,L\}$, $F_5=\Phi(\{S,L\}SS\{S,L\})$,
  $F_6=\Phi(\{S,L\}LLLSL\{L,SS,SL\})$, $F_7=\Phi^2(LLL\{S,L\})$,
  $F_8=\Phi^2(\{S,L\}LSS\{S,L\})$ and $F_9=\Phi^2(\{S,L\}SSSSS\{S,L\})$.

## Statements

1. **One-sided rigidity.** Let $w:\mathbb{N}\to\{0,1\}$ be recurrent and avoid $x x x^R$. Then
   $w$ is strictly periodic or $\mathrm{Fact}(w)=\mathrm{Fact}(r)$.
2. **Two-sided rigidity.** Let $w:\mathbb{Z}\to\{0,1\}$ be recurrent and avoid $x x x^R$. Then
   $w$ is periodic or $\mathrm{Fact}(w)=\mathrm{Fact}(r)$.
3. **Critical exponent.** Every $w:\mathbb{N}\to\{0,1\}$ that avoids $x x x^R$, recurrent or
   not, satisfies $\mathrm{ce}(w)\ge2+\varphi=(5+\sqrt5)/2$ in the extended reals. This is the
   lower bound of Conjecture 46 of Du, Mousavi, Schaeffer and Shallit (arXiv:1406.0670).
4. **Factor equality.** $\mathrm{Fact}(g_{\mathrm{rf}}(b_5))=\mathrm{Fact}(r)$. This was first
   proved as Theorem 3 of our earlier paper on $b_5$ (doi:10.5281/zenodo.24681181). The proof
   here is a second, direct one.
5. **Rigidity relative to $g_{\mathrm{rf}}(b_5)$.** Let $w:\mathbb{N}\to\{0,1\}$ be recurrent
   and avoid $x x x^R$. Then $w$ is strictly periodic or
   $\mathrm{Fact}(w)=\mathrm{Fact}(g_{\mathrm{rf}}(b_5))$.
6. **Currie–Rampersad Lemma 4 for every suitable pair.** For every suitable pair $(l,m,p)$,
   every $b\in B$ and every phase $\mathrm{ph}\in\{0,1\}$, the word
   $H((l,m,p),\mathrm{ph},b)$ contains $x x x^R$ for some nonempty $x$.

Statements 1, 2 and 5 do not say which periodic words avoid $x x x^R$.
