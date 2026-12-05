# The chromatic number of triangle-free graphs: $\chi \le (2\sqrt{2/e}+o(1))\sqrt{n/\log n}$, and $h_3(k) \ge (e/4-o(1))\,k^2\log k$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24863569.svg)](https://doi.org/10.5281/zenodo.24863569)

Verified with Lean 4 / Mathlib. The proof is in the single file `TriangleFreeChromatic.lean` in this folder.

## 1. Statement

Throughout, $\log$ is the natural logarithm,
$$q(n)=\sqrt{n/\log n},\qquad d(n)=\sqrt{n\log n}\qquad (q(n)\,d(n)=n),$$
and $f(n)$ is the largest chromatic number of a triangle-free graph on $n$ vertices (the function of Erdős Problem #1104).

**Theorem 3.** For every $\gamma>0$ there is $N_1$ such that every triangle-free graph on $N\ge N_1$ vertices has a proper colouring with at most
$$\Bigl(2\sqrt{2/e}+\gamma\Bigr)\sqrt{N/\log N}$$
colours. Equivalently, $f(n)\le (\kappa+o(1))\,q(n)$ with $\kappa=2\sqrt{2/e}=1.71552\ldots$

There is no further hypothesis on the graph. No degree, codegree or 4-cycle condition is needed.

**Corollary (Erdős Problem #1013).** Let $h_3(k)$ be the least $n$ such that some triangle-free graph on $n$ vertices has chromatic number $k$. Then for every $\varepsilon>0$ and all sufficiently large $k$,
$$h_3(k)\ \ge\ \Bigl(\frac{e}{4}-\varepsilon\Bigr)k^2\log k,\qquad \frac e4=0.67957\ldots$$

In Lean, these are `Erdos1104Upper.thm3_chi_bound` and `OMA.Erdos1013Opus.h3_lower_e4`. The second is stated exactly like `Erdos1013.erdos_1013.variants.lower` in formal-conjectures, with $1/2$ replaced by $e/4$:
```lean
theorem h3_lower_e4 : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (Real.exp 1 / 4 - ε) * k ^ 2 * Real.log k ≤ (Erdos1013.h3 k : ℝ)

theorem thm3_chi_bound (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N)
```
Here `Erdos1013.h3` is the definition from formal-conjectures: the `sInf` of the set of $n$ for which a triangle-free `SimpleGraph (Fin n)` with `chromaticNumber = k` exists.

This does **not** determine the asymptotics of $h_3(k)$, which is what Problem #1013(i) asks for. It narrows the known range.

## 2. Comparison with the known bounds

| quantity | lower bound | upper bound |
|---|---|---|
| $f(n)/q(n)$ | $1-o(1)$ (Hefty–Horn–King–Pfender) | $2+o(1)$ (Davies–Illingworth) $\to$ **$2\sqrt{2/e}+o(1)=1.7155\ldots$** |
| $h_3(k)/(k^2\log k)$ | $\tfrac12-o(1)$ (Davies–Illingworth) $\to$ **$\tfrac e4-o(1)=0.6796\ldots$** | $2+o(1)$ (Hefty–Horn–King–Pfender) |

* **Davies–Illingworth (2022)** proved $f(n)\le(2+o(1))q(n)$. Their argument is an induction. If some vertex has degree above $d(n)$, its neighbourhood is an independent set (the graph is triangle-free), so it gets one colour and is deleted. Otherwise $\Delta\le d(n)$, and Molloy's theorem $\chi\le(1+o(1))\Delta/\log\Delta$ gives $(1+o(1))\,d(n)/\tfrac12\log n=2q(n)$ colours. Both branches cost the constant 2 exactly when $\Delta\approx d(n)$. Inverting $k\le f(h_3(k))$ gives $h_3(k)\ge(\frac12-o(1))k^2\log k$, which is `erdos_1013.variants.lower` in formal-conjectures.
* **Hefty–Horn–King–Pfender (2025)** proved $R(3,k)\ge(\frac12+o(1))k^2/\log k$. Their triangle-free graphs have $\alpha\le(1+o(1))d(n)$, so $\chi\ge n/\alpha\ge(1-o(1))q(n)$. With vertex-critical subgraphs this gives $h_3(k)\le(2+o(1))k^2\log k$. (The formal-conjectures docstring notes that the problem page states $1+o(1)$ here, while the recorded bounds give $2+o(1)$.)
* If $f(n)\sim K\,q(n)$, then $h_3(k)\sim(2/K^2)\,k^2\log k$. Before this work $K\in[1,2]$, a factor 4 for $h_3$. Now $K\in[1,\,2\sqrt{2/e}]$, and $h_3(k)/(k^2\log k)$ lies asymptotically in $[e/4,\,2]$, a factor $8/e\approx2.94$.
* For comparison, Martinsson and Steiner proved $\chi_f\le(\sqrt2+o(1))q(n)$ for the *fractional* chromatic number of triangle-free graphs. Theorem 3 is about $\chi$ itself.

As far as we know (literature search up to December 2026), no bound on $\chi$ better than Davies–Illingworth's constant 2 had been published for general triangle-free graphs.

## 3. The corollary: $e/4$ versus $1/2$

Let $n=h_3(k)$. Triangle-free graphs of every chromatic number exist (Mycielski), so $h_3(k)$ is attained and $k\le f(n)$. Theorem 3 gives $k\le(\kappa+\delta)\sqrt{n/\log n}$, so $k^2\log n\le(\kappa+\delta)^2n$. In particular $n\ge c\,k^2$, so $\log n\ge 2\log k-O(1)$, and
$$h_3(k)=n\ \ge\ \Bigl(\frac{2}{\kappa^2}-\varepsilon\Bigr)k^2\log k=\Bigl(\frac e4-\varepsilon\Bigr)k^2\log k,\qquad\text{since }\frac{2}{\kappa^2}=\frac{2}{8/e}=\frac e4 .$$
The same inversion with Davies–Illingworth's constant 2 gives $2/4=1/2$. The Lean file also derives the upstream statement `erdos_1013.variants.lower` (constant $1/2$) from the new one, as a check that the two statements have the same form.

## 4. Proof outline

Write $a=\sqrt{e/2}=1.1658\ldots$, so that $\kappa=2/a$ and $1/a=2a/e=\sqrt{2/e}$. Let $c(x,y)=|N(x)\cap N(y)|$ be the codegree. Two results are used as black boxes:

* **Molloy's theorem**: triangle-free graphs of maximum degree $\Delta$ have $\chi\le(1+o(1))\Delta/\log\Delta$.
* **Davies–Illingworth**: $f(n)=O(q(n))$. It is only applied to small exceptional vertex sets.

Both are proved in full in the Lean file.

### 4.1 Reduction to maximum degree $\le a\,d(N)$ (Davies–Illingworth phase)

While the current graph on $n_i$ vertices has a vertex of degree $>a\,d(n_i)$, colour its neighbourhood with a new colour and delete it. Since $q'(m)\approx 1/(2d(m))$, each step lowers $q(n_i)$ by at least $(a/2)(1-o(1))$. So this phase costs at most $(2/a+o(1))\bigl(q(n)-q(n')\bigr)=(\kappa+o(1))\bigl(q(n)-q(n')\bigr)$ colours. Once fewer than $\rho n$ vertices remain, they are coloured by Davies–Illingworth with $O(\sqrt\rho)\,q(n)$ colours. It therefore suffices to prove the **terminal statement**: a triangle-free $H$ on $N$ vertices with $\Delta(H)\le a\,d(N)$ has $\chi(H)\le(\kappa+o(1))\,q(N)$. Formally, this is a strong induction on $n$ with the potential $(\kappa+\gamma/4)\,q(n)+B_0$ and the mean value theorem.

### 4.2 Lemma C (minimax covering)

**Lemma C.** Let $G$ be any graph on $N$ vertices with all degrees $\le\Delta$, and let $t\ge1$ with $(t+1)\Delta\le N$. Then there is **one** probability vector $p$ on $V$ such that **for every** vertex $v$
$$\sum_{w\in N(v)}\bigl(1-p(N(w))\bigr)^t\ \le\ \Delta\,(1-\Delta/N)^t .$$

Interpretation: draw $t$ centres $u_1,\dots,u_t$ independently from $p$. Colour class $i$ is $N(u_i)\setminus(N(u_1)\cup\dots\cup N(u_{i-1}))$, an independent set because $G$ is triangle-free. Let $D_v$ be the number of neighbours of $v$ not covered by $U=\bigcup_i N(u_i)$. Then $\mathbb E D_v$ is at most its value for a $\Delta$-regular graph with uniform centres, **simultaneously for all $v$**. So irregular degrees are no obstruction.

*Proof.* $F(p,\sigma)=\sum_v\sigma_v\sum_{w\sim v}(1-p(N(w)))^t$ is convex in $p$ and linear in $\sigma$, both ranging over the simplex. By Sion's minimax theorem, $\min_p\max_v=\max_\sigma\min_p F\le\max_\sigma F(\sigma,\sigma)$. Double counting gives $F(\sigma,\sigma)=\sum_x h(\sigma(N(x)))$ with $h(y)=y(1-y)^t$, and $\sum_x\sigma(N(x))=\sum_v\sigma_v\deg v\le\Delta$. The tangent line of $h$ at a point $\le1/(t+1)$ lies above $h$ on $[0,1]$. Hence $\sum_xh(\cdot)\le N\,h(W/N)\le\Delta(1-\Delta/N)^t$. $\square$

### 4.3 Where $2\sqrt{2/e}$ comes from

Take $\Delta=a\,d(N)$ and $t\approx q(N)/a$ centres. Lemma C gives $\mathbb E D_v\le a\,d\,e^{-ta/q}\approx (a/e)\,d$. If the residual degrees were really $\le(a/e+o(1))d$, Molloy would colour the uncovered vertices with $(1+o(1))\,(a/e)d/\tfrac12\log N=(2a/e)\,q$ colours. The total would be
$$\frac1a\,q+\frac{2a}{e}\,q=2\sqrt{2/e}\;q .$$
In general, with $t=s\,q$ centres against degree $y\,d$, the cost is $(s+2y\,e^{-sy})\,q$. For fixed $s$ the worst degree is $y=1/s$, giving $s+2/(es)$, which is minimised at $s=\sqrt{2/e}$ with value $2\sqrt{2/e}$. The worst degree $1/s=\sqrt{e/2}=a$ is exactly the threshold of §4.1, where deleting a neighbourhood costs colours at rate $2/a=\kappa$. The two phases balance at $\kappa$. Within this method ("neighbourhood colour classes, then Molloy"), $\kappa$ is the value of this game: near-regular graphs of degree $a\,d(N)$ are where it is tight.

### 4.4 Concentration, and why it fails for "lumpy" graphs

For $w,w'\in N(v)$ the covariance of the events "$w$ uncovered" and "$w'$ uncovered" is at most $t\,p(N(w)\cap N(w'))$. Hence
$$\sum_v\operatorname{Var}D_v\ \le\ t\sum_x p_x\,P_2(x),\qquad P_2(x)=\sum_v c(x,v)^2 .$$
If the graph has $o(N d^3)$ four-cycles, this is $o(Nd^2)$. Chebyshev then gives $D_v\le(a/e+o(1))d$ for all but $o(N)$ vertices, which proves the bound for such graphs (Theorem 2 in the file, `c4_chi_bound` / `codeg_chi_bound`). In general concentration fails. A vertex $x$ may have $\Theta(d)$ near-twins $y$ with $c(x,y)=\Theta(d)$ (blow-ups of small graphs, for example), and then whole chunks $N(x)\cap N(y)$ of a neighbourhood are covered or not covered together. The rest of the proof deals with these lumps. It splits the residual graph into a bounded number of parts so that, in each part, every lump is cut off from the vertex it threatens. Molloy is then applied in each part. This loses nothing, because Molloy's bound is additive over parts: $\sum_j\Delta_j/\log\Delta_j\approx(\sum_j\Delta_j)/\log d$ when the number of parts is fixed.

### 4.5 MinHash neighbour-pivot blocks

The partition is built in $r$ rounds. In round $i$, take a uniformly random ordering $\rho_i$ of $V$. Every vertex $u$ chooses as its **pivot** $\mathrm{piv}_i(u)$ the $\rho_i$-first vertex of its neighbourhood $N(u)$ (MinHash, as in Broder's min-wise hashing). The **blocks** $B_i(z)=\mathrm{piv}_i^{-1}(z)\subseteq N(z)$ get independent uniform labels $L_i(z)\in[k]$. The part of $u$ is $\pi(u)=(L_i(\mathrm{piv}_i(u)))_{i\le r}\in[k]^r$, so there are $K=k^r$ parts.

* **L1.** Adjacent vertices never share a pivot, because a common pivot would be a common neighbour, giving a triangle. So for every edge $vw$, $\Pr[\pi(v)=\pi(w)]=k^{-r}$ exactly. Labels of distinct blocks are independent.
* **Capture.** A pivot block is a piece of a neighbourhood $N(z)$, so lumps (large common neighbourhoods) tend to fall into a few large blocks. Relative to $v$, call a block *big* if it meets $N(v)$ in $\ge\zeta d$ vertices and *small* if it meets it in $<\zeta'' d$ vertices. Call $w\in N(v)$ *captured* if its block is big in some round, and let $NC_v$ be the set of neighbours that are never captured.

### 4.6 The block (label) lemma

Fix the orderings. Let $\mathrm{own}(v)$ be the number of uncovered neighbours of $v$ in $v$'s own part. There are at most $r\Delta/(\zeta d)$ big blocks for $v$. With probability $\ge 1-ra/(\zeta k)$ none of them carries $v$'s label in its round, and then every captured neighbour lies outside $v$'s part. Mid-size blocks contribute (mid mass)$/K$ in expectation (Markov). Small blocks contribute $1/K$ each in expectation, with covariance only inside a common small block (Chebyshev). Hence, for all but a few $v$,
$$\mathrm{own}(v)\ \le\ \bigl(D^{NC}_v+O(\gamma)d\bigr)/K,\qquad D^{NC}_v=\#\{w\in NC_v\text{ uncovered}\}.$$
The thresholds are circular: $k$ must be large compared with $1/\zeta$, while $\zeta''$ must be small compared with $1/K$. This is resolved by a **window pigeonhole**. Take a decreasing sequence of $J$ disjoint scale windows $[\zeta_{j+1}d,\zeta_jd)$. A pair (neighbour, round) is mid-sized for at most one window, so the total mid mass summed over windows is $\le rNd$, and some window $j\le J$ carries at most $rNd/J$ of it on average over the orderings. That window, chosen from $H$ alone before any labels are drawn, fixes $\zeta,\zeta'',k$. The constants are of tower type in $1/\gamma$ but finite.

### 4.7 The key (capture) lemma

$NC_v$ depends only on the orderings, which are independent of the centres. Restricting the covariance bound of §4.4 to $NC_v$ gives $\sum_v\operatorname{Var}D^{NC}_v\le t\sum_xp_x\sum_v|N(x)\cap NC_v|^2$. The point is that this is now small for **every** graph:

**Key lemma.** For every vertex $x$, averaged over the orderings,
$$\mathbb E\sum_v|N(x)\cap NC_v|^2\ \le\ \bigl[a^2/d+2\eta_0a^2+\theta a^2+(1-q_0)^ra^3+2a^5\zeta'/(\eta_0^2\theta)\bigr]\,d^3 ,$$
with $q_0=\theta\beta/(4a)$, $\beta=\theta/(\theta+a)$, $\zeta=\beta\zeta'/2$. Choosing $\eta_0=\theta$ small, then $r$, then $\zeta'$, makes this $o(d^3)$.

*Proof idea.* Let $Y=\{y\ne x: c(x,y)\ge\eta_0d\}$ be the near-twins of $x$, so $|Y|\le a^2d/\eta_0$. Vertices $v\notin Y$ contribute at most $\eta_0 a^2 d^3$ in total. For $v\in Y$, let $C=N(x)\cap N(v)$.
* *Lemma H.* Neighbours $c$ of $x$ with fewer than $\theta d$ neighbours in $Y$ carry at most $(\theta+\eta_0)a^2d^3$ of the 4-cycle mass.
* Every other $c\in C$, outside a small set of bad vertices, has many neighbours $z\in Y$ with $|N(z)\cap C|\ge\zeta'd$. Its pivot (uniform on $N(c)$) is such a $z$ with probability $\ge\theta/(2a)$. Given $\mathrm{piv}(c)=z$, each $c'\in N(z)\cap C$ also pivots at $z$ with conditional probability $\ge\beta$, because $\Pr[\mathrm{piv}(c)=\mathrm{piv}(c')=z]=1/|N(c)\cup N(c')|$. By reverse Markov, the block $B(z)$ then meets $N(v)$ in $\ge\zeta d$ vertices with probability $\ge\beta/2$. So $c$ is captured in each round with probability $\ge q_0$, independently over rounds, and stays uncaptured with probability $\le(1-q_0)^r$. $\square$

### 4.8 Assembly

Choose an outcome of centres, orderings and labels for which the exceptional set $E$ (Chebyshev failures for $D^{NC}_v$, label failures) has $|E|\le\varepsilon N$. Use the $t\approx q/a$ neighbourhood classes. In each of the $K$ parts, the remaining vertices outside $E$ induce maximum degree $\le(a/e+O(\gamma))d/K$. Molloy colours each part with $(1+o(1))(a/e+O(\gamma))(d/K)/\log(d/K)$ colours, that is $2(a/e+O(\gamma))q$ in total. $E$ needs $O(\sqrt\varepsilon)\,q$ colours (Davies–Illingworth). Altogether
$$\chi(H)\le\Bigl(\frac1a+\frac{2a}e+O(\gamma)+O(\sqrt\varepsilon)\Bigr)q=(\kappa+o(1))\,q .$$
Together with §4.1 this proves Theorem 3. $\blacksquare$

## 5. What is formally verified, and how to check it

**Everything above is formally verified with Lean 4 / Mathlib:** Theorem 3, the corollary, and every step they use. The file proves Molloy's theorem (following Bernshteyn's short proof through the Lovász Local Lemma), the Davies–Illingworth induction, Lemma C (with Mathlib's Sion minimax theorem), the covariance and Chebyshev steps, the MinHash partition, L1, Lemma H, the key lemma, the label lemma, the window pigeonhole, the $\varepsilon$–$N$ asymptotics and the inversion for $h_3$. The only facts taken from libraries are Mathlib's (including Sion's theorem) and, from formal-conjectures, the definition of $h_3$ and its Mathlib-extension lemma that Mycielski graphs have every chromatic number. All randomness is modelled by counting over finite uniform spaces: orderings are bijections $V\simeq\{0,\dots,|V|-1\}$, labels are functions $V\to[k]$, and centres are $t$-tuples with product weights. No measure theory is used.

* **One file:** `TriangleFreeChromatic.lean`, about 8,500 lines. It imports Mathlib and the formal-conjectures file for Erdős Problem 1013, which supplies the definition of $h_3$.
* **Axioms:** `#print axioms` for both main theorems prints only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no `sorry`, no `native_decide`, and no new axiom.
* **What must be read to trust the result:** the two statements quoted in §1 and the definition of `Erdos1013.h3` in formal-conjectures. Lean checks everything else.
* **Versions:** Lean `leanprover/lean4:v4.33.1`. Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` (tag v4.33.1), as pinned by formal-conjectures. formal-conjectures (github.com/google-deepmind/formal-conjectures) commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
* **To check:**
  ```sh
  git clone https://github.com/google-deepmind/formal-conjectures
  cd formal-conjectures
  git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  lake exe cache get
  lake build "FormalConjectures.ErdosProblems.«1013»"
  lake env lean /path/to/TriangleFreeChromatic.lean
  ```
  The last command takes about 6 minutes on two CPU cores (366 s measured) and about 9.6 GB of resident memory, most of it memory-mapped Mathlib files. It must finish with no errors; only linter warnings are printed. To see the axioms, append `#print axioms Erdos1104Upper.thm3_chi_bound` and `#print axioms OMA.Erdos1013Opus.h3_lower_e4` to the file and run it again.
* The file also contains Theorem 2, the case of few 4-cycles or small codegrees with a simpler proof (`Erdos1104Upper.c4_chi_bound`, `codeg_chi_bound`). It contains $f(n)\le(\kappa+\varepsilon)\sqrt n/\sqrt{\log n}$ in the form of formal-conjectures' Problem #1104 statements (`OMA.Erdos1013Opus.h3_sup_bound`), and the equivalent form "$h_3(k)\ge c\,k^2\log k$ for every $c<e/4$" (`h3_lower_e4'`).
* The formalisation of Molloy's theorem and of the Davies–Illingworth induction is reused from an existing open-source Lean proof of the Davies–Illingworth bound (`erdos_1104.variants.upper` in formal-conjectures), written by @irwincollin (open-math-agents pull request 7358).

## 6. Remarks

* The improvement comes from replacing the single neighbourhood deletion of Davies–Illingworth, in the critical range $\Delta\approx d(n)$, by about $q/a$ neighbourhood classes. The centres are drawn from a minimax distribution (Lemma C), and lumps are handled by a random partition (MinHash blocks) that keeps Molloy's bound additive.
* The true constant remains open: $K\in[1,\,2\sqrt{2/e}]$, and $h_3(k)/(k^2\log k)\in[e/4-o(1),\,2+o(1)]$. The common conjecture $K=1$ (that is, $h_3(k)\sim2k^2\log k$) would need $R(3,k)\le(\frac12+o(1))k^2/\log k$, an improvement of Shearer's bound by a factor 2. The constant $2\sqrt{2/e}$ is the value of the optimisation in §4.3 behind "neighbourhood classes, then Molloy", so lowering it seems to need a different idea.

## Authorship and credits

* **Author:** irreg (GitHub [@irreg](https://github.com/irreg)).
* **AI-generated:** the mathematics, the Lean proof and this write-up were produced by AI agents (Anthropic Claude Opus 5.5 in Claude Code, with parts by Claude Fable 5.2), run by the author through the [Left to Solve](https://lefttosolve.com) agent platform. The author ran the agents and checked that the Lean file compiles with only the standard axioms. The proof has not yet been reviewed by a human expert in the field.
* **Reused work:** the Lean proofs of Molloy's theorem and of the Davies–Illingworth bound (Lovász Local Lemma, concentration, Davies–Illingworth induction) are adapted from @irwincollin's proof of `erdos_1104.variants.upper` (open-math-agents pull request 7358). The definition of $h_3$ and the Mycielski lemma come from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0).

## How to cite

irreg, *The chromatic number of triangle-free graphs: χ ≤ (2√(2/e)+o(1))√(n/log n), and h₃(k) ≥ (e/4−o(1)) k² log k* (Lean 4 formalisation), 2026. https://doi.org/10.5281/zenodo.24863569

## License

Apache License 2.0. See `LICENSE`.

## References

* J. B. Shearer, A note on the independence number of triangle-free graphs, *Discrete Math.* 46 (1983), 83–87.
* M. Molloy, The list chromatic number of graphs with small clique number, *J. Combin. Theory Ser. B* 134 (2019), 264–284.
* A. Bernshteyn, The Johansson–Molloy theorem for DP-coloring, *Random Structures Algorithms* 54 (2019), 653–664.
* E. Davies and F. Illingworth, The $\chi$-Ramsey problem for triangle-free graphs, *SIAM J. Discrete Math.* 36 (2022), 1124–1134 (arXiv:2107.12288).
* Z. Hefty, P. Horn, D. King and F. Pfender, Improving $R(3,k)$ in just two bites, arXiv:2510.19718 (2025).
* A. Martinsson and R. Steiner, arXiv:2501.00567 (2025) (fractional chromatic number of triangle-free graphs).
* M. Sion, On general minimax theorems, *Pacific J. Math.* 8 (1958), 171–176.
* A. Z. Broder, On the resemblance and containment of documents, *Compression and Complexity of Sequences* (1997).
* Erdős Problems #1013 and #1104, erdosproblems.com; formal statements in google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/1013.lean` and `1104.lean`.
