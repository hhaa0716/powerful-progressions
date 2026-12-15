# The sharp spacing exponent for progressions of powerful numbers

[Read the paper](paper.pdf) · [LaTeX](paper/main.tex) · [References](paper/references.tex) · [Lean proofs](lean/) · [Verification log](lean/evidence/verify.log) · [中文](README.zh-CN.md)

**Research manuscript | 15 December 2026 | GitHub only | Not peer reviewed**

How small can the common difference of four powerful numbers be? For three terms the optimal exponent is $1/2$. For four it jumps to **$4/5$**.

An integer is powerful if the square of each of its prime divisors also divides it. For a fixed $m\ge 4$, let $\theta_m$ be the infimum of the exponents $r\in(0,1)$ for which infinitely many progressions $N,N+d,\ldots,N+(m-1)d$ of powerful numbers satisfy $d\le B N^r$ with one fixed $B>0$. Here $N$ and $d$ are positive integers. The terms may have a common divisor.

$$
\theta_m=\frac{2m-4}{2m-3}.
$$

The endpoint is attained. For example, infinitely many four-term progressions have $d\le B N^{4/5}$, while for every $\delta>0$ all sufficiently large first terms of such progressions require $d\ge N^{4/5-\delta}$.

## What gives the matching lower bound?

[Chan](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf#page=3) asked how to narrow the range of exponents. [Bajpai, Bennett and Chan](https://arxiv.org/pdf/2302.03113#page=20) obtained the upper exponent above, including a logarithmic saving, and a smaller lower exponent under $abc$.

Our argument applies their radical estimate to the entire reduced product at once. This counts the common factor only once. If $g=\gcd(N,d)$ and $1\le d\le N$, the resulting estimate is

$$
N^{2m-4-\varepsilon}\ll_{m,\varepsilon} d^4g^{2m-7}.
$$

Taking $g\le d$ gives the matching lower exponent. Keeping $g$ gives a necessary condition for near equality. Whenever $N\to\infty$ and $\log d/\log N\to\theta_m$, one has $d/g=N^{o(1)}$. Both conclusions extend to any fixed set of $m$ distinct nonnegative offsets containing zero, with constants allowed to depend on the set.

The paper credits earlier radical bounds, constructions and related three-term arguments. It makes no claim of priority for the individual techniques.

## Verification

The lower bound uses the classical $abc$ inequality. The mathematical implication can be checked separately. The end-to-end Lean proof supplies this premise from the [OpenAI Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC). The final declarations have no $abc$ hypothesis.

Start with [`Sharp.elementary`](lean/Sharp.lean) for the statement in terms of prime divisibility and infinite sets. [Appendix A](paper.pdf#page=4) explains why the proof in Lean takes a different route at two steps. For the toolchain, theorem index, axiom checks and scope of kernel replay, see the [verification guide](lean/README.md).

```sh
cd lean
python verify.py --cache --replay
```

To rebuild the PDF, run the following from the repository root with a full TeX Live installation. The bibliography is included in the source. The result is `paper/main.pdf`.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Provenance

The human contributor posed the research task and directed the investigation. OpenAI's ChatGPT and Codex agents carried out the mathematical development, literature search, writing, and Lean formalization. This unsigned manuscript is posted here for inspection and discussion. The upstream Lean sources retain their [original license](lean/LICENSE-OAI).
