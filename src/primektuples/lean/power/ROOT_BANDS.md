# A local large sieve for prime-pair averages

Put $N=2x$, $M=N+1$, $L=(\log N)^2$, and write $e(t)=\exp(2\pi i t)$.
For $P_x(h)=\#\{p\le x:p,\ p+h\text{ prime}\}$ the conclusion is

$$
 \frac1H\sum_{1\le h\le H}
 \left(\frac{P_x(h)\log^2 x}{x}-\mathfrak S(\{0,h\})\right)^2
 \longrightarrow 0
 \qquad \left(\sqrt N\log^{80}N\le H\le x\right).
$$

The [Lean statement](PowerRange/RootTransfer.lean) allows $H$ to depend
on $x$. It also gives the uniform bound $C(\log\log x/\log x)^2$ for the
mean square of the relative error over the positive even gaps.
The [assembly](PowerRange.lean) obtains the needed progression estimate
from the [external Dirichlet GRH proof](SOURCES.md#dirichlet-l-functions).
The transfer theorem takes only `RootBound` as its hypothesis.

## 1. Where the old exponent entered

Write $w(n)=1_{\mathbb P}(n)\log n$ and let $F_L$ be the
[periodic model](../chen/MEAN_SQUARE.md) of radius $\lfloor L^{16}\rfloor$.
Use $\widehat f(\alpha)=\sum_{n\le N} f(n)e(\alpha n)$ with $n\ge1$.
For every starting index $j$ the desired test is

$$
 \sum_{0\le i<J}|\widehat{w-F_L}(\alpha_i)|^2
 \le \frac{N^2}{4L^4},
 \qquad \alpha_i=\frac{j+i}{M},\quad
 J=\left\lfloor\frac{M}{16H}\right\rfloor+1.
$$

The [earlier proof](../chen/POWER_WINDOWS.md) separated rationals
of denominator up to $P$ across the full band. It used $3P^3<N$
and $L^{16}J\le P$. Even sharper progression estimates would still
leave this cubic restriction in place.

Here we take

$$
 Q=L^{16},\qquad P=\sqrt N/L^{24},\qquad
 Y=\lfloor\sqrt N L^{23}\rfloor,\qquad J L^{40}\le\sqrt N.
$$

For these choices $QJ\le P$ and $32PY\le N$ eventually. We distinguish
whether *any* $\alpha_i$ is within $P/N$ of a rational of denominator
at most $Q$. The argument needs no uniqueness.

## 2. A nearby small denominator

For $q\le Q$ and $t\le N$ write

$$
 \Delta(t;q,a)=\sum_{\substack{p\le t\\p\equiv a\bmod q}}\log p
 - \frac{t\,1_{(a,q)=1}}{\varphi(q)}.
$$

[BandScale](PowerRange/BandScale.lean) proves uniformly for all classes,
eventually in $N$,

$$
 |\Delta(t;q,a)|\le \sqrt N L^2\le \frac{Y}{4L^{20}}.
$$

For reduced classes and $t>\sqrt N$ this follows from the existing
$C\sqrt N\log^2 N$ estimate, absorbing $C$ into $L$. For $t\le\sqrt N$
we use the trivial bound. In a non-reduced class every contributing
prime divides $q$, so all such primes are at most $\sqrt N$.

[mean_of_prefixes](../chen/MeanSquare/MeanScale.lean) now gives the
sliding mean at length $Y$. The existing
[on_arc](../chen/MeanSquare/ResonantMean.lean) covers the whole band
using any one witness. This step uses no cancellation assumption
between the prefix errors.

## 3. Away from the small denominators

The key change is to sum over the band *inside* the bilinear estimate.
Take a dyadic block $S\subseteq(R/2,R]$ with
$Q\le R\le Q\sqrt N$, and put $K=N/R$. For $m\in S$, $i<J$ set

$$
 \beta_{m,i}=m\alpha_i,\qquad
 v_{m,i}(k)=1_{V_0<k\le N/m}\,e(k\beta_{m,i}).
$$

Here $V_0$ is zero for Type I and $V$ for Type II.
All rows have support in $k\le\min(N,\lfloor2K\rfloor)$. The overlap
of two supports is still an interval. A geometric sum therefore bounds
the absolute inner product by $D_{2K}(\beta_{m,i}-\beta_{n,l})$, where

$$
 D_A(z)=\min(A,1/(2\|z\|_{\mathbb R/\mathbb Z})),\qquad D_A(0)=A.
$$

### Sum over frequencies first

[BandRows](PowerRange/BandRows.lean) fixes $(m,i)$ and $n$, then sums
over $l$. With $T=K/(8J)$ the result is

$$
 \sum_{l<J} D_{2K}(\beta_{m,i}-\beta_{n,l})
 \le \frac{32KL}{T}\,D_T(\alpha_i(m-n)).
$$

Indeed the step $n/M$ lies between $1/(4K)$ and $1/K$, and the segment
has length at most $1/2$. Choose the index $c$ closest on the circle
to $\beta_{m,i}$. The triangle inequality gives
$|l-c|\le8K\|\beta_{m,i}-\beta_{n,l}\|$. Summing the resulting harmonic
bound costs at most $20KL$. To retain decay away from the segment,
multiply each term by $\|\alpha_i(m-n)\|$. The triangle inequality
bounds the new sum by $J+(J/K)20KL$. These two estimates give the
displayed truncated kernel bound, including exact coincidences.

### Sum over multipliers

For this fixed $i$, Dirichlet approximation at scale $QJ$ gives
a reduced $a/q$ with

$$
 |\alpha_i-a/q|\le q^{-2},\qquad Q<q\le N/(QJ)=8RT/Q.
$$

The lower bound follows because an approximation with $q\le Q$
would be within $P/N$. The inequalities $Q\le R,T$ follow from the
block and width restrictions. Applying the existing
[Vaughan spacing lemma](../chen/MeanSquare/Vaughan/ExponentialSums.lean)
to positive and negative differences, retaining the diagonal, gives

$$
 \sum_{n\in S}D_T(\alpha_i(m-n))
 \le T+8(\lfloor R/q\rfloor+1)(T+q(1+\log q))
 \le \frac{100RTL}{Q}.
$$

Combining the two sums bounds every absolute row sum by
$3200N/L^{14}$. This calculation replaces the cube restriction.

## 4. From the rows to the primes

[BandDual](PowerRange/BandDual.lean) proves the finite Schur estimate
and its dual. In particular,

$$
 \sum_{m\in S,\,i<J}\left|\sum_k b_k v_{m,i}(k)\right|^2
 \le \frac{3200N}{L^{14}}\sum_k |b_k|^2 .
$$

Cauchy–Schwarz in $m$ costs at most $RL^2$ for $|a_m|\le L$.
For each of the three coefficient sequences used below,
$\sum_{k\le D}|b_k|^2\le DL^3$ for $D\le N$. Since $D\le2K$,
one block costs at most $6400 N^2/L^9$. Summing at most $2L$ blocks
by Cauchy–Schwarz costs at most $25600 N^2/L^7$ in total.

[BandVaughan](PowerRange/BandVaughan.lean) uses Vaughan's identity
with $U=\lfloor Q\rfloor$, $V=\lfloor\sqrt N\rfloor$.

| Sum | Upper bound on the multiplier | Inner coefficient |
| --- | --- | --- |
| Linear Type I | $UV$ | $1$ |
| Logarithmic Type I | $V$ | $\log k$ |
| Type II | $\lfloor N/(V+1)\rfloor$ | Vaughan's truncated Möbius divisor sum for $k>V$ |

All multipliers above $U$ now fit the same block estimate. In Type I
the smaller multipliers satisfy $\|m\alpha_i\|>P/N$ by rounding
$m\alpha_i$ to the nearest integer. Geometric sums and partial
summation suffice there. Including the initial segment gives

$$
 \sum_{i<J}|\widehat\Lambda(\alpha_i)|^2 \le 10^6N^2/L^7.
$$

The prime-power error is at most $2\sqrt N\log N$ per frequency
and the model is bounded by $N/\sqrt P$. The restriction $QJ\le P$
makes their total squared contribution small enough for the test
in Section 1.

## 5. The remaining distance to a square root

[BandScale](PowerRange/BandScale.lean) checks the floor in $J$ and
proves that $H\ge\sqrt N L^{40}$ suffices. This threshold is eventually
below $x^{1/2+\varepsilon}$ for every fixed $\varepsilon>0$.
The [adaptive transfer](../chen/MeanSquare/Adaptive.lean) then yields
the two prime-pair statements.

In this choice of parameters 16 powers of $L$ come from $QJ\le P$
and 24 from the radius $P=\sqrt N/L^{24}$. The logarithmic loss is
explicit. The threshold for sufficiently large $x$ is not numerical. At $H$ of order $\sqrt N$, the shortest rows would also
lose $T\ge Q$. Reaching that endpoint would require stronger control
of both the resonant errors and the crowded product frequencies.
A fixed exceptional gap, including two, can persist throughout these
averages.
