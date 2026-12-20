# Separating rational frequencies in short gap averages

Take $N=2x$, $M=N+1$, $L=(\log N)^2$ and $Q=L^{16}=\log^{32} N$.
Write $\theta(t;q,a)$ for the sum of $\log p$ over primes $p\le t$
with $p\equiv a\bmod q$. Define

$$
\Delta(t;q,a)=\theta(t;q,a)-\frac{t\,1_{(a,q)=1}}{\varphi(q)},\qquad
D(N)=\max_{1\le q\le Q}
\sqrt{\frac qN \sum_{t=0}^N \sum_{a=0}^{q-1}\Delta(t;q,a)^2}.
$$

## What the proof gives

**Unconditional.** For all sufficiently large $x$,
[`real_band_rms`](MeanSquare/RmsRange.lean) proves `RealBandBound`
simultaneously for all natural $H$ satisfying

$$
 H \ge \max\{16N^{2/3}L^{16},\,128L^{20}D(N)\}. \tag{1}
$$

The quantity $D(N)$ uses only one-prime counts, averaged in time and
over the residue classes for each modulus. A discrepancy at one prefix
contributes its square once. The previous [progression test](ADAPTIVE_WINDOWS.md)
bounded every prefix individually and used moduli up to $k^{16}$ for
$k=$ `levelAt N`. Eventually $k$ exceeds every fixed power of $\log N$.

Let $H_D$ be the ceiling of (1)'s right side and
$h_x(J)=1+\lfloor M/(16J)\rfloor$. The proofs in
[RmsComparison](MeanSquare/RmsComparison.lean) and
[WideLevel](MeanSquare/WideLevel.lean) give, eventually,

$$
 \texttt{shortStart}(x)\le H_D\le h_x(k^{43})
 \le h_x(k^7)=\texttt{progressionStart}(x).
$$

Thus the new progression cutoff inherits the uniform relative mean-square
rate and the unweighted [almost-all-gaps theorem](MEAN_SQUARE.md) for
$H_D\le H\le x$. The previous lower endpoint defined by the exact Fourier
test remains available. The improvement concerns how much width can be
certified from the progression data.

**Fixed power.** The [Lean 4.33.1 proof](../power/PowerRange.lean)
establishes the first term of (1) alone for all sufficiently large $x$.
This includes **every** $H\ge x^{3/4}$, by
[`threshold_le`](MeanSquare/PowerScale.lean). For $H\le x$ this gives
the unweighted mean-square limit and the relative rate over even gaps.
That proof uses the Riemann hypothesis for Dirichlet $L$-functions,
which it imports from an external Lean proof.
See the [build and dependency record](../power/README.md).
The [Lean 4.32.2 package](MeanSquare.lean) checks the implication from
the square-root progression estimate. Both arguments concern averages
and give no prescribed gap.

**Square-root range.** A [second argument](../power/ROOT_BANDS.md)
in the Lean 4.33.1 package uses the same progression estimate. It sums
the squares over each band within Vaughan's identity, removing the
condition $3P^3<N$ from the estimate away from small denominators.
The resulting range is $\sqrt N(16\log N)^{20}\le H\le x$. The argument
below still gives the separate criterion (1) from finite prefix data.

## 1. Summing a band away from small denominators

Let $w(n)=1_{\mathbb P}(n)\log n$, $F_L$ be the periodic
[model](MEAN_SQUARE.md) of radius $\lfloor Q\rfloor$, and $g=w-F_L$.
Use $e(z)=\exp(2\pi i z)$ and $\widehat f(\alpha)=\sum_{n=1}^N f(n)e(n\alpha)$.
For $J=1+\lfloor M/(16H)\rfloor$ the existing sufficient local test is

$$
 E_j=\sum_{i=0}^{J-1}|\widehat g(\alpha_i)|^2\le N^2/(4L^4),
 \qquad \alpha_i=(j+i)/M, \qquad 0\le j<M. \tag{2}
$$

The unwrapped indices handle bands crossing frequency 1. Take a scale
$64L^{64}\le B\le N^{1/3}$, set $P=B/64$ and assume $QJ\le P$.
In particular $3P^3<N$. A rational is near the band if its distance
to some $\alpha_i$ is at most $P/N$.

[Spacing](MeanSquare/Spacing.lean) proves that at most one reduced
rational with denominator at most $P$ can be near. Two would be at
distance at most $3P/N$ and at least $1/P^2$. If there is one, take
$c$ to be an index closest to it. Otherwise take $c=0$.

Suppose **no** nearby rational has denominator $\le Q$. At each grid
point use a different Dirichlet approximation scale

$$
 d_i=\frac{Q}{8}(1+|i-c|),\qquad T_i=\lfloor N/d_i\rfloor.
$$

The resulting approximant $a_i/q_i$ satisfies
$|\alpha_i-a_i/q_i|\le q_i^{-2}$ and
$q_i|\alpha_i-a_i/q_i|\le d_i/N$. In fact

$$
 d_i\le q_i\le N/d_i .
$$

For the lower bound suppose $q_i<d_i$. Since $d_i\le P$, this
approximant must be the one nearby rational, and $q_i>Q$. Minimality
of $c$ gives $|i-c|/M\le2d_i/(Nq_i)$. Using $M\le2N$ yields
$|i-c|<(1+|i-c|)/2$, hence $i=c$, contradicting $q_i>Q$.

[Distant](MeanSquare/Distant.lean) applies the ported Vaughan bound
with both denominator inequalities. The model transform costs at most
$N/\sqrt P$ by the geometric-sum estimate on each period. Consequently

$$
 |\widehat g(\alpha_i)|\le 4000 N L^2/\sqrt{d_i},\qquad
 \sum_{i<J}\frac1{1+|i-c|}\le 2(1+\log J).
$$

This harmonic sum is the gain from separation. [OffArc](MeanSquare/OffArc.lean)
proves (2) with no distribution hypothesis. At $B=N^{1/3}$ this covers
every such band of width $1\le J\le N^{1/3}/(64\log^{32}N)$.

## 2. One rational can remain

Set $Y=\lfloor N/B\rfloor$. For $0\le t<2M$ put
$u_t=\min(N,t)$, $v_t=\min(N,\max(0,t-Y))$ and
$S_t(f,r)=\sum_{v_t<n\le u_t}f(n)e(rn)$. If $r=a/q$ is near with
$q\le Q$, every $\alpha_i$ is within $2P/N$ of $r$. In particular
$16Y|\alpha_i-r|\le1$. [WindowTransform](MeanSquare/WindowTransform.lean)
proves the finite Gallagher inequality

$$
 (Y/2)^2 E_j\le 2M\sum_{0\le t<2M}|S_t(g,r)|^2.
$$

Each $n$ occurs at $t=n,\ldots,n+Y-1$. Fourier transformation in $t$
therefore multiplies $\widehat g(\alpha_i)$ by
$\sum_{s<Y} e((\alpha_i-r)s)$, whose real part is at least $Y/2$.
Sampling the even frequencies of the padded grid and applying Parseval
gives the inequality with both endpoint intervals included.

For reduced $r=a/q$, let

$$
 Z_t(r)=\sum_{b=0}^{q-1}e(rb)
       \big(\Delta(u_t;q,b)-\Delta(v_t;q,b)\big).
$$

[ShortProgressions](MeanSquare/ShortProgressions.lean) proves
$|S_t(g,r)-Z_t(r)|\le8L^{48}$. In `MeanAt` the required estimate is

$$
 \sum_{0\le t<2M}|Z_t(r)|^2\le N(Y/L^4)^2 . \tag{3}
$$

The differences and the signed combination over residue classes are
formed before squaring. Since $8L^{52}\le Y$, the periodic error is
absorbed. [ResonantMean](MeanSquare/ResonantMean.lean) deduces (2)
using (3) just at that rational. At the cube-root scale,
`power_obstruction` shows that a failure of (2) in the stated width
range forces a unique nearby reduced rational with $q\le Q$ failing (3).
This implication concerns the sufficient local test (2).

## 3. The short-interval estimate

For the power range choose $B=N^{1/3}$ and $Y=\lfloor N^{2/3}\rfloor$.
The hypothesis `powerMean N` is (3) for all reduced rationals of
denominator at most $Q$. The phases are periodic in the numerator.
A sufficient input with no exponential sums is `selbergInput N`.
For each $1\le q\le Q$ it asks for

$$
 q\sum_{t=2Y}^{N}
 \sum_{\substack{0\le a<q\\(a,q)=1}}
 \left(\theta(t;q,a)-\theta(t-Y;q,a)-\frac{Y}{\varphi(q)}\right)^2
 \le \frac N2\left(\frac{Y}{L^4}\right)^2. \tag{4}
$$

[Interior](MeanSquare/Interior.lean) and [Selberg](MeanSquare/Selberg.lean)
prove that (4) suffices. For $2Y\le t\le N$, all primes counted exceed
$Y\ge q$. Noncoprime classes vanish. Cauchy–Schwarz costs a factor
$q$ in the squared twist. Outside that interval at most $3Y$ terms can
contribute, and $|Z_t|\le2L^{17}Y$. Their total cost fits in the
remaining half of (3) because $24L^{42}Y\le N$.

The estimate from Chen gives $|\Delta(t;q,a)|\le N/(\log N)^A$
for any fixed $A$ in this modulus range, eventually. Two such bounds
alone are too large for (4). The
[endpoint calculation](MeanSquare/EndpointCancellation.lean)
keeps the common error visible. For any center $b=b(t,q,a)$, put

$$
 u=\Delta(t;q,a)-b,\qquad v=\Delta(t-Y;q,a)-b.
$$

The summand is $(u-v)^2=u^2+v^2-2uv$. The theorem
`Sliding.endpoint_identity` proves the summed identity, including
the factor $q$. Thus a large drift shared by both endpoints cancels.
If both centered errors are at most $E$ in absolute value, the
left side of (4) is at most $N(2qE)^2$ by counting times and classes.
The sufficient condition $4L^{20}E\le Y$ leaves a factor of two to
spare in (4), since $q\le L^{16}$. This is
`Sliding.interior_of_center`.

Under the Riemann hypothesis for Dirichlet $L$-functions, the
[progression estimate](../power/SOURCES.md)
gives an error $C\sqrt t\log^2(2qt)$ for the sum of von Mangoldt
weights over a reduced residue class. [RootBound](MeanSquare/RootBound.lean)
removes proper prime powers at cost at most $2\sqrt t\log t$. For
$2\le t\le N$ and $q\le N$ one has $\log(2qt)\le3\log N$.
Hence we can take $b=0$ and $E=(2+9C)\sqrt N\log^2 N$ at **both**
endpoints. Indeed $t-Y\ge Y\ge2$ in (4) for large $N$. Now
$4L^{20}E/Y=O(N^{-1/6}\log^{42}N)$ tends to zero.
`selberg_of_root` checks the floor and logarithmic losses explicitly.
This proof covers even the worst sign of the cross term. It gives
no separate positive lower bound for the covariance.

## 4. How the RMS cutoff follows

At a variable scale $B$, [PrefixMass](MeanSquare/PrefixMass.lean)
bounds the left side of (4) by $4ND(N)^2$ by summing both prefix
squares. The test therefore holds when $4L^4D(N)\le Y$.
[RmsRange](MeanSquare/RmsRange.lean) chooses

$$
 B=\max(64L^{64},64L^{16}J),\qquad Y=\lfloor N/B\rfloor.
$$

The first term in (1) ensures $B\le N^{1/3}$ eventually, including
the rounding in $J$. For the other direction, `theta_power` with
exponents 32 and 169 gives $1024L^{68}D(N)\le N$ eventually. Together
with $H\ge128L^{20}D(N)$ and $16(J-1)H\le M$, this gives
$8BL^4D(N)\le N$. Since $N/B\le2Y$, the desired inequality follows.

There is also a direct proof from `Checks N k`. Take $B=k^{44}$, so
$B^3\le N$ by the definition of `Checks`. Eventually $64L^{64}\le k$,
which allows $J=k^{43}$. [MeanScale](MeanSquare/MeanScale.lean)
only needs the uniform inequality $|\Delta(t;q,a)|\le N/(8BL^{20})$
for $q\le Q$ in this argument. The older data imply this inequality.
The sharper comparison `rms_of_checks` uses
$D(N)\le2L^{16}N/k^{100}$ and $k^{44}\le N^{1/3}$ to place the
ceiling of (1) below $h_x(k^{43})$ as soon as $L\ge1$ and
$4096L^{36}\le k$.

## Verification

Run `lake build MeanSquare` in this directory. The namespace is
`TupleTransfer.MeanSquare`. [MeanSquare.lean](MeanSquare.lean)
checks the RMS range and the endpoint argument up to `selberg_of_root`.
The [replay targets](verify.py) include the relevant theorems.
The [separate power package](../power/README.md) supplies the required
progression estimate from the Riemann hypothesis for Dirichlet
$L$-functions and checks the resulting power range. See the
[verification record](README.md#verification).
