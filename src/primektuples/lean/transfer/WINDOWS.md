# Fixed patterns, prime-square windows and incomplete sieves

Fix an admissible finite set $H$ of nonnegative offsets, with $k=|H|$.
Write $S_H$ for the sieve's singular series, $\pi_H(x)$ for
`tupleCount H x` and $N_H(x)=\pi_H(x)(\log x)^k/x$. The starts include
both 0 and $x$. All estimates below keep the offsets **fixed**.

The transfer proves the exact equivalence between the paper's cumulative
hypothesis and $N_H(x)\to S_H$. It also gives an unconditional error bound
for an incomplete sieve. The lower bound in the following test for
infinitude remains open for twins and for general admissible $k\ge2$.

The [follow-up lower bounds](LOWER.md) give a positive fraction at
smaller powers, improve the sufficient constant below to $180 P_H$ for
pairs and isolate the remaining error at the requested cutoff as a sum
over exceptional primes.

## A sufficient lower bound for infinitely many tuples

Let $R_H(x,z)$ count $0\le n\le x$ such that no prime $p\le z$ divides
any $n+h$ with $h\in H$. Use one cutoff for the whole interval. Define

$$
 A=27k(k+1)+1,\qquad K=1+(18A)^A,\qquad
 P_H=S_H(2e^{-\gamma})^k,\qquad
 z(x)=\left\lfloor \sqrt{x}\exp(-\sqrt{\log x})\right\rfloor.
$$

[Theorem `infinitelyMany_of_nearRoot`](TupleTransfer/Supply.lean).
If some **fixed** $c>2KkP_H$ satisfies

$$
 R_H(x,z(x))\ \ge\ c\,\frac{x}{(\log x)^{k+1/2}}
$$

for arbitrarily large integers $x$, there are infinitely many prime
tuples with pattern $H$. Lean writes the cutoff as
$\lfloor x^{1/2-1/\sqrt{\log x}}\rfloor$, equal to the displayed cutoff
for $x>1$.

For twins this asks for a lower bound of order $x/(\log x)^{5/2}$ at the
specified cutoff. That is a factor $\sqrt{\log x}$ below the conjectured
scale for actual twin primes. The constant $K$ inherited from the class
sieve is very large. An unbounded limsup of the normalized left side
also suffices. The lower bound requires a count of survivors of the
**same** pattern. The average over displaced patterns in the
[earlier transfer](README.md) does not give it.

## Why this test works

Write $\rho_H(z)$ for the fraction of surviving residue classes modulo
the primorial $z\#$. For $z\le y\le\lfloor\sqrt{x}\rfloor$,
[`rough_loss`](TupleTransfer/Sifted.lean) gives

$$
 0\le R_H(x,z)-R_H(x,y)
 \le K(x+1)(\rho_H(z)-\rho_H(y)).
$$

Charge each loss at a prime $q$ to one of the $\nu_q(H)$ forbidden
residue classes. Immediately before this loss the start survived the
earlier primes. The [class estimate](../BitstringSieve/ClassSieve.lean)
applies because $(x+1)/q\ge q$. The resulting charges sum to a telescoping
difference of densities. Two endpoint inequalities complete the comparison.

* $\pi_H(x)\le R_H(x,z)+z+1$ accounts for primes removed by the sieve itself.
* $R_H(x,\lfloor\sqrt{x}\rfloor)\le\pi_H(x)+\max H+2$ accounts for starts
  0 and 1 and for tuples whose last member exceeds $x$. The width of the
  empty pattern is taken to be zero.

For a quantitative bound let $y=\lfloor\sqrt{x}\rfloor$ and let
$B=4+2\sum_{n\ge1}4/n^{3/2}$. The factorial estimate below gives, for
all sufficiently large $z$ and all $y\ge z$,

$$
 (\rho_H(z)-\rho_H(y))\log z
 \le k\,\rho_H(z)\left(\log(y/z)+B\right).
$$

Indeed each factor drops by at most $k/p$ in relative terms.
[`density_loss`](TupleTransfer/Loss.lean) sums those drops using
$\log z\le\log p$ for primes $z<p\le y$. Consequently

$$
 \big(R_H(x,z)-\pi_H(x)-\max H-2\big)
 \frac{\log z}{\log(y/z)+B}
 \le K k (x+1)\rho_H(z).
$$

For the proposed cutoff the fraction divided by $\sqrt{\log x}$ tends
to $1/2$, including the rounding errors. Also
$\rho_H(z)(\log x)^k\to P_H$. If there were only finitely many prime
tuples, their contribution would vanish even after multiplication by
the extra logarithmic factor. The displayed inequality would then rule
out any $c>2KkP_H$ in the test.

## Asymptotics at other cutoffs

Write $Q_H(x,z)=R_H(x,z)(\log x)^k/x$. The following results require
no uniform prime number theorem for growing moduli.

* [`rough_error_zero`](TupleTransfer/RoughTransfer.lean) proves
  $Q_H(x,z(x))-N_H(x)\to0$ whenever $z(x)\le\sqrt{x}$ eventually and
  $\log z(x)/\log x\to1/2$. The cutoff need not be monotone.
* If $\log z(x)/\log x\to\alpha>0$ with the same upper restriction,
  the normalized excess is eventually at most
  $K S_H((e^{-\gamma}/\alpha)^k-(2e^{-\gamma})^k)+\varepsilon$
  for every $\varepsilon>0$. This follows from `rough_comparison`
  and `lossBound_limit`. [`normalized_upper`](TupleTransfer/FixedPower.lean)
  also gives $N_H(x)<K P_H+\varepsilon$ for all large $x$.
* [`hardyLittlewood_iff_fixed_powers`](TupleTransfer/FixedPower.lean)
  proves that Hardy–Littlewood is equivalent to the following statement.
  For every $\varepsilon>0$ and every fixed $\alpha<1/2$ sufficiently
  close to $1/2$, all sufficiently large $x$ satisfy
  $|Q_H(x,\lfloor x^\alpha\rfloor)-S_H|<\varepsilon$.
  The threshold in $x$ may depend on $\alpha$. Convergence in $x$ at any
  one of those fixed powers is unnecessary.

## The exact constant in equation (16)

The [window law](TupleTransfer/WindowLaw.lean) proves for every real $c$

$$
 \mathtt{AverageWindowRatio}(H,c)
 \quad\Longleftrightarrow\quad N_H(x)\longrightarrow c\,P_H .
$$

In particular `hardyLittlewood_iff_averageWindowRatio` gives the precise
choice $c=(e^\gamma/2)^k$. [`singleton_average`](TupleTransfer/WindowLaw.lean)
proves equation (16) at every single offset with $c=e^\gamma/2<1$.
This refutes `StatisticallyRepresentative {a}` for every singleton,
since a limit of 1 in individual windows would force a cumulative limit
of 1. For a positive cumulative limit $c$, individual windows exceed
every fixed level $d<c$ of the prediction infinitely often
(`frequent_windows`). This leaves open convergence of the individual ratios.

### Analytic input and proof map

1. [Factorial](TupleTransfer/Factorial.lean) and
   [Convergence](TupleTransfer/Convergence.lean) use Legendre's formula
   for the exponents in $n!$ and the
   [prime number theorem from Multisets](../../../multisets/lean/Multisets/PrimeProgressions.lean).
   With $w_p=-\log(1-1/p)$ they bound
   $E(n)=\sum_{p\le n}w_p\log p-\log n$ by $B/2$ in absolute value
   for all large $n$. Subtracting $E(n)/\log n$ from
   $\sum_{p\le n}w_p-\log\log n$ gives a sequence whose increments are
   bounded by a constant times $1/\log n-1/\log(n+1)$. This proves convergence.
2. [Euler](TupleTransfer/Euler.lean), [Blocks](TupleTransfer/Blocks.lean)
   and [Product](TupleTransfer/Product.lean) identify the limit. Group
   primes into $e^j<p\le e^{j+1}$ and subtract $1/(j+1)$ from the block mass.
   For $0<r<1$, put $s=-\log r$. The weights $p^{-s}$ lie between $r^{j+1}$
   and $r^j$. Replacing $w_p p^{-s}$ by the corresponding logarithmic
   Euler factor at $1+s$ costs at most $s\log p/(p(p-1))$. The residue of
   $\zeta$ at 1 gives an Abel limit of zero for the differences. Abel's
   theorem and the harmonic-number limit thus give
   $\rho_{\{0\}}(n)\log n\to e^{-\gamma}$ in `Mertens.product_limit`.
3. [Squares](TupleTransfer/Squares.lean) and
   [Expected](TupleTransfer/Expected.lean) compare each expected count
   with the increment of $x/(\log x)^k$. Summing gives
   $E_N\sim P_H x/(\log x)^k$ at $x=p_N^2$, where $E_N$ sums windows
   $0,\ldots,N-1$. There is no assumption on short-interval prime counts.
4. [Boundary](TupleTransfer/Boundary.lean) bounds the difference between
   the actual cumulative window count and $\pi_H(p_N^2)$ by a constant
   depending only on $H$. [Sampling](TupleTransfer/Sampling.lean) uses
   monotonicity and $p_{N+1}/p_N\to1$ to pass from prime squares to all
   integers in both directions.

The [build and audit](README.md#build-and-verification) check these
statements together with the earlier transfer.
