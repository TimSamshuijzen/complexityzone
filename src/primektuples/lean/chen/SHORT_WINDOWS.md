# Shorter gap averages and nearby frequencies

Fix any nonnegative integer $A$. For every sufficiently large $x$, the
[mean-square theorem](MEAN_SQUARE.md) now holds **simultaneously** for

$$
x/(\log x)^A\le H\le x.
$$

For example $A=20$ shortens the earlier lower endpoint by a factor
$(\log x)^{16}$. The threshold may depend on $A$. No argument here
gives $H=x^{1-\delta}$ for fixed $\delta>0$. The separate
[real-band argument](ADAPTIVE_WINDOWS.md) does give one variable
endpoint below every fixed inverse-log multiple of $x$.

Let $E_H$ consist of the positive even gaps through $H$. For $h\in E_x$
put

$$
d_x(h)=\frac{P_x(h)(\log x)^2}{x S(h)}-1,\qquad
\eta_x=\frac{\log\log x}{\log x},\qquad
\tau_x=\left(96+\frac7{S(2)}\right)\eta_x.
$$

Here $S(h)$ is the project's singular series, and $P_x(h)$ counts
prime pairs with the smaller prime at most $x$. Three consequences
are useful in different settings.

* [Lengths](MeanSquare/Lengths.lean) gives mean squared relative error
  at most $C\eta_x^2$ on $E_H$, with $C$ independent of $A$ and $H$.
  It also gives convergence of the absolute mean square over all
  positive gaps through $H$.
* [Exceptions](MeanSquare/Exceptions.lean) proves that for any fixed
  nonnegative integer $B$, the fraction of $E_H$ with
  $|d_x(h)|\ge\tau_x$ is at most $(\log x)^{-B}$ eventually.
  Both the tolerance and the exceptional fraction tend to zero when
  $B>0$. The tolerance is independent of $A$ and $B$.
* [Subsets](MeanSquare/Subsets.lean) allows **any** selection
  $T\subseteq E_x$ with $|T|\ge x/(\log x)^A$. The same relative
  mean-square rate holds uniformly over all such selections, even if
  made after seeing the pair counts. This includes intervals away
  from zero and arithmetic progressions whenever they contain enough
  even gaps.

A single prescribed gap can still be exceptional at every scale. In
particular, the result gives no asymptotic at gap two.

## 1. The finite frequency calculation

Use $M=2x+1$, $e(t)=\exp(2\pi i t)$ and
$\widehat f_x(\alpha)=\sum_{n=1}^x f(n)e(n\alpha)$. For real $f,g$ put

$$
c_h=\sum_{n=1}^x f(n)g(n+h),\qquad
A_j=\widehat f_x(j/M)\widehat g_{2x}(-j/M),\qquad
B_j=\sum_{t=0}^{J-1}(A_{j+t}-c_0).
$$

Indices on the frequency grid are cyclic. The mean of $A_j$ is
$c_0$. Removing it has no effect at positive lags through $x$.
[Bands](MeanSquare/Bands.lean) proves the exact identity

$$
\sum_{j=0}^{M-1}|B_j|^2
=J^2\left(\sum_j |A_j|^2-Mc_0^2\right)
-\frac12\sum_j\sum_{t,u<J}|A_{j+t}-A_{j+u}|^2.
$$

The last term measures the cancellation lost by bounding neighboring
coefficients separately. [Short](MeanSquare/Short.lean) proves that if
$H\le x$ and $16(J-1)H\le M$, then

$$
M J^2\sum_{h=1}^H c_h^2\le4\sum_j|B_j|^2.
$$

Indeed the multiplier $\sum_{t<J}e(-th/M)$ has real part at least
$J/2$ throughout the short interval. The chosen width is
$J=1+\lfloor M/(16H)\rfloor$. For $H>0$ it also gives $M\le16JH$.

## 2. A saving for the change of model

For scale $L\ge1$ abbreviate the squarefree model of radius
$\lfloor L^{16}\rfloor$ by $F_L$ and its predicted pair series by
$S_L$. Let $w(n)=1_{\mathbb P}(n)\log n$. Use $f=w$ and
$g=F_K-F_L$ for $K\ge L$. When both scales satisfy the periodic-test
bounds, [Transition](MeanSquare/Transition.lean) proves for **every**
$J\ge1$

$$
\sum_j |B_j|^2
\le 30 M^2 J x^2\left(\frac{2C_0+12}{L^4}\right)^2,
$$

where $C_0$ is the convergent majorant called `cap` in
[Rate](MeanSquare/Rate.lean). The dependence on $J$ is linear. Applying
the estimate at width one and then the triangle inequality would give
quadratic dependence.

The proof uses the following three calculations.

1. [Kernel](MeanSquare/Kernel.lean) bounds the squared multiplier at
   either lag $r$ or $M-r$ by $\min(J,M/r)^2$ for $1\le r\le x$.
   This decreasing weight has sum at most $4MJ$. Summation by parts
   preserves the same bound times $D^2$ when the weight is multiplied
   by $a_r^2$ with $\sum_{r\le y} a_r^2\le yD^2$ on every prefix.
2. [Wrap](MeanSquare/Wrap.lean) handles reverse lags. For $r>0$ the
   terms with $n<r$ wrap to shift $M-r$. The term $n=r$ is absent.
   For $n>r$ the shift is $-r$. Replacing $-r$ by a nonnegative
   representative modulo the product of the model primes leaves
   the local prediction equal to that at $r$.
3. [Localization](MeanSquare/Localization.lean) combines the two
   signs. In the wrapped contribution the length is only $r-1$.
   Its square absorbs the $r^{-2}$ in the weight. The remaining
   terms use the prefix bound with
   $a_r=|S_K(r)-S_L(r)|+12/L^{68}$ from the singular-series tail
   estimate and the progression tests.

## 3. What supplies the shorter range

[Distribution](MeanSquare/Distribution.lean) and
[Uniform](MeanSquare/Uniform.lean) now allow $K=(\log N)^k$ for
any fixed positive integer $k$, where $N=2x$. The periodic tests
hold eventually and

$$
\sup_\alpha|\widehat{(w-F_K)}_N(\alpha)|\le 4000 N/K^4.
$$

The finer model alone can absorb the factor $\sqrt{x/H}$ for any fixed
logarithmic shortening. The additional band estimate allows the
**model in the final Fourier test to stay fixed** as $A$ varies.
[FixedBands](MeanSquare/FixedBands.lean) splits

$$
w-F_L=(w-F_K)+(F_K-F_L).
$$

For $L=(\log N)^b$ with $b\ge1$ fixed before $A$, choose
$k=b+A+1$. The uniform bound controls the first term. For the second,
the linear factor $J$ in the preceding section and $M\le16JH$
cancel the length loss. The resulting bound is

$$
\sum_j |B_j|^2\le J^2 M H(8000 x/L)^2
\quad(f=w,\ g=w-F_L).
$$

This includes the original $b=1$. The unweighted proof uses $b=2$
to fit the earlier numerical error allowance. The step from this
last inequality to the prime-pair estimate has no further lower
bound on $H$. Extending it to a power shorter than $x$ calls for
additional control of the residual spectrum. The [direct prime-error
estimates](PRIME_BANDS.md) bound the full band power linearly in $J$
for all widths. They give an additional logarithmic saving on the
imaginary part. The [signed comparison](ADAPTIVE_WINDOWS.md) supplies
a saving on the real part down to an endpoint defined from one-prime
data, with the same model.

For the exceptional-set estimate the finer uniform bound supplies
arbitrarily large logarithmic savings for the weighted mean square.
Outside the gaps with weighted error above $1/\log x$, removing the
two logarithmic weights costs at most the tolerance $\tau_x$.
On a chosen subset, the trivial pair-count bound controls the cost
of the remaining exceptional gaps by using six extra log powers.

## Lean entry points

All names are in `TupleTransfer.MeanSquare`. Run `lake build MeanSquare`
in this directory. The [audit](MeanSquare.lean) checks the general
statement on the shared definitions. The [replay list](verify.py)
includes the intermediate Fourier and arithmetic estimates.

| File | Main declarations |
|---|---|
| [Bands](MeanSquare/Bands.lean) and [Short](MeanSquare/Short.lean) | band_identity, short_bessel, cancellation_bound |
| [Transition](MeanSquare/Transition.lean) and [FixedBands](MeanSquare/FixedBands.lean) | transition_power, fixed_band_power |
| [Lengths](MeanSquare/Lengths.lean) | count_of_band, mean_square_power, relative_mean_square_power, relative_rate_power |
| [Exceptions](MeanSquare/Exceptions.lean) | tolerance_limit, exceptions_power, subset_exceptions, window_exceptions |
| [Subsets](MeanSquare/Subsets.lean) | subset_rate, subset_mean_square |
