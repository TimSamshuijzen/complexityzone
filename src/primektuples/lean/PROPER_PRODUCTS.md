# The correlation left on large proper divisors

This returns to the [proper divisor tail for mixed pairs](MIXED.md#a-finite-identity-and-the-precise-cancellation-question)
but treats **all positions simultaneously**. The target here is
the prime-tuple count itself. I get a test with no prime
indicator anywhere in the remaining sum, for every fixed
admissible pattern. The terms have Möbius signs. Proving
their cancellation remains open.

The key calculation is that after excluding small prime
factors the signed divisors in the computable part have
a limiting measure related to the Dickman function. Its
first moment recovers exactly the missing logarithm in
the prime density, at each position.

## 1. Statement

Let $H$ have $k\ge2$ distinct nonnegative offsets, and
write $L=\log X$, $Y=X^{1/s}$ with $s$ large. Use
$X<n\le2X$, $m_i=n+i$ and $D(n)=\prod_{i\in H}m_i$.
Take only starts with $D(n)$ squarefree and with no
prime factor through $Y$. Let $N_H(X)$ count the prime
tuples on the entire interval. For large $X$ they all
survive these tests.

For positive real parameters $r,q,b$ suppose
$$
     r+b<1/2,\qquad 2r\le q,\qquad q+b<1 .
$$
For each retained start choose divisors $d_i\mid m_i$.
Use
$$
    P_d=\prod_i d_i,\qquad P_{d,i}=\prod_{j\ne i}d_j,\qquad
    w(n,d)=\prod_i\left(\mu(d_i)\frac{\log(m_i/d_i)}L\right).
$$
Define $T_{r,q,s}(X)$ to be the sum of $w$ over those
starts and choices satisfying
$$
       \boxed{P_d>X^q,\qquad \min_{i\in H}P_{d,i}>X^r.}         \tag{1}
$$
A divisor equal to its member gives weight zero. At
least two divisors exceed one by the second restriction.
Thus every nonzero term uses nontrivial proper divisors
of at least two composites. Unit divisors at other
positions are allowed. There is no need to identify the
prime positions, even at $k>2$.

Put $g=s\min(r,b)$ and suppose $g\ge10$. For fixed
admissible $H$ there is a constant $C=C_H$ such that
$$
 \limsup_{X\to\infty}
 \left|\frac{L^k}X\big(N_H(X)-T_{r,q,s}(X)\big)
                   -\mathfrak S(H)\right|
    \le C s^C\exp\{-g(\log g+\log\log g)+Cg\}.                 \tag{2}
$$
Here $s,r,q,b$ are fixed when taking the inner limit.
The error bound is uniform **after** taking that limit.
For example choose
$$
   b=s^{-1/2},\qquad r=1/2-2b,\qquad q=1-2b                      \tag{3}
$$
for sufficiently large $s$. Both product thresholds
then approach their respective distribution limits, and
the right side of (2) tends to zero. One may even take
$b=B\log s/(s\log\log s)$ for sufficiently large fixed
$B$ in terms of the desired polynomial saving and $H$.

Consequently, using (3), the conjecture for $H$ is
equivalent to
$$
       \lim_{s\to\infty}\limsup_{X\to\infty}
              \frac{L^k}X |T_{r,q,s}(X)|=0.                    \tag{4}
$$
Use subtraction and dyadic summation as in the
[earlier comparison](COMPOSITE_TUPLES.md#1-statement).
In particular no asymptotic for one fixed $s$ is assumed.

### 1.1. The actual gap two

Put $n=ad$, $n+2=ce$ in (1). After multiplying the sum
by $L^2$, the unresolved estimate is cancellation in
$$
  \sum_{\substack{ce-ad=2,\ X<ad\le2X\\
          d,e>X^r,\ de>X^q\\
          acde\ \mathrm{squarefree},\ P^-(acde)>Y\\a,c>1}}
                     \mu(d)\mu(e)\log a\log c .                \tag{5}
$$
The target scale is $X$. All four variables are
greater than $Y$. In particular $a,c\le 3X^{1-r}$
and $ac\le 9X^{2-q}$. For fixed $s$ each of the two
integers has at most $\lfloor s\rfloor$ prime factors
for large $X$. This removes correlations at any
fixed small cofactors from the test. The two Möbius
arguments can still both be very large.

## 2. A finite partition

For a retained start,
$$
  \sum_{d_i\mid m_i}\mu(d_i)\log(m_i/d_i)=\Lambda(m_i)
       =P(m_i)\log m_i
$$
with $P$ the prime indicator, by Möbius inversion and
squarefreeness. The sum of $w$ without (1) is therefore
$N_H(X)+o(X/L^k)$ by the fixed-pattern upper sieve
and $\log m_i=L+O(1)$.

Use the regions
$$
    A=\{P_d\le X^q\},\qquad B_i=\{P_{d,i}\le X^r\}.
$$
Any two distinct $B_i,B_j$ overlap only in $A$, since
$P_d\le P_{d,i}P_{d,j}\le X^{2r}$. Hence the full sum
is exactly
$$
      T_{r,q,s}(X)+\Sigma(A)
              +\sum_{i\in H}\big(\Sigma(B_i)-\Sigma(A\cap B_i)\big),    \tag{6}
$$
where $\Sigma$ denotes the corresponding sum of $w$.
[ProperProducts.lean](BitstringSieve/ProperProducts.lean)
verifies this finite partition and the support argument
with integer thresholds. Take $R=\lfloor X^r\rfloor$,
$Q=\lfloor X^q\rfloor$ so that $R^2\le Q$.

I show that **each** $\Sigma$ on the right, including
the intersections, has the singular series main term
on the scale $X/L^k$, within the error in (2). In a
full $B_i$ sum the divisor at $i$ is unrestricted.
Collapse it to $\Lambda(m_i)/L$, leaving only one prime
indicator. This is the only step that needs distribution
of primes in progressions. Only small divisor products
and Chinese remaindering are needed for $A$ and the
intersections.

For the estimates keep the roughness restriction but
drop squarefreeness after collapsing the unrestricted
position, using $P(m_i)\log m_i/L$ there. For fixed
$s$ the number of divisor choices with nonzero Möbius
coefficient is bounded in terms of $s,H$. Repetitions
between positions are impossible for large $X$ because
primes through $Y$ are excluded. The number of starts
with a repeated factor within a member is
$O_H(X/Y+\sqrt X)$ by summing square divisors.
Also one may replace each log ratio by
$1-\log d_j/L$, or by one for the factor $\log m_i/L$,
at cost $o_s(X/L^k)$ in the sum. Indeed the count of
rough starts is $O_{H,s}(X/L^k)$ by
[the upper sieve](COMPOSITE_TUPLES.md#52-an-estimate-with-one-prescribed-product)
at any sufficiently small fixed power of $X$ through $Y$.

## 3. Averaging the divisor tuples

Let $I$ be all positions in $A$ and $A\cap B_i$, or
all except $i$ in $B_i$. Put $j=|I|$ and $\sigma=k-j$.
Use $u_\ell=\log d_\ell/\log Y$ for $\ell\in I$.
In these variables the three regions, with unused
constraints omitted, are
$$
 \begin{array}{c|l}
 A & \sum_{\ell\in I}u_\ell\le qs\\
 A\cap B_i & \sum_{\ell\in I}u_\ell\le qs,\quad
                       \sum_{\ell\ne i}u_\ell\le rs\\
 B_i & \sum_{\ell\in I}u_\ell\le rs .
 \end{array}
$$
Call the indicated domain $\mathcal R$ in the nonnegative
orthant. In all three cases I obtain
$$
    \frac{L^k}X\Sigma=
       \mathfrak S(H)(s e^{-\gamma})^j
       \int_{\mathcal R}\prod_{\ell\in I}(1-u_\ell/s)\,
                         d\nu^{\otimes j}(\mathbf u)
       +O_H\left(s^C e^{-g(\log g+\log\log g)+Cg}\right)
       +o_{H,s,r,q,b}(1).                                        \tag{7}
$$
Here $\nu$ is the signed measure on $[0,\infty)$
$$
  \nu=\delta_0+\sum_{a\ge1}\frac{(-1)^a}{a!}
                     \left(\mathbf1_{v>1}\frac{dv}v\right)^{*a}, \tag{8}
$$
with additive convolution. The sum is locally finite.

### 3.1. From actual starts to independent residues

Use [the extension argument](BAND_COUNTS.md#2-a-smooth-extension-away-from-the-retained-starts)
with the following changes. Restrict every $d_\ell$ to
prime factors above $Y$, which is exact on retained
starts. Keep the indicated region and log coefficients
on this divisor tuple. Multiply at each active position
by the auxiliary factor
$$
       \sum_{v\mid m_\ell}\mu(v) F(\log v/\log Y),
$$
with the same smooth $F$ supported in $(-1,1)$, equal
to one near zero. This also makes no change on retained
starts. Replace the restriction by
$$
     U(n)=\sum_{\substack{z\mid D(n),\ z\le X^\beta\\
                               p\mid z\Rightarrow p\le Y}}\mu(z),
     \qquad \beta=b-(k+1)/s.
$$
For now suppose $g\ge 2(k+2)$. The total modulus
exponent is at most $q+\beta+k/s<1$ in the all-divisor
case, or $r+\beta+(k-1)/s<1/2$ in the one-prime case.
Thus (2) of that argument holds for these sums by CRT
and ordinary [Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf)
respectively, using partial summation for prime counts.
Each list per squarefree modulus is specified by
boundedly many choices per prime. The coefficient is
bounded, and the same divisor-weight Cauchy argument
applies. Here primes up to $X$ may occur in the model,
with no smooth-modulus distribution hypothesis.

Restore the restriction on both sides by
[the absolute estimate](BAND_COUNTS.md#3-restoring-the-restriction-in-both-sums).
The whole large-prime divisor sum costs at most
$2^{k\omega(D(n))}$ before the Fourier majorization.
In the model this cost for primes between $Y$ and $X$
has expectation at most $s^{O_H(1)}$ by their harmonic
sum. Independence separates it from the primes through
$Y$. In the arithmetic one-prime case we can insert the
missing auxiliary factor at the prime position before
dropping the prime test. The crossing divisors have
size at most $X^{\beta+1/s}\le X^{1/2}$, within the
extended range proved there.

Use $\lambda=\log g+\log\log g$ in the
[exponential bound](COMPOSITE_TUPLES.md#53-completing-the-restriction).
The cost in the exponent from the Euler product is
$O_H(e^\lambda/\lambda)=O_H(g)$. The gain is
$\exp(-\beta s\lambda)$ with $\beta s\ge g-k-1$.
This yields the indicated error in (7), with the
fixed powers of $s$ absorbed in $s^C$. If
$10\le g<2(k+2)$, one may instead bound the restricted
sums directly by $O_H(s^C)$ on the normalized scale.
In fact the auxiliary factors equal one on these
starts, so (8) of the smooth comparison with prescribed
product one and the same Fourier majorization suffice,
including the prime position. The model satisfies the
same bound. Enlarge $C$ in (7) for this bounded range
of $g$.

### 3.2. The local constants

The probability of passing through $Y$ in the model
is
$$
          \prod_{p\le Y}\frac{1-\nu_p(H)/p}{(1-1/p)^\sigma}
             \sim\mathfrak S(H)(e^{-\gamma}/\log Y)^j.
$$
Indeed, the one-prime model has already excluded its
own residue at each prime. Use the ordinary Mertens
product theorem. The factor outside the model is $X$
or the number of primes in the shifted interval,
asymptotic to $X/L^\sigma$. This gives the prefactor
in (7).

The remaining primes are independent of this restriction.
A prime $p>Y$ specified in one active divisor has
probability $1/(p-\sigma)$, and simultaneous hits in
distinct positions are impossible for large $X$.
In the model sums one can replace $1/(p-\sigma)$ by
$1/p$ and ignore all coincidences in the expansion
over labelled primes, at total cost $o_s(1)$. Indeed
the total harmonic mass above $Y$ through $X$ is
bounded in terms of $s$, the prime list has bounded
length for fixed $s$, and $\sum_{p>Y}p^{-2}=o(1)$.
A list of $a$ primes at one position receives
$(-1)^a/a!$ when counted in order.

Finally the measure $\sum_{Y<p\le X}p^{-1}\delta_{\log p/\log Y}$
converges on $[1,s]$ to $dv/v$ by the prime harmonic
sum. Products of this measure give (8) on the indicated
domains since every nonempty list has the usual
continuous integration variables. Equality boundaries
of the positive thresholds have zero measure, including
when some coordinates are zero and the remaining ones
vary. The all-empty list is treated separately. This
proves (7).

## 4. Evaluating the limiting measure

Let $\rho$ denote the Dickman function, one on $[0,1]$
and satisfying $u\rho'(u)=-\rho(u-1)$ for $u>1$.
Then (8) gives
$$
      \nu([0,u])=\rho(u),\qquad
      d\nu=\delta_0+\rho'(u)\,du .
$$
For the first equality integrate the successive
convolutions through $u$. This is precisely the iterated
integral expansion in
[Lagarias, Section 3.5, (3.5.3) and Theorem 3.5.1](https://arxiv.org/pdf/1303.1856#page=40).
Equivalently, multiplying the density of each convolution
by $u$ cancels one factor $1/v$ in turn, giving the delay
equation. The function is positive and decreasing beyond
one, and decays faster than any exponential by
$u\rho(u)=\int_{u-1}^u \rho(v)\,dv$. The transform in
that reference gives
$$
 \int_0^\infty e^{\lambda u}\rho(u)\,du
      =\exp\left(\gamma+\int_0^\lambda
                    \frac{e^t-1}{t}\,dt\right),\quad\lambda\ge0.
$$
In particular $\int_0^\infty\rho(u)\,du=e^\gamma$.
The signed measure has total mass zero. Integration
by parts therefore gives the exact identity
$$
       \int_{[0,\infty)}(1-u/s)\,d\nu(u)=e^\gamma/s.             \tag{9}
$$
This explains both constants in the prime density.
The factor $s e^{-\gamma}$ from the sieve cancels the
answer from (9) exactly.

It remains to justify replacing the regions in (7)
by the full orthant. The omitted domain always has
$\sum u_\ell\ge g$. Put $\lambda=\log g+\log\log g$.
The integral of $e^{\lambda u}(1+u)$ against $|\nu|$
is $\exp(O(g))$. For example use $1+u\le e^u$,
integrate $-\rho'$ by parts at $\lambda+1$, and use
$\int_0^z(e^t-1)\,dt/t\ll e^z/z$ for $z\ge2$.
Hence the absolute cost is
$\exp(-g\lambda+O_H(g))$ before the fixed powers of
$s$ in (7). This is a bound for the variation of the
**limiting signed measure**, after the divisor sums
have been evaluated. It does not bound the unsigned
sum over individual arithmetic factorizations by the
same quantity.

Now (9) in (7) gives the main term $\mathfrak S(H)$
for every region. Equation (6) proves (2).

## 5. Checks and the outstanding estimate

[The finite tests](checks/test_proper_products.py)
compare the partition with direct divisor enumeration,
including overlapping regions and prime powers. They
also check the cofactor parametrization of (5). The
Lean proofs concern only the finite partition and
support. The distribution, truncation and limiting
arguments are outside Lean.

The remaining term (4) has no explicit prime indicators.
The determinant condition (5) still couples the signs
on the two large divisors. Their product lies beyond
the region evaluated by direct counting, and neither
of the other divisor products is small enough for the
one-prime calculation here. An estimate for their
signed sum on the true arithmetic sample would be
new input. The [examples with matching lower moments](PATTERN_MASKS.md)
explain why controlling only smaller patterns does
not supply that estimate.

The [next calculation](CENTRAL_DIVISORS.md) removes a
region of (5) extending beyond the square root in both
variables, together with parts of the unequal ranges.
[Section 8 there](CENTRAL_DIVISORS.md#8-extension-to-every-fixed-admissible-pattern)
also removes some of (1) for every fixed admissible
pattern, allowing extra divisors at the other positions.
The [one-scale refinement](ROUGH_INVERSE.md#2-a-comparison-on-one-scale-for-general-patterns)
uses $Y=\exp(\sqrt{\log X})$, gives arbitrary logarithmic
accuracy in the evaluated terms and extends the range
of the two largest divisors.
