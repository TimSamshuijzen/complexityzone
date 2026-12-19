# Transferring the signed sum to neighbors with no large prime

The target is [equation (12)](LARGE_DIVISOR.md#6-the-signed-target-and-verification)
along an unbounded sequence of $X$. I have not proved it. This note gives a
cancellation that preserves both signs of the semiprime weight. It also
identifies a smaller family on which to look for the outstanding estimate.

* Sections 1–3 give a finite identity and an unconditional reduction. The
  remaining terms are a sum on neighbors with **no** prime above their
  square root, and a sum on neighbors meeting many small-prime intervals.
  The latter includes both sides of the square-root split.
* Sections 4–6 give an argument to remove the second sum. It uses a
  change of parameters in the proof of a recent preprint. I spell that
  change out separately since the **stated** bilinear theorem does not
  cover all the required lengths. The reduction in Section 3 is
  independent of this step.
* Section 7 states the remaining signed inequality and gives direct checks.
  The analytic estimates here are outside Lean.

## Input ledger

* **Proved in Lean.** The finite identities and inequalities listed
  under [Checks](#checks). The analytic estimates are outside Lean.
* **External results.** Sections 4–6 cite Fouvry–Radziwiłł,
  Corollary 1.1(iii), and [Hughes, arXiv:2612.15815v1,
  Theorem 28](https://arxiv.org/html/2612.15815v1#S8) and Lemmas
  30, 32 and 34. Hughes is a preprint. Theorem 28 requires both
  lengths at least $x^{1/6}$ and uses the paper's $U=x^{1/5}$.
* **Argued in this note.** The reductions through (6) and (9),
  including the treatment of the complementary divisor ranges.
* **Proposed and unproved.** Equation (8) needs lengths down to
  $x^{0.115}$ and $U=x^{0.12}$. The parameter changes below have
  not been independently established. Retain $16\Pi_{\rm many}$ in
  (9) in every application without that extension. Even granting
  the extension, the remaining signed inequality (10) is open.

## 1. Invert on the cofactor

Use the [oriented pairs and weights](LARGE_DIVISOR.md#1-why-the-two-semiprime-ranges-matter)
of the preceding note. Thus $L=\log X$, $\beta=1000/3501$,
$\mathfrak S=2C_2$, $T_X=\mathfrak S X/L^2$, and brackets sum over
both odd pairs $n=m\pm2$ with both entries in
$(\max(\sqrt X,\lfloor X^\beta\rfloor^3),X]$, divided by $2T_X$.
There is no fifth-root sieve on the auxiliary sums. For $m=pq$,
$p\le q$ prime, put
$$
 w(m)=\frac{\log p\log q}{L^2},\qquad
 u(m)=w(m)\left(\mathbf1_{X^\beta<p\le X^{0.495}}
                        -\mathbf1_{p\le X^{1/5}}\right).
$$
Both weights are zero off semiprimes. Put $M=0.295-\beta$. By
[(5), (7) and (9)](LARGE_DIVISOR.md#2-separate-the-divisor-ranges),
$$
 R_{\rm rem}=R+o(1)=2\langle u(m)w(n)\rangle-M+o(1),
 \qquad R=\langle u(m)H_+(n)\rangle.                         \tag{1}
$$

Hold $n$ fixed during the following Dirichlet convolution.
$$
 b_n(t)=\mathbf1_{t\ {\rm prime}}\frac{\log t\log(n/t)}{L^2},
 \qquad k_n=b_n*\mu,\qquad
 P_D(n)=\sum_{\substack{d\mid n\\d\le D}} k_n(d).
$$
In particular $|k_n(d)|\le \log d/L\le1$ for $d\le n\le X$.
On squarefree $d$ this coefficient is $-\mu(d)\sum_{t\mid d} b_n(t)$.
For general $d$ use the convolution, including terms where $t\mid d/t$.

Write $\mathcal G=\{n:P^+(n)>\sqrt n\}$ and
$\mathcal B=\{n:P^+(n)\le\sqrt n\}$. In $\mathcal G$ write $n=Pr$
with $P>\sqrt n$ prime. Every divisor through $D\le\sqrt n$ divides
$r$. Möbius inversion gives the pointwise identity
$$
 w(n)=b_n(r)=P_D(n)+\sum_{\substack{d\mid r\\d>D}}k_n(d).
                                                               \tag{2}
$$
This includes $r=1$, and gives zero in total for every composite $r$.
On $\mathcal B$ the only semiprimes are prime squares.

Denote the signed averages of $P_D$ on all pairs and on $\mathcal B$
by $\Pi_D$ and $Z_D$, respectively. Let $T_D$ be the signed average
of the tail in (2) on $\mathcal G$, with the same denominator throughout.
Here and below **signed** means multiplication by $u(m)$ before summing.
Put $Q_\square=\langle u(m)\mathbf1_{n\ {\rm prime\ square}}w(n)\rangle$
and $\rho=H_-+H_+-2w$. Then exactly
$$
 R=2(T_D-Z_D)+(2\Pi_D-\langle uH_-\rangle)
                     +2Q_\square+\langle u\rho\rangle.        \tag{3}
$$
So the cancellation to seek is between the short sum $2\Pi_D$ on
**all** neighbors and the old lower half $\langle uH_-\rangle$.
Estimating the two prime-factor classes absolutely first loses this option.

## 2. Matching the two main terms

For asymptotic statements from now on restrict both entries in the
**new** sums to $>X/L^{20}$ and use
$$
 u_*(m)=u(m)\mathbf1_{P^-(m)>\exp(L^{0.3})},\qquad
 D=\lfloor\sqrt X/L^B\rfloor
$$
with fixed sufficiently large $B>12$. Keep $R,R_{\rm rem},J,H_0,K,S$
and the original normalization unchanged. In (1) the discarded part of
$\langle uw\rangle$ is $o(1)$. Indeed $|u|\le L^{-0.7}$ on the omitted
small-prime range. For each fixed such prime $p$, the number of primes
$q$ with $pq\pm2$ semiprime is $\ll (X/p)(1+\log L)/L^2$ by the
[two-form upper sieve](LARGE_DIVISOR.md#2-separate-the-divisor-ranges)
there with $h=p$. Summing $1/p$ costs $O(\log L)$. The discarded initial
interval and the prime squares cost $o(1)$ trivially.

With these conventions,
$$
             2\Pi_D=M+o(1),\qquad
             R_{\rm rem}=2(T_D-Z_D)+o(1).                     \tag{4}
$$
Here is a proof including a local calculation needed again below.
Apply the [semiprime distribution estimate (8)](LARGE_DIVISOR.md#3-evaluation-through-the-square-root)
to the two coefficients of $1,\log n/L$ in $k_n(d)$. Both are bounded
for $d\le D$. The new lower prime cutoff just shortens an interval.
Odd $d$ give the principal sum with denominator $\varphi(d)$ and
$(m,d)=1$. Ignoring this last restriction costs less than any inverse
power of $L$, since $m$ has just two primes, each $>\exp(L^{0.3})$,
and $\sum_{d\le D,p\mid d}1/\varphi(d)\ll L/(p-1)$.

### The principal sum with a prescribed squarefree divisor

For odd squarefree $s$ supported on primes $\le\exp(L^{0.2})$ and
$s\le\exp(L^{0.3})$ put
$$
 F_s=\varphi(s)\sum_{\substack{d\le D\\d\ {\rm odd}}}
              \frac{k_n(d)}{\varphi([s,d])},\qquad
 C_s(a)=\frac{\mu(a)\varphi(s)}{\varphi([s,a])}
              \quad(a\ {\rm odd}).
$$
Brackets inside $\varphi$ mean least common multiple. Uniformly for
the retained $n$, for each fixed $A>0$,
$$
 \begin{aligned}
 F_1&=\mathfrak S\,\frac{\log n-\log D}{L^2}+O(L^{-2}),\\
 F_s&\ll_A 2^{\omega(s)}L^{-A} \qquad(\omega(s)\ge2).           \tag{5}
 \end{aligned}
$$

To see this, the series for $C_s$ is
$$
 \sum_{a\ {\rm odd}} C_s(a)a^{-z}
  =\frac{G(z)}{\zeta(1+z)}
           \prod_{\ell\mid s}\frac{1-\ell^{-z}}{1-\ell^{-z}/(\ell-1)}
$$
with $G(0)=\mathfrak S$ as in the preceding note. In particular it has
a zero of order $1+\omega(s)$ at zero. Its moments through $Y\ge X^{0.1}$
of orders $0,1,2$ equal the corresponding signed derivatives at zero
up to $O_A(2^{\omega(s)}L^{-A})$. One proof is to start with the
[three Möbius estimates](LARGE_DIVISOR.md#3-evaluation-through-the-square-root)
there. Expand the numerator as a sum over divisors of $s$, all
$\le X^{o(1)}$. The product of inverse factors has absolute coefficient
norm at $-1/4$ bounded by $\exp(O(\omega(s)))=X^{o(1)}$.
Thus its tail above $X^{0.02}$ is negligible. Its norm at zero is
$\ll \log(2s)$ by Mertens' estimate, and fixed log weights cost at most
fixed powers of $L$. This proves the claimed uniformity. The same
partial-sum bound for the zeroth moment holds if the local coefficient
at one odd prime $t$ is changed to $-1/t$, by removing its numerator
factor if present and inserting the corresponding bounded local ratio.

Expand $d=ta$ in the convolution, with $t$ prime. For $t\le X^{0.2}$
the inner sum over $a\le D/t$ has just that local modification at $t$
and the outside factor $\varphi(s)/\varphi([s,t])$. The total of these
outside factors is $O(\omega(s)+\log L)$. This range is negligible.
For larger $t$, terms with $a>X^{0.1}$ are negligible by differencing
the same partial sums at $D/t$ and $X^{0.1}$ when $D/t>X^{0.1}$.
For $a\le X^{0.1}$ now $t\nmid as$, and the inner prime sum is
$$
 \sum_{X^{0.2}<t\le D/a,\ t\ {\rm prime}}\frac{b_n(t)}{t-1}
 =\frac{f(\log D-\log a)-f(0.2L)}{L^2}+O_A(L^{-A}),
 \qquad f(v)=v\log n-v^2/2 .
$$
This follows by partial summation from the prime number theorem with
its classical remainder. The absolute $C_s$ sum here is
$\ll 2^{\omega(s)} L$ by splitting off primes of $s$.
Sum the quadratic against $C_s(a)$. For $s=1$ the first moment is
$-\mathfrak S$ and the second is bounded. For $\omega(s)\ge2$ all
three moments vanish to the stated precision. This proves (5).

Finally $F_1\sim\mathfrak S/(2L)$ uniformly, the signed mass of $u_*$
is $(M+o(1))X/L$ by [(4) of the preceding note](LARGE_DIVISOR.md#1-why-the-two-semiprime-ranges-matter),
and its absolute mass is $O(X/L)$. Summing both orientations proves
the first part of (4). Apply (2) in (1) to obtain the second.

## 3. Where the boundary still matters

For a fixed integer $k\ge3$, take prime intervals
$$
 I_i=(\exp(w_i),\exp(2w_i)],\qquad w_1=L^{0.05},\quad
 w_{i+1}=16w_i,\qquad 2w_i\le L^{0.2}.
$$
Call $n$ marked if its prime factors meet at least $k$ different
intervals. Write $Z_{\rm few}$ for $Z_D$ restricted to unmarked $n$
and $\Pi_{\rm many}$ for $\Pi_D$ restricted to marked $n$.
The following reduction holds for every fixed $k\ge3$.
$$
              R_{\rm rem}=-2Z_{\rm few}-2\Pi_{\rm many}+o(1).
                                                               \tag{6}
$$

First the part of $T_D$ on unmarked $n$ is $o(1)$ even in absolute
value. Its terms have $n=deP$, $d>D$, $de=r<\sqrt n\le\sqrt X$,
$e\le 2L^B$ and $P>\sqrt n$ prime. In particular $d$ is unmarked.
For a fixed odd $h=de$, the two-form sieve used above gives
$$
 \#\{P\le X/h:P\ {\rm prime},\ hP\pm2\ {\rm semiprime}\}
 \ll \frac{X(1+\log L)}{hL^2}\frac{h}{\varphi(h)} .
$$
Indeed $X/h\ge\sqrt X$. Specify a smaller factor $\le (X/h)^{1/10}$
of the semiprime and sieve the resulting progression, or sieve both
forms directly if there is no such factor. Primes dividing $h$ cost
at most $\prod_{\ell\mid h,\ell>2}(\ell-1)/(\ell-2)\ll h/\varphi(h)$.

In any dyadic block of $d$ in this range, the unmarked fraction is
$\ll_k (1+\log L)^{k-1} L^{-0.0375}$. Indeed allow any $k-1$ intervals
and sieve out all the others. The one-dimensional upper sieve at level
the square root of the block length applies since the largest sieving
prime is $X^{o(1)}$. Each omitted interval costs a factor
$\exp(-\log 2+O(1/w_i))$ by Mertens' estimate. There are
$0.15\log L/\log 16+O(1)$ intervals. Sum over the allowed choices.
Thus $\sum 1/d$ over the unmarked range saves a power of $L$, while
the dyadic count, $\sum 1/e$, $h/\varphi(h)$ and the sieve loss each
cost $O_B(1+\log L)$. This proves the assertion.

On marked $n$ one has $w(n)=0$ identically. On unmarked $n$ use
(2) and the tail bound. Thus
$\langle u_* w\rangle=\Pi_D-\Pi_{\rm many}-Z_{\rm few}+o(1)$,
where the square contribution is negligible. This proves (6).
In particular the square-root boundary no longer needs a signed
estimate on unmarked neighbors.

## 4. Distribution on the marked neighbors

Here is my argument for
$$
                      \Pi_{\rm many}=o(1)                       \tag{7}
$$
for a sufficiently large **fixed** $k$. The additional input in
Section 6 is an adaptation of [Hughes, Theorem 28](https://arxiv.org/pdf/2612.15815#page=28).
The proof below describes exactly which extension is being used.
If reserving judgment on that adaptation, retain (6) and the large
Möbius terms of Section 6.

Work with unnormalized sums and an error $o(X/L^2)$. In the marked
indicator use
$$
 \mathbf1_{\rm marked}(n)=\sum_{s\mid n}c(s),\qquad
 c=\mu*\mathbf1_{\rm marked}.
$$
The coefficient is supported on squarefree products of interval
primes meeting at least $k$ intervals and $|c(s)|\le 2^{\omega(s)}$,
by inclusion-exclusion. It suffices to keep $s\le W=\exp(L^{0.3})$.
Indeed with $\eta=L^{-0.2}$,
$$
 \sum_{s>W}|c(s)|/s
 \le W^{-\eta}\prod_{p\in\cup I_i}(1+2p^\eta/p)
 \ll \exp(-L^{0.1})L^{O(1)} .
$$
Here and below products over intervals run over primes.
The count of multiples is at most $X/s$. Hence the set affected is
smaller than $XL^{-A}$ for every fixed $A$. Cauchy–Schwarz and the
fixed moments of divisor functions absorb the other factors.
For example $\sum_{v\le 2X}\tau_j(v)^a\ll_{j,a}X L^{O_{j,a}(1)}$
for fixed positive integers $j,a$, by comparison with $\tau_{j^a}$.
Hölder gives the same kind of bound for products at $m$ and $n$.
This argument also works for the principal expression with
$1/\varphi([s,d])$ in place of divisibility, since
$$
 \sum_{d\le D}\frac1{\varphi([s,d])}
 \ll \frac{2^{\omega(s)} L}{\varphi(s)}
$$
by writing $d=(d,s)b$ and using $\varphi(sb)\ge\varphi(s)\varphi(b)$.

Group the terms by $l=[s,d]\le WD$ with $d$ odd, $d\le D$.
The coefficient of each of $1,\log n/L$ is bounded by a fixed
divisor power. The desired distribution statement replaces
$\mathbf1_{l\mid m\pm2}$ by $\mathbf1_{(m,l)=1}/\varphi(l)$.
The resulting principal sum is negligible by (5) after summing
over $s$, since $\sum_{s\le W}|c(s)|2^{\omega(s)}/\varphi(s)\ll L^{O(1)}$.
For the unit condition, no prime of $m$ divides $s$ and the cost of
$d$ divisible by $p\mid m$ gains $1/(p-1)$ in the last display
by writing $d=pd'$. This also handles the dependence of $k_n(d)$ on $n$.

For $\exp(L^{0.3})<p=P^-(m)\le X^{0.13}$ the required distribution
estimate follows directly from
[Fouvry and Radziwiłł, Corollary 1.1(iii)](https://arxiv.org/pdf/1811.08672#page=3).
The prime sequence in the shorter slot satisfies Siegel–Walfisz
by the prime number theorem in progressions and partial summation,
uniformly on subintervals of a dyadic block. In their notation
$N\le x^{101/630-\epsilon}$, $Q\le x^{53/105-\epsilon}$ and
$N\ge\exp((\log x)^\epsilon)$ with room, since $x\ge X/L^{O(1)}$,
$WD=X^{1/2+o(1)}$ and the residue is the fixed $\pm2$.
Use dyadic product intervals, split the prime ranges at their endpoints
and use partial summation for the logs. One can also use boxes as below.
The divisor weights on $l$ are harmless by truncation. For a block
$l\asymp Q$ the unweighted discrepancy for each $l$ is bounded trivially
by $O(X(1+\log L)/Q)$ for bounded semiprime weights. The divisor
moment bound therefore pays for weights above $L^C$ with arbitrary
log saving by taking $C$ large. Below it use the corollary with
increased saving.

It remains to consider $p>X^{0.13}$. Put $m=pq$ as in Section 1.
Work on product scales $x\asymp X/L^{O(1)}$ up to $X$, with $m\asymp x$.
Let $Z_*=\exp((\log x)^{0.9})$ and $R_*(v)=\mathbf1_{P^-(v)>Z_*}$
including $R_*(1)=1$. On both slots replace the prime log weight
by $R_*\Lambda$ and use the exact identity
$$
 R_*\Lambda=(R_*\mu)*(R_*\log).
$$
The extra prime powers affect only $O(X^{1-0.065}L^{O(1)})$ products
by summing reciprocals of prime powers of exponent at least two
above $X^{0.13}$. Divisor weights preserve a power saving.
We now have four variables
$$
 p=a i,\quad q=b j,\quad
 \mu(a)\mu(b)\log i\log j\,R_*(aibj)/L^2 .
$$
Here $p,q$ denote slots before summing the convolution, with the original
interval restrictions and the original sign on the first slot.

For clarity on separation, one may first divide the two slots into
boxes of relative width $L^{-C_1}$, respecting the fixed prime cuts.
The $q\ge p$ test is automatic for large $X$ on this range.
Take $x$ to be the product of their lower endpoints, so $Z_*$ is
fixed before expanding the convolutions. Subdivide the four factors
at finer precision, respecting the cutoff $x^{0.12}$ below.
Each family of boxes costs a fixed power of $L$. Boundary strips at
a product endpoint $v$ have length $O(vL^{-C_1}+1)$. For the original
slots these strips have $v\gg X^{0.13}$, and for $m$ they have
$v\gg X/L^{20}$. Counting their multiples up to $X$ gives
$O(XL^{-C_1}+X^{1-0.13})$ per slot endpoint before divisor weights
when $v\gg X^{0.13}$ and the other slot is unrestricted.
At internal subdivision endpoints **do not** discard a strip for
each of the $L^{C_1}$ adjacent boxes at that same precision.
Use a finer precision $L^{-C_2}$ for the four factors, with
$C_2$ arbitrarily large after $C_1$. Endpoint errors are negligible
by the preceding moment argument. Logs may be frozen on these
boxes, or separated using $\log(m\pm2)=\log m+O(1/m)$.
Only fixed log powers of saving are needed.

## 5. Two small Möbius variables

When $a,b\le x^{0.12}$, expand the sieves on $i,j$ by
$R_*(i)=\sum_{v\mid i,\ P^+(v)\le Z_*}\mu(v)$, and likewise with
$w\mid j$. Truncate each at $x^{0.001}$. The preceding Rankin and
moment argument with exponent $1/\log Z_*$ gives a tail bounded by
$\exp(-0.001(\log x)^{0.1})$ times fixed log powers in relative terms.
Keep the restrictions on $a,b$.

For each $l=[s,d]$, if $(abvw,l)>1$ both sides of the comparison
vanish. Otherwise we need the discrepancy of $i'j'\equiv c\bmod l$
in a rectangle, with $i=vi'$, $j=wj'$ and $c$ a unit. It is
$\ll l^{1/2}\tau(l)^{O(1)}\log^2(2l)$, uniformly in the side lengths.
Indeed subtract the uniform measure on pairs of units with the
same total mass as the modular hyperbola. In the two finite Fourier
expansions every frequency with either coordinate zero cancels by
the uniform marginals. The others have coefficients bounded by the
Weil bound $\tau(l)\sqrt{l(h_1,h_2,l)}$ for the complete Kloosterman
sum and the product of the Ramanujan sums divided by $\varphi(l)$.
Use $(h_i,l)$ for the latter sums and sum the rectangle coefficients
$\ll1/|h_i|$ for centered nonzero frequencies. Grouping by divisors
of $l$ gives the asserted bound.

There are at most $x^{0.242}$ choices of $a,b,v,w$. Summing over
$d\le D$, $s\le W$ costs at most $X^{3/4+o(1)}$ including the square
root. Thus the discrepancy is $O(X^{0.992+o(1)})$ before normalization.
This part uses no new bilinear input.

## 6. One large Möbius variable

Choose the first of $a,b$ exceeding $x^{0.12}$, calling it $r$.
Write the product of the other three variables as $t$. It contains
the entire opposite slot, so the two dyadic lengths are both
$\ge x^{0.115}$ for large $X$. The coefficient of $r$ is
$\mu(r)R_*(r)$ on a subinterval, and the coefficient of $t$ is
supported on $Z_*$-sifted integers and bounded by $\tau_3(t)$
after scaling out the logs. The principal part is negligible on
its own. Use [Hughes, Lemma 30](https://arxiv.org/pdf/2612.15815#page=30)
with the trivial character on the $r$ interval. Excluding $r$ sharing
a prime with $l$ costs $\ll (|I|/Z_*+1)O(L)$ on an interval $I$,
since these primes exceed $Z_*$. The log savings absorb the sum of
the principal modulus weights and the subdivision.

### The parameter change

For the actual sum I use the following version of the argument of
[Hughes, §§8–9](https://arxiv.org/pdf/2612.15815#page=28). In Theorem 28
take $c=2$, $\vartheta=1/4$, $\kappa=1/10$, and in the first
coefficient take the smooth part equal to one, with zero weight on
all other smooth parts. Replace the lower bound $x^{1/6}$ on both
lengths by $x^{0.115}$, and the rough-part cutoff $U=x^{1/5}$ by
$x^{0.12}$. The resulting assertion, for fixed shift $\nu=\pm2$, is
$$
 \sum_{rt+\nu=Ah}
 \mu(r)R_*(r)\mathbf1_{r\in I}\,\beta(t)\,\xi(A)\,\gamma(h)
                         \ll x(\log x)^{-D_*}.                \tag{8}
$$
Here $I$ lies above $x^{0.12}$ in the first dyadic block, $\beta$ is
as above truncated at a fixed log power, $A$ consists of one prime
from each of $k$ selected intervals, $\xi$ is a product of bounded
prime weights, and $|\gamma|\le1$. For any prescribed log saving
and log bound, $k$ is fixed sufficiently large as in that theorem.
These are the changes in the proof.

1. In [Lemma 32](https://arxiv.org/pdf/2612.15815#page=34) the
   determinant count from Lemma 35 now saves $x^{-0.115/100}$
   instead of $x^{-1/600}$. The number of cubes is still
   $O(x^{1/1200})$. Since
   $0.115/100-1/1200>1/3600$, the boundary estimate
   $x^{-1/3600+o(1)}$ and the final $c_1=1/4000$ are unchanged.
   The auxiliary path and congruence factors are $x^{o(1)}$.
2. In [Lemma 34](https://arxiv.org/pdf/2612.15815#page=38) use
   Lemma 33 with $\delta=0.115$, $C_0=2$. With its new $c_z>0$,
   take $C_\flat$ large enough that
   $(2A_s+2)/C_\flat\le0.115c_z$. This gives the same bound
   $|\mathcal I|(N')^{-c_z}\le1$ in the separated-point argument.
   Increase the corresponding requirement in Remark 39. The chosen
   start $L^{0.05}$ exceeds every fixed $C_\flat\log\log x$
   eventually and is below $(\log x)^\kappa$. All our intervals
   occur in the longer list allowed there.
3. In the [major-arc estimate (8.15)](https://arxiv.org/pdf/2612.15815#page=37)
   the appeal to Lemma 30 requires the rough summation length
   to exceed a fixed power of $x$. Here the smooth part equals
   one and the length parameter is $\gg x^{0.12}$, so take
   $\delta=0.11$. No change to $Z_*$ is needed. The remaining
   norm bounds use the product of the two lengths $\asymp x$
   and the subpower sizes (U1)–(U3) of the amplifier.

The preprint's Lean verification covers its own formal statements.
The changes above and this application require a separate check.

### Putting the divisor sum into (8)

At this step use the **original** marked indicator, undoing the
truncation in $s$ with the same negligible error as in Section 4.
Ignore $n$ divisible by a squared interval prime, at cost smaller
than any log power by the bound $\sum_{p>\exp(L^{0.05})}X/p^2$
and divisor moments. Select the first $k$ occupied intervals of $n$.
Extract one prime from each as $A$, writing $n=Ah$. For this fixed
choice of intervals the reciprocal multiplicity is
$\prod_{i\ {\rm selected}}(1+\omega_i(h))^{-1}$, with $\omega_i$
counting distinct interval primes. All intervening empty-interval
requirements are on $h$ alone. The decomposition can be extended
back to the squared-prime exceptions with the same bound.

For each subset of the selected slots, let $c'$ be their product.
Every $d\mid n$ has a unique representation $d=c'b'$ with $b'\mid h$
for a fixed extraction, and
$$
 k_n(c'b')=\mu(c')\left(k_n(b')-
                  \mu(b')\sum_{p\mid c'} b_n(p)\right).
$$
This follows by splitting the marked prime in the convolution and
uses $(A,h)=1$. The sign $\mu(c')$ is fixed by the subset.
Use one Fourier integral to separate the single condition $c'b'\le D$.
This keeps the log power independent of $k$. The transition region
$|d-D|\ll DL^{-C_3}$ affects at most $O(XL^{-C_3}+X/D)$ integers
before divisor weights.

Smooth $\mathbf1_{\log(c'b'/D)\le0}$ across a strip of width
$L^{-C_3}$ and cut off smoothly below $-2L$. Its Fourier transform
has $L^1$ norm $O_{C_3}(\log L)$ by the bounds
$O(L)$, $O(1/|v|)$ and $O(L^{C_3}/|v|^2)$.
Each frequency contributes the product $(c')^{iv}(b')^{iv}D^{-iv}$.
The logs in $b_n$ separate since $\log n=\log A+\log h$.
After expanding the sums of logs, each selected prime carries a
bounded weight after normalization. Sum over $b'\mid h$ inside
$\gamma(h)$, which now costs at most a constant times $\tau(h)$.

Finally truncate $\tau(h)$ and $\tau_3(t)$ at sufficiently large
fixed log powers. This costs $o(X/L^2)$ by divisor moments since
$h\mid n$, $t\mid m$, and the total multiplicity at a pair is
bounded by a fixed divisor power independently of $k$. Apply (8)
after rescaling. The number of selected interval sets is
$O_k((1+\log L)^k)=L^{o(1)}$ for fixed $k$. The $2^k$ subsets
and polynomially many log terms in $k$ are constants. Thus the log
saving and the truncation powers can be fixed **before** choosing $k$.
This gives (7) using the stated adaptation.

### A larger saving in the boundary estimate

The exponent $0.0375$ in Section 3 can be increased. Fix $0<\sigma<1/2$.
Choose $c\ge2$ and $0<a_0<b_0<1/2$ so that
$$
             \delta=(b_0-a_0)\frac{\log c}{\log(8c)}>\sigma.
$$
This is possible since the ratio tends to one. Use $w_1=L^{a_0}$,
$w_{i+1}=8cw_i$, intervals $(\exp(w_i),\exp(cw_i)]$ and stop at
$cw_i\le L^{b_0}$. Choose $b_0<\vartheta<1/2$ and take $a_0$
sufficiently small that some
$a_0<\kappa<\min(\vartheta,(1-2\vartheta)/3)$ is available.

For any fixed $k$, the upper sieve now gives the unmarked fraction
$\ll_k L^{-\delta}(1+\log L)^{k-1}$, since each excluded interval
contributes $\exp(-\log c+O(1/w_i))$. In particular, unconditionally,
$$
 \left\langle |u_*(m)|\mathbf1_{\mathcal G}(n)
    \mathbf1_{\rm unmarked}(n)
    \sum_{\substack{d\mid r\\d>D}}|k_n(d)|\right\rangle
                          \ll_{\sigma,k} L^{-\sigma}.
$$
Here take $\exp(L^{0.6})$ as the lower prime cutoff in $u_*$
and as $W$ in Section 4. In (5) use the new interval prime bound
$\exp(L^{b_0})$. The proof only needs $W=X^{o(1)}$, the local
prime bound below $W$, and the Rankin tail in Section 4, now
$\exp(-L^{0.6-b_0})L^{O(1)}$. In Sections 4–6 take
$Z_*=\exp((\log x)^{1-\kappa})$. The tail exponent in Section 5
changes from $0.1$ to $\kappa$, still enough for any fixed log saving.
The determinant and length inequalities in Section 6 are unchanged.
Thus (6) holds with these choices, and the same proposed extension
of the bilinear argument would again give (7) for sufficiently large
fixed $k$. The saving $L^{-\sigma}$ here is for the unmarked tail
alone. It is not a rate for the total error in (6).

## 7. The estimate still needed

With $J,H_0,K,S$ as in
[the original test](LARGE_DIVISOR.md#6-the-signed-target-and-verification),
equation (6) makes that test equivalent, up to $o(1)$ along the same
sequence, to
$$
 J-2H_0-16K-S+16(Z_{\rm few}+\Pi_{\rm many})
                         \le 1.361138+o(1).                   \tag{9}
$$
With the parameter adaptation in Section 6 the outstanding bound is
$$
 \boxed{Z_{\rm few}\le
       (1.361138-J+2H_0+16K+S)/16+o(1).}                      \tag{10}
$$
In this version the signed contribution of the large-prime class
to $R$ is the **negative** of the original contribution of
$\mathcal B$ to $R$, minus $2Z_{\rm few}$, up to $o(1)$.
Only the sum over the two classes has been evaluated this way.

The scarcity estimate for unmarked $d$ in Section 3 used a second
prime $P$ to obtain two sieve factors. There is no such prime in
$Z_{\rm few}$. Even a density saving close to $L^{-1/2}$ among
integers leaves a gap to the normalization $X/L^2$ when combined
with the anchor density of order $1/L$. Nor does $P_D$ have a
fixed sign. For example,
at $X=10^6$ use the diagnostic cut $D=\lfloor\sqrt n/2\rfloor$.
Both of the following actual anchors have positive $u$.

| $m$ | $n=m+2$ | $P_D(n)$ |
|---|---|---:|
| $97\cdot1447$ | $3\cdot13\cdot59\cdot61$ | $-0.123790$ |
| $227\cdot619$ | $5\cdot157\cdot179$ | $0.447588$ |

In the first row the divisors $3\cdot13$, $3\cdot59$ and
$3\cdot61$ subtract more than the four singletons contribute.
These examples illustrate the sign issue at a finite cutoff. They
are not counterexamples to (10). A further estimate must retain
the dependence on the sign of the anchor and on the counts in $J$.

The [next calculation](SHORT_PAIRS.md) groups the three- and
four-factor terms by a common long semiprime divisor. It proves
sharp inequalities for the two local weights and bounds the
error in a comparison using the closest two prime factors.
Equation (10) remains open.

### Checks

[BalancedTransfer.lean](BitstringSieve/BalancedTransfer.lean)
proves inversion, the identification of the short divisors for $Pr$,
the boundary restriction, the signed identity and the real comparison
with explicit errors. The analytic input to the comparison is
hypothetical in Lean. Neither (7) nor (10) is certified by the build.

[The Python check](checks/balanced_transfer.py) enumerates $t e\mid n$
with $t$ prime and $e$ squarefree for the projection, independently of
the original two Möbius sums. It checks (2) and (3) and the finite
version of the split used in (6), including the unmarked tail.
It uses three small test intervals for that split so the marked
set is nonempty. Trial division independently checks the projection
on all odd integers from 3 through 4999.

For comparison with the previous note the table uses the **original**
$u$ and endpoints and the same finite singular series. The subscripts
$f,h$ use $\lfloor\sqrt n\rfloor,\lfloor\sqrt n/2\rfloor$, respectively,
$\Delta_f=2\Pi_f-\langle uH_-\rangle$ and
$E=2Q_\square+\langle u\rho\rangle$. These diagnostic cuts allow a
nontrivial divisor sum at small $X$. They do not model the asymptotic
choice of $B$.

| $X$ | $R_{\mathcal G}$ | $R_{\mathcal B}$ | $Z_f$ | $\Delta_f$ | $E$ | $T_h$ |
|---:|---:|---:|---:|---:|---:|---:|
| $10^5$ | 0.0024174 | −0.0042201 | −0.0021115 | −0.0133973 | 0.0073717 | −0.0006028 |
| $10^6$ | 0.0034185 | −0.0029502 | −0.0062180 | −0.0183233 | 0.0063555 | 0.0001430 |
| $10^7$ | 0.0025403 | −0.0023929 | −0.0053081 | −0.0154295 | 0.0049606 | 0.0005137 |
| $10^8$ | 0.0025067 | −0.0023846 | −0.0037410 | −0.0116749 | 0.0043150 | 0.0003284 |

At $10^8$ the two observed contributions nearly cancel, but
$\Delta_f$ and $E$ each exceed $|R|$ in magnitude.
Dropping the finite corrections would give a misleading comparison.

~~~sh
python checks/balanced_transfer.py 100000 1000000 10000000 100000000
~~~
