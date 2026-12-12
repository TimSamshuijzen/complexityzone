# Jacobi phases in the maximal conductor triple

The [equal-conductor calculation](EQUAL_CONDUCTOR.md#51-consequences-for-the-original-discrepancy)
isolated $d=e=W/2$, $t=W/6$. Here we keep the coefficients of
that block fixed and vary the power of its normalized Jacobi phase.

**Only the first power can contribute at the scale of the original
problem.** For every other fixed integer power, including zero and
negative powers, the weighted sum saves every fixed power of $\log X$
relative to $X$ under the spacing conditions below. In fact one can change the
power independently at each prime, provided the product of primes
where it changes is sufficiently large.

Two consequences help interpret this result.

* In any fixed Laurent polynomial of the phase, only the coefficient
  of $z^1$ survives at the target scale. In particular replacing
  $z$ by either $\cos\theta$ or $i\sin\theta$, where $z=e^{i\theta}$,
  keeps half the original answer up to an arbitrarily small log error.
* Split the primes into two sufficiently large groups and do this
  independently in each. All four terms then carry a quarter each.
  The same principle holds for more groups.

These statements concern **complex weighted sums**. They do not
assert ordinary equidistribution of a probability measure. Nor do
they supply the missing estimate on the first power. Section 6.3
explains the obstruction. The analytic estimates here are on paper.

## 1. Keeping the weights fixed

Use the [same counts and signs](EQUAL_CONDUCTOR.md#1-counts-characters-and-scale).
In brief $X=P^2$, $P=p_N$, $L=\log X$, and $L^{-A}\le1-\alpha\le1/10$
for fixed $A>0$. For $3\le n<N$ take $p_n^2\le a+2<p_{n+1}^2$.
The composite $c$ is $a$ for CP and $a+2$ for PC. The indicator
$f(c)$ requires a composite with least prime factor above $p_n^\alpha$.
Use $h=2$ for CP and $h=-2$ for PC. The tests $G(b)$ on odd
partners are the prime indicator $M$, the score $2\log r/\log b$
for $b=rs$ with primes $r<s$ in $D$, and the same score on
coprime whole prime powers $r<s$ in $E$. Use zero off the specified
support. Write
$$
 C(v)=\sum_c f(c)G(c+v),\qquad
 Z=\mathfrak S\sum_{f(c)=1}1/\log(c+h)
 \asymp (1-\alpha)X/L^2,\quad
 \mathfrak S=2\prod_{p>2}(1-(p-1)^{-2}).
$$
The desired limit for $C(h)/Z$ is $\gamma=1$ for $M$ and
$\gamma=2\log2$ for $D,E$.

### 1.1 Resolution and scope

The result for **conjugating phases** works with the two
[previous conventions](EQUAL_CONDUCTOR.md#5-one-block-with-three-specified-conductors).
Put $D_0=\exp(10L/\log L)$. Either take the entire sample with
the first primorial at least $XD_0$, or the first primorial at
least $X$ and intervals of length $\lfloor X/D_0\rfloor$.
Section 4 proves the sign-change bound at these resolutions.

For the theorem about **all integer powers**, put
$D_X=\exp(L/\sqrt{\log L})=X^{o(1)}$. Use either of the
following more separated versions.

1. Keep the first primorial $W\ge X$ and split $[0,X)$ into
   consecutive intervals of length $\lfloor\sqrt X/D_X\rfloor$
   with a possible short last piece.
2. Keep the entire interval $[0,X)$ and use the first primorial
   $W\ge X^2 D_X^2$. This uses a larger modulus than the
   earlier study.

With a partition, pair the two sequences only inside the same
interval and sum over intervals. Changing the partition or the
primorial changes the individual block values. In each comparison
use the same choices at every shift and power.

Write $Q=W/6$ and $H$ for the maximum interval length. Thus $Q$
is the product of all primes from 5 through the last prime of $W$.
That prime is asymptotic to $L$ in version 1 and $2L$ in version 2.
In the two all-power versions we have
$$
 H/\sqrt Q\le \sqrt6/D_X,\qquad
 K^{\omega(W)}=D_X^{o(1)}\quad\text{for every fixed }K>1.       \tag{1}
$$
This uses the prime number theorem. The square root in (1)
accounts for the $p^{-1/2}$ local estimate in Section 3.

For both versions the original first-power reduction remains valid.
Here are the changes needed in [the proof by local weights](EQUAL_CONDUCTOR.md#5-one-block-with-three-specified-conductors).
The absolute unmatched-pair bound $4XH\,41^{\omega(W)}/W$ is
negligible to every log order by (1). At shifts $h$ and $h\ell$,
$X^{1/3}<\ell\le2X^{1/3}$, the total number of possible boundary
crossings is $O((1+X/H)X^{1/3})\le X^{5/6+o(1)}$. The bound for
matched pairs having a nonunit partner uses only the sieve for
the actual shift in [Section 3.2 there](EQUAL_CONDUCTOR.md#32-a-uniform-sieve-bound-for-the-smaller-divisors).
It still costs $O_A(Z\log L/L)$ since the excluded primes reach
at most $O(L)$. The weight asymptotic uses the logarithm of the
last prime, asymptotic to $\log L$ in either case.

### 1.2 The phase and the twist

Sum over multiplicative characters $\chi,\psi\bmod W$ of conductors
$W/2,W/2$ whose product has conductor $Q$. Extend characters by
zero off the units. Locally at $p\mid Q$, $\chi_p,\psi_p,\chi_p\psi_p$
are all nonprincipal. At 3 the two local characters are the unique
nonprincipal character, hence inverses. At 2 all characters are
trivial. Define
$$
 J_{p,h}(\chi_p,\psi_p)=\sum_{v\bmod p}\chi_p(v)\psi_p(v+h),
 \qquad z_p=J_{p,h}/\sqrt p\quad(p\mid Q).
$$
For $p\mid Q$, $|z_p|=1$. At 3 put $z_3=-1$, the actual value
of the shifted inverse-character sum. Set $z=\prod_{2<p\mid W}z_p$.
The complete shifted Jacobi sum is $\sqrt Q\,z$.

In each interval $I$ use coefficients
$$
 F_I(\chi)=\sum_{x\in I}f(x)\overline{\chi(x)},\qquad
 G_I(\psi)=\sum_{y\in I}G(y)\overline{\psi(y)} .
$$
For any unit $u\bmod W$ and $r\in\mathbb Z$ define
$$
 M_r(u)=\frac{\sqrt Q}{\varphi(W)^2}
     \sum_I\sum_{\chi,\psi} F_I(\chi)G_I(\psi)
                 (\chi\psi)(u)\, z^r.                       \tag{2}
$$
The character conditions are exactly those above. A change of
variable gives $J_{p,uh}=(\chi_p\psi_p)(u)J_{p,h}$, so
$M_1(u)=J_{\rm top}(uh)$ in the previous notation. The twist
$(\chi\psi)(u)$ stays fixed as $r$ changes. Raising the twist
itself to the $r$-th power would test a different quantity.

Let $\Delta M_r=M_r(1)-\mathbb E_\ell M_r(\ell)$, with the
average over primes $X^{1/3}<\ell\le2X^{1/3}$. They are units
modulo $W$ for large $X$. The previous result says
$$
 \Delta M_1=w_{\rm top}(W)\big(C(h)-\mathbb E_\ell C(h\ell)\big)
                   + O_A(Z\log L/L),\quad
 w_{\rm top}(W)=\frac14\prod_{p\mid Q}\left(1-\frac{p+1}{(p-1)^2}\right)
        \asymp\frac1{\log L}.                                \tag{3}
$$
By [the mean over prime shifts](SHORT_SHIFTS.md#1-count-hits-at-a-fixed-partner),
the prediction $C(h)/Z\to\gamma$ is equivalent to
$\Delta M_1=o(Z/\log L)$.

## 2. Phase-power estimates

Replace $z^r$ in (2) by $\prod_{2<p\mid W}z_p^{r_p}$ and denote
the answer by $M_{\mathbf r}(u)$. Let $B\ge1$ be fixed and
$|r_p|\le B$. For either **all-power** version in Section 1.1,
$$
 \boxed{\quad
 \prod_{\substack{p\mid Q\\r_p\ne1}}p\ \ge D_X^{10}
 \quad\Longrightarrow\quad
 |M_{\mathbf r}(u)|\ll_B X D_X^{-1/10} .\quad}                \tag{4}
$$
This holds for $u=1$ and the comparison primes $\ell$. It even
holds with absolute values taken on the paired **residue kernel**
after summing the characters locally. Version 1 allows arbitrary
units $u$ and arbitrary input sequences bounded by one. Version 2
allows positive odd units $u\le 2X^{1/3}$ and the same bounded
inputs with $f(u)=0$. This last condition is automatic here
since the trial member is composite. It avoids a point mass for
the zeroth power. The number 10 is a sufficient constant.

For a fixed $r\ne1$, the product in (4) is $Q$, so for every
fixed $J>0$,
$$
 \sup_{\text{allowed }u}|M_r(u)|\ll_{r,J} X L^{-J}.
                                                               \tag{5}
$$
The same upper bound holds for the difference $\Delta M_r$.
This also covers the conjugate power $r=-1$ even though the
coefficient vectors can be complex. The distinction between
$+1$ and $-1$ is important.

## 3. Local formulas

Fix $p\mid Q$, $n=p-1$, and take nonzero $x,y\bmod p$.
For this section suppress $p$ on characters. Write
$$
 K_{p,r}(x,y)=\frac{\sqrt p}{n^2}
   \sum_{\substack{\chi\ne1,\ \psi\ne1\\\chi\psi\ne1}}
       \overline{\chi(x)\psi(y)}
       \left(\frac{J_{p,h}(\chi,\psi)}{\sqrt p}\right)^r .
$$
For the twist $u$ evaluate this kernel at $(x/u,y/u)$.
By the Chinese remainder theorem the paired kernel in (2) is
the product of these entries times
$(-1)^{r_3}\chi_3(x)\chi_3(y)/4$ on units, zero otherwise.
Conjugate character pairs make all the entries real. In particular
$$
 K_{p,-r}(x,y)=\overline{K_{p,r}(x^{-1},y^{-1})}.
                                                               \tag{6}
$$

### 3.1 Zero, forward and reverse

Removing the three sets $\chi=1$, $\psi=1$, $\chi\psi=1$
from the complete character table gives
$$
 K_{p,0}(x,y)=\sqrt p\left(
  \mathbf1_{x=y=1}
  -\frac{\mathbf1_{x=1}+\mathbf1_{y=1}+\mathbf1_{x=y}}n
  +\frac2{n^2}\right).
$$
The [matching and inverse formulas](EQUAL_CONDUCTOR.md#21-separating-the-inverse-characters)
give
$$
 K_{p,1}(x,y)=\mathbf1_{y=x+h}
 +\frac{\mathbf1_{x=-h}+\mathbf1_{y=h}+\mathbf1_{x=y}}n
 -\frac{p+1}{n^2}.                                         \tag{7}
$$
Consequently the leading indicators after twisting are
$$
 \begin{array}{ll}
 r=1 : & y=x+uh,\\
 r=-1 : & (u+hx)(u-hy)=u^2 .
 \end{array}                                                \tag{8}
$$
Each has pointwise error $O(1/p)$ in its kernel. The second is
a modular hyperbola, obtained by clearing denominators in
$u/x+h=u/y$. This difference in geometry is enough to separate
the two powers in the global estimate.

### 3.2 The square is elementary

Let $\left(\frac{\cdot}{p}\right)$ be the Legendre symbol, zero at
zero. Put $D=(y-x-h^2)^2-4h^2x$. Then
$$
 \boxed{\sqrt p\,K_{p,2}(x,y)=
 \left(\frac Dp\right)+\frac{2p}{n^2}
  -\frac{\mathbf1_{x=h^2}+\mathbf1_{y=h^2}+\mathbf1_{x=y}}n .} \tag{9}
$$
Indeed, before excluding characters the squared shifted sum counts
ordered solutions of $ab=x$, $(a+h)(b+h)=y$. One has
$D=h^2(a-b)^2$. Conversely each root $s^2=D$ recovers precisely
one ordered pair
$$
 (a,b)=\left(\frac{y-x-h^2+s}{2h},\frac{y-x-h^2-s}{2h}\right).
$$
Thus the complete answer for $\sqrt p\,K_{p,2}$ is
$1+\left(\frac Dp\right)$. The principal pair contributes
$(n-1)^2/n^2$. The three remaining excluded families contribute
$(n\mathbf1_{x=h^2}-1)/n^2$, $(n\mathbf1_{y=h^2}-1)/n^2$ and
$(n\mathbf1_{x=y}-1)/n^2$. This gives (9).

In particular the bound for this power is $O(p^{-1/2})$.

### 3.3 Higher powers and the cubic exception

For $r\ge2$ write $e_p(a)=\exp(2\pi i a/p)$,
$\tau(\chi)=\sum_a\chi(a)e_p(a)$ and define
$$
 {\rm Kl}_r(s)=p^{-(r-1)/2}
       \sum_{\substack{a_1\cdots a_r=s\\a_i\ne0}}
                e_p(a_1+\cdots+a_r).
$$
A conventional constant sign on this Kloosterman sum is omitted
consistently here. Substituting $v=-hw$ in the shifted Jacobi sum
and using the Gauss product formula gives on the allowed characters
$$
 z_p=\chi(-h)\psi(h)
       \frac{\tau(\chi)\tau(\psi)\overline{\tau(\chi\psi)}}{p^{3/2}}.
                                                               \tag{10}
$$
Indeed the ordinary Jacobi sum times $\tau(\chi\psi)$ is
$\tau(\chi)\tau(\psi)$, and each nonprincipal Gauss sum has
modulus $\sqrt p$. Both facts follow by character orthogonality.

Extend the right side of (10) as a surrogate to all character
pairs. The excluded $O(p)$ pairs have surrogate modulus at most
$p^{-1/2}$ since $\tau(1)=-1$. They cost $O(p^{-(r+1)/2})$ in
the normalized kernel. Expand the powers of the three Gauss sums
by grouping the $r$ variables according to their product.
Orthogonality in the two characters now gives
$$
 K_{p,r}(x,y)=\frac1p\sum_{s\ne0}
       {\rm Kl}_r(as){\rm Kl}_r(bs)\overline{{\rm Kl}_r(s)}
       +O(p^{-(r+1)/2}),\qquad
 a=\frac{x}{(-h)^r},\quad b=\frac{y}{h^r}.                 \tag{11}
$$
The factor is $\sqrt p\,p^{-3r/2}p^{3(r-1)/2}=1/p$.
A square-root bound for the sum in (11) thus gives a kernel
of size $O_r(1/\sqrt p)$.

Apply [Fouvry, Kowalski and Michel, Corollaries 3.3–3.4](https://arxiv.org/pdf/1405.2293#page=18)
to the three dilations of the variable, without an additive twist.
For even $r$ at least one of the three dilations occurs an odd
number of times, so the even-rank criterion holds. For odd $r$,
conjugation changes $s$ to $-s$. Group $a,b,-1$ by equality
up to sign. A singleton class suffices for the odd-rank criterion.
If all three are in one class, the signed multiplicity difference
is $\pm1$ or $\pm3$. It can be divisible by $r\ge3$ only for
$r=3$ with all three equal. Thus the sole possible exception is
$$
 r=3,\qquad a=b=-1,\qquad (x,y)=(h^3,-h^3).
$$
Here a trivial bounded kernel suffices, for example by the
pointwise hyper-Kloosterman bound $|{\rm Kl}_3|\le3$ in (11).
The convention at $s=0$ changes the complete sum by at most a
bounded amount. For negative powers use (6). In all,
$$
 |K_{p,r}(x,y)|\ll_B p^{-1/2}
       +\mathbf1_{\{|r|=3,\ (x,y)=(h^r,-h^r)\}}
          \qquad(2\le |r|\le B).                            \tag{12}
$$
Negative powers of $h$ here are in the field. After twisting by
$u$ the exceptional pair is $(u h^r,-u h^r)$. Its coordinates
still add to zero. This last fact will matter at large moduli.

## 4. Conjugating groups at the earlier resolution

First use only forward and inverse powers at $p\mid Q$. Write
$q_+$ and $q_-$ for the products of the primes of each kind.
For **either previous convention** with $D_0$ in Section 1.1,
if $q_-\ge X^\epsilon$ for any fixed $\epsilon>0$, then
$$
 |M_{\mathbf r}(u)|\ll_{\epsilon,J} XL^{-J}
       \quad\text{for every fixed }J.                       \tag{13}
$$
This is uniform in $u$ and uses only the bound one on the inputs.
It includes reversing the entire phase. We give details because it
shows how the inverse power differs from the original one even
without shortening the intervals further.

By (7)–(8), each absolute local entry is at most the graph
indicator plus $8/p$. Expanding the product leaves conditions
$$
 y=x+uh\bmod a,\qquad (u+hx)(u-hy)=u^2\bmod b,
       \qquad a\mid q_+,\quad b\mid q_- .                  \tag{14}
$$
Their coefficient is $8^{\omega(Q/(ab))}ab/Q$. Put $m=ab$.
For the count of such pairs in the same interval one can drop
the unit conditions and use $0\le x<X$, $|k|=|y-x|\le H$.
We claim that this count is at most
$$
 \frac{3XH}{m}+O\left(X^{o(1)}\frac{X+m}{\sqrt b}\right).
                                                               \tag{15}
$$

To see this, complete the two interval indicators in $(x,k)$
modulo $m$ by additive Fourier inversion. At frequency $(j,l)$
the phase is $(j-l)x+ly$ up to the factor $1/m$.
At the linear primes the sum is bounded by the prime itself.
At an inverse prime change variables to $v=u+hx$ so that
$u-hy=u^2/v$. The resulting sum is a Kloosterman sum up to a
constant phase. For nonzero coefficients apply
[Weil's bound, stated in Harcos, Theorem 1](https://users.renyi.hu/~gharcos/weil.pdf#page=1).
With one zero coefficient the magnitude is 1, and with both zero
it is $p-1$. The Chinese remainder theorem thus bounds the complete
sum by
$$
 a\,2^{\omega(b)}\sqrt b\,\gcd(j,l,b)^{1/2}.
$$
The zero frequency contributes at most $3XH/m$. For the others
use $\gcd(j,l,b)^{1/2}\le\sum_{d\mid(j,l,b)}\sqrt d$.
On nonzero frequencies divisible by $d$, an interval transform
has total absolute mass $\ll(m/d)\log(2m)$ by the geometric sum.
The zero-frequency sizes of the two intervals are at most $X$
and $3H$. After excluding the pair of zero frequencies, the sum
of the products with the gcd weight is at most
$$
 \ll \sum_{d\mid b}\sqrt d\left(
       Xm\log(2m)/d + m^2\log^2(2m)/d^2\right)
 \ll X^{o(1)}m(X+m).
$$
Multiplying by the complete sum bound without its gcd factor and
dividing by $m^2$ proves (15), also trivially when $m=1$.

After summation in (14) the first part of (15) costs at most
$3XH\,9^{\omega(Q)}/Q$. Since $H/Q\le6/D_0$ and
$\omega(Q)\sim L/\log L$, this saves every log power. For the
second part use
$$
 \frac{ab}{Q\sqrt b}\le\frac1{\sqrt{q_-}}.
$$
Since $m\le Q=X^{1+o(1)}$, the total error is at most
$X^{1+o(1)}/\sqrt{q_-}$. This proves (13).

## 5. Proof for mixed integer powers

Return to the two all-power versions. Write $q_0,q_+,q_-,q_2$
for the products of primes of $Q$ with respective powers $0,1,-1$
and $|r_p|\ge2$. Empty products are 1. Write $D=D_X$ in this
section and set $N=q_+q_-=Q/(q_0q_2)$. The hypothesis in (4) is
$q_0q_-q_2\ge D^{10}$. Factors of the form $K_B^{\omega(W)}$,
the number of divisors of $W$, and fixed log powers are all
$D^{o(1)}$. We bound the sum of absolute kernel entries for
pairs inside the same interval.

### 5.1 When $q_0q_2\ge D^{1/2}$

For fixed $x$, first sum over $y$ modulo $q_0N$. At the
two graph powers, the absolute row sums are bounded by a constant.
At a zeroth power the row sum from Section 3.1 is
$\ll p^{-1/2}(1+p\mathbf1_{x=u\bmod p})$.
Expanding the product of these bounds over the zeroth powers
gives a sum over $d\mid q_0$ with multiplier
$d\,\mathbf1_{x=u\bmod d}/\sqrt{q_0}$. Each residue of $y$
modulo $q_0N$ can occur at most $1+H/(q_0N)$ times for this $x$.

For the other primes use (12) **pointwise**, before summing in
$y$. Expand the exceptional factors over $j\mid q_2$ with
multiplier $\sqrt j/\sqrt{q_2}$. An exception at every prime of
$j$ requires one specified class $x=x_j\bmod j$ and also
$j\mid x+y$. Terms that cannot occur may be omitted. Since $x,y$
are positive units below $X$, $j\le2X$. Drop the remaining
restriction on $y$ after these observations. The condition on
$x$ combines with $x=u\bmod d$ into one class modulo $dj$.

In version 1 we have $d\le Q\ll XL$. In version 2 a term with
$x=u$ has zero input weight and $1\le u<X$, so we may take
$d\le X$. Thus the bound on the sum of absolute contributions is
$$
 \begin{aligned}
 &\ll D^{o(1)}
 \frac{1+H/(q_0N)}{\sqrt{q_0q_2}}
 \sum_{\substack{d\mid q_0,\ d\ll XL\\j\mid q_2,\ j\le2X}}
     d\sqrt j\left(\frac{X}{dj}+1\right)\\
 &\ll D^{o(1)}
 \frac{1+H/(q_0N)}{\sqrt{q_0q_2}}
 \big(X+\min(q_0,XL)\sqrt{\min(q_2,2X)}\big).              \tag{16}
 \end{aligned}
$$
In the last line the $X$ term contributes at most
$D^{o(1)}X(D^{-1/4}+H/\sqrt Q)$, since $Q=q_0q_2N$.
The term with the two minima contributes
$\ll D^{o(1)}(\sqrt{XL}+H\sqrt{2X}/\sqrt{QN})$.
Use (1) to obtain (4). In particular no bounded row sum has
been assumed for the higher-rank Kloosterman kernels.

### 5.2 When $q_0q_2<D^{1/2}$

Now $q_-\ge D^9$. Bound all entries at zeroth and higher powers
by their suprema, together costing at most $D^{1/4+o(1)}$.
Expand the two graph types as in (14) with coefficient
$\le D^{o(1)}ab/N$. For each $a\mid q_+$ and $b\mid q_-$
there are at most $1+2H/a$ displacements $k=y-x$ satisfying
the linear condition. For fixed $k$ the inverse condition reads
$$
 (u+hx)(u-h(x+k))=u^2\bmod b .
$$
This is quadratic in $x$ with leading coefficient $-h^2$, nonzero
at every prime of $b$. There are at most $2^{\omega(b)}$ roots
modulo $b$. The resulting bound summed over $a,b$ is
$$
 \ll D^{1/4+o(1)}
    \left(1+\frac X{q_-}+\frac H{q_+}+\frac{XH}{N}\right).    \tag{17}
$$
In version 1, $H\le\sqrt X/D$ and $N\gg X/D^{1/2}$, so (17)
suffices. In version 2, $H=X$ and $N\gg X^2D^{3/2}$, so (17)
suffices whenever $q_+\ge D^{1/2}$.

In the last case, version 2 with $q_+<D^{1/2}$, we have
$q_-\gg X^2D$. Ignore the linear congruence when counting pairs
for fixed $a,b$. Write the inverse congruence as
$$
 (u+hx)(u-hy)=u^2+kb,\qquad |k|\ll X^2/b .
$$
Both factors on the left are odd, hence nonzero. Each nonzero
right side has at most $D^{o(1)}$ signed factorizations by the
elementary divisor bound $\tau(n)\le\exp(O(L/\log L))$ for
$n\ll X^2$. For instance split its prime divisors at $\sqrt L$.
The smaller ones contribute $O(\sqrt L\log L)$ to $\log\tau(n)$
and the larger have total multiplicity $O(L/\log L)$. Thus the
pair count is $\ll D^{o(1)}(1+X^2/b)$. After the coefficient
$ab/N$ and the supremum loss the bound becomes
$D^{1/4+o(1)}(1+X^2/q_-)$, again more than sufficient.
This proves (4).

## 6. What remains of a phase test?

### 6.1 A Laurent polynomial

Let $P(z)=\sum_{|r|\le B}c_r z^r$ be fixed. Denote by
$\Delta M[P]$ the difference in (2) with $P(z)$ in place of
$z^r$, still using exactly the same coefficient vectors and
product-character twists. Equations (4)–(5) give
$$
 \boxed{\Delta M[P]=c_1\Delta M_1+O_{P,J}(XL^{-J}).}          \tag{18}
$$
In particular testing $z$ times any fixed Laurent polynomial
retains only the constant coefficient of that polynomial. This
conclusion needs no limit assumption on the first moment.
It does not justify replacing a discontinuous arc indicator by a
polynomial of unbounded degree. The total variation of the complex
coefficient weights has not been controlled at the target scale.

For $z=e^{i\theta}$ one has
$\cos\theta=(z+z^{-1})/2$ and $i\sin\theta=(z-z^{-1})/2$.
Thus **each** of these weighted sums is
$\Delta M_1/2+O_J(XL^{-J})$. This particular assertion also holds
at the earlier resolutions by (13). A conjugate pair of characters
makes each of the two answers real when the original inputs are
real. Taking real parts of the phase alone would lose the second
half of the answer.

### 6.2 Several groups of primes

Divide the odd primes of $W$ into $s$ disjoint groups, each with
product of its primes above 3 at least $D_X^{10}$. Attach $z_3$
to its own group's product. Let $z_j$ denote the resulting group
phases, so $\prod_j z_j=z$. In each group independently select
$C_j=(z_j+\bar z_j)/2$ or $S_j=(z_j-\bar z_j)/2$.
For any of the $2^s$ products $P$ of these selected factors,
$$
 \Delta M[P]=2^{-s}\Delta M_1+O(XD_X^{-1/10}).              \tag{19}
$$
Indeed the unaltered product appears with coefficient $2^{-s}$.
Every other term reverses at least one group of primes, and
the sum of the absolute expansion coefficients is one.
The result holds for growing $s$ under the stated size condition,
which implies $s=O(\sqrt{\log L})$. The error is then still
$o(2^{-s}Z/\log L)$. At the earlier resolutions the corresponding
conclusion holds with error $O_J(XL^{-J})$ for fixed groups each
of prime product at least $X^\epsilon$, by (13). Alternating
primes between two groups is one such choice by the prime number
theorem and monotonicity of $\log p$.

For the original tests combine (19) with (3). The predicted
gap-two limit holds if and only if a single such product gives
$o(2^{-s}Z/\log L)$ under the all-power conventions. Hence
summing the cosine and sine contributions cannot hide a leading
discrepancy by cancellation between different choices. All choices
carry the same leading term.

### 6.3 The surviving direction

For $r_p=1$ throughout, (8) imposes $y=x+uh$ at every prime.
An actual match satisfies all these equations at once. The
displacement argument in Section 5.2 would now have $q_-=1$
and its $X/q_-$ term costs the entire sample. More fundamentally,
(3) already identifies the leading term of the resulting block.
The estimates above remove phase powers without using the prime
structure of the coefficients. To exploit that structure one must
still control the signed alignment between those coefficients
and the original forward phase. Empirical cancellation of the
other harmonics is insufficient to establish the limit.

The [arithmetic alignment study](ALIGNMENT.md) conditions the
first power on the smaller trial prime. For the prime partner
test it transfers the discrepancy to a count of two rough
composites, with an explicit edge term for thin strips. It also
gives a stronger cancellation criterion using pairs of trials
that share their smaller prime.

## 7. Numerical checks

[The phase table](checks/jacobi_phases.csv) keeps the whole sample
and uses the first primorial at least $X$, then adds 1, 2, 4 or 8
more primes. These are finite diagnostics at varying resolutions.
The size conditions in (4) are sufficient asymptotic conditions,
not fitted cutoffs. The entries are raw sums before dividing by $Z$
or $w_{\rm top}$. They use $P=173,179,709,719$, $\alpha=0.99$,
both orientations and all three tests.

Here are the CP four-prime entries for $P=709$, $h=2$, $u=1$.
The maximum is over all eight recorded powers other than 1 in
$-3\le r\le 5$.

| last prime | $M_{-1}$ | $M_0$ | $M_1$ | $M_2$ | $M_3$ | max absolute other |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 17 | −3.603974 | −1.971828 | 1.951133 | 0.368897 | 0.777033 | 3.603974 |
| 19 | −0.723041 | −0.043062 | 8.269242 | 0.687290 | 1.587370 | 1.587370 |
| 23 | 0.023456 | 0.087722 | 4.835183 | 0.185940 | 0.133492 | 0.185940 |
| 31 | −0.003057 | −0.024025 | 4.017870 | 0.000961 | 0.003211 | 0.024025 |
| 47 | 2.29e−8 | 7.19e−7 | 3.051538 | 9.89e−7 | −1.96e−6 | 2.31e−6 |

At the first modulus the reversed phase actually gives a larger
absolute sum than the forward one. By the last row the two are
well separated. The forward value also changes with $W$ since
both the block weight and the unit restrictions change.

[The two-group table](checks/jacobi_groups.csv) puts $3,7,13,\ldots$
in group A and $5,11,17,\ldots$ in B, alternating in prime order.
For $P=173$, CP, $D$, $h=2$, $u=1$, the four components of
the **single** twist sum, before subtracting any comparison, are

| last prime | $M_1/4$ | CC | CS | SC | SS |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 0.099365 | −0.291733 | 0.147016 | 0.254843 | 0.287333 |
| 19 | 0.177439 | 0.219821 | 0.121967 | 0.190216 | 0.177751 |
| 29 | 0.131457 | 0.131151 | 0.131856 | 0.130511 | 0.132312 |
| 43 | 0.06310582 | 0.06310582 | 0.06310583 | 0.06310584 | 0.06310581 |

Each S includes the factor $i$. The four columns sum to $M_1$
exactly before rounding. The same equal-share estimate as (19)
holds at a single allowed twist by (4). The tables also use
$u=97$, and the first table uses $u=31$ while it remains a unit.
For example, subtracting the $u=97$ row from the $u=1$ row
at last prime 43 in the group example gives
$M_1(1)-M_1(97)\simeq-0.12360879$. The corresponding CC, CS, SC
and SS differences are $-0.03090215$, $-0.03090220$,
$-0.03090218$ and $-0.03090227$. This checks the decomposition
on a signed difference. These individual comparisons do not
evaluate the average over the asymptotic family of prime shifts.

### Reproduction and verification

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/jacobi_phases.py
python -B checks/jacobi_groups.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The phase script](checks/jacobi_phases.py) computes the complex
local transforms and contracts their real residue kernels against
the actual inputs. The column `m-1`, for example, is $M_{-1}(u)$.
[The group script](checks/jacobi_groups.py) sums the four
combinations of forward and reversed powers, then converts to
the four group projections. The comparison weights and the phase
itself are kept separate in both scripts.

[Tests](checks/test_jacobi_phases.py) check the discriminant by
direct enumeration, (11) including its excluded characters by
independent Kloosterman convolutions, and both sets of projections
by direct character sums at $W=210$. They compare all 144 overlapping
first-power entries against the previous real-kernel table, and
verify the sums and reversed powers of all 120 group rows.

[MixedJacobiPhases.lean](BitstringSieve/MixedJacobiPhases.lean)
checks the finite-field shift and Gauss identities, unit modulus,
the inverse equation, the square convolution and discriminant
reconstruction, and the finite polynomial and group splitting
identities. It also checks the conditional limit argument given
vanishing of the unwanted moments. The analytic input, including
the Kloosterman estimates and the proof of (4), is outside Lean.
