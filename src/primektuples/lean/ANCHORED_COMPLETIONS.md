# Nearby completions with a prescribed factor of the shifted product

[Equation (4) of the three-pairing argument](THREE_PAIRINGS.md#what-failure-would-force-on-actual-hits)
requires many completions when three right-hand primes are fixed.
The lower threshold $.0784$ is smaller than the comparison mean
$\mathcal M\in(.2199,.2201)$. A set with those lower degrees alone
need not account for an excess above the mean.

The additional information here is the **exact** factorization

$$
 t=pqjf,\qquad t-2=ab\ell sr .
$$

We obtain three results.

* Except on a set of negligible hit mass, nearby hits that share
  a specified $a,b$ or $\ell$ cannot share **any other** prime
  factor of $t-2$. This works even if all four right primes move.
* Failure of the $.094$ bound would force a set of mass greater
  than $.00015$ satisfying (4) there with at least **twelve
  distinct companions per hit** inside the set. Each of the
  three specified factors must recur in each of the four prime
  directions. After division by twice the specified factor,
  the gaps can all be taken comparable to $(\log X)^2$.
* Section 5 gives a sufficient estimate involving only two
  coprime products at a time. For the normalized ordered pair
  count $J_i$ there, $\limsup J_i\le .098$ in **any one** of
  the four directions suffices. We prove $J_i=O(1)$ and remove
  arbitrary sparse sets of gaps from it. **The numerical bound
  and the exclusion of the remaining configurations are open.**

The [short determinant calculation](SHORT_DETERMINANTS.md) evaluates
the mixed terms in the $p$ direction and gives a restriction on
windows weighted by the two genuine hits.

## 1. Completions in a progression

Keep the [original intervals, cells and normalization](FORCED_PRIME.md#1-the-count-and-its-comparison-mean).
In particular $L=\log X$, $N=|\mathcal T|\asymp X/L$,
$\lambda=L/(\mathfrak S N B_X)$ and

$$
 A_*=\sum_a\frac1{a-1},\quad B_*=\sum_b\frac1{b-1},\quad
 E_*=\sum_\ell\frac1{\ell-1},\quad B_X=A_*B_* .
$$

Write $H(S)=\lambda\sum_{t\in S}a_F(t-2)$ for hit mass and
$H=H(\mathcal T)$, so $\Delta(G_H)=H-\mathcal M+o(1)$.
A hit is a right product of positive multiplicity. For reference,
these are the exponents to base $X$, with bounded scale factors
allowed in the fourth right interval.

| Positions | Exponents |
|---|---|
| $p,q,j,f$ | $[.205,.206),[.230,.240),[.250,.260),[.294,.315]$ |
| $a,b,\ell$ | $[.201,.202),[.203,.204),(.1929,.2]$ |
| $s,r$ | $\{0\}\cup(11/150,.1929],\ [.2001,.4031]$ |

Only $s$ may be 1. The factor $\ell$ and the optional $s$ are
unique. Of the three primes above the band two must supply $a,b$
in disjoint intervals. Only $r$ can offer an alternative, so
$a_F(t-2)\le2$. We can remove nonsquarefree $t-2$ at cost
$O(\lambda X^{1-11/150})$ by counting multiples of prime squares.
There is no need to identify the two possible representations
of a squarefree hit.

Fix a position $i$ on the right, a mesh cell and the product $m$
of its other three primes. Let $x$ vary in the interval for $i$.
Fix one left position $a,b$ or $\ell$ and a prime $g$ in its
interval. We call $g$ the anchor. All factors of $m$ exceed $g$.
A hit using $g$ has

$$
 x\equiv 2\bar m\bmod g,\qquad x\equiv1\bmod2 .
$$

A row consists of **all integers** in this one progression of
step $2g$ in the interval. Its weight at $x$ is $w_x$, the number
of representations of $mx-2$ using $g$ in the specified position,
zero unless $x$ is prime. For each fixed choice of the two
positions, summing over the rows and all their entries gives
$\sum w_x=H/\lambda$.

For a pair of positive entries $x<y$ set

$$
 y=x+2gh,\qquad U=(mx-2)/g,\qquad V=(my-2)/g.
$$

Then the following identities are exact,

$$
 \boxed{V-U=2hm,\qquad xV-yU=4h.} \tag{1}
$$

In particular for $1\le h<X^{11/150}$ the two products $xV,yU$
are coprime. A common prime would divide $4h$, whereas all their
primes exceed $X^{11/150}$ and are odd. This includes $(U,V)=1$.

Conversely, given $x,y=x+2gh$ prime and $xV-yU=4h$ with
$0<2h<x$, the identity $x(V-U)=2h(gU+2)$ forces
$m=(V-U)/(2h)=(gU+2)/x$ to be an integer. It also satisfies
$my=gV+2$. One must still impose the exact three-prime
factorization of $m$ in the cell. For example, with $i=p$ and
$g=b$, the determinant equation is

$$
 p\,a'\ell's'r'-p'\,a\ell sr=4h,\qquad
 p'=p+2bh,\qquad (a'\ell's'r'-a\ell sr)/(2h)=qjf . \tag{2}
$$

The fourth interval in $qjf$ is unchanged. This formulation keeps
the fixed shift two in both original factorizations.

## 2. Simultaneous changes in the four primes

There is a stronger exclusion than the one-row gcd observation.
In each cell allow a list of at most $X^{.07}$ integer shift
vectors $k=(k_p,k_q,k_j,k_f)$, possibly depending on $g$.
Remove the zero vector. Replace each right prime $x_i$ by
$x_i+2g k_i$, requiring primes in the same cell. The list is
fixed for that cell and $g$ before varying the four primes.

**Claim.** Except for starting hits of total mass at most
$X^{-1/300+o(1)}$, every shifted hit $t'$ in this list has

$$
 \gcd(t-2,t'-2)=g, \tag{3}
$$

provided $g$ occurs in the starting hit. In fact $t'\equiv2\bmod g$
automatically. In (3) we discard nonsquarefree starting hits as
above. We may use the claim for all three choices of anchor.

**Proof.** Fix the cell, $g$, the vector and $p,q,j$. Put
$m=pqj$, $n=p'q'j'$ and $d=2g k_f$. If another prime $v$ divides
both shifted products, then $v>X^{11/150}$ and

$$
 v\mid m\{n(f+d)-2\}-n\{mf-2\}
       =mnd+2(n-m). \tag{4}
$$

The right side is independent of $f$. It is nonzero for $d\ne0$
since $mn>2|n-m|$. For $d=0$ the two triples differ, so $n\ne m$
by their disjoint prime intervals. Ignore shifts that cannot
return to the cell. The right side has polynomial size in $X$
and hence only $O(1)$ possible prime divisors $v$ above the cutoff.

For each $v\ne g$, the congruence $mf\equiv2\bmod gv$ either
has no solutions or specifies one class. If the fourth interval
has scale $F$, the number of possibilities is

$$
 \ll F/(gv)+1
 \ll (F/g)(X^{-11/150}+X^{-.089}),
$$

because $F\gg X^{.293}$ and $g\le X^{.204}$. There are
$O(X/F)$ possible first three entries even without primality.
Sum over the list, the anchor primes using $\sum_g1/g=O(1)$,
and the $O(L^3)$ cells. The bounded multiplicity and normalization
cost only $X^{-1+o(1)}$. The saving is $11/150-.07=1/300$.

For example, (3) holds outside that exceptional set for **all**
displacements $|k_i|\le X^{.017}$, since $4(.017)<.07$.
Consequently within a small box of progressions of step $2g$,
every two retained hits have disjoint residual prime factors.
This rules out obtaining a dense set in that box by reusing the
same residual factor, including a common small $s$.

## 3. Which gaps can matter?

Fix a direction $i$ and an anchor position. For any positive
integer $h$, define the mass of pairs with this exact gap by

$$
 P_i(h)=\lambda\sum_{\rm rows}\sum_x w_x w_{x+2gh},
 \qquad
 \sigma(h)=\prod_{\substack{v\mid h,\ v\ {\rm prime}\\v\ge5}}
      (1-2/v)^{-1}(1-3/v)^{-1}.
$$

Terms outside the interval have weight zero. Uniformly in $h$,

$$
 \boxed{P_i(h)\ll \sigma(h)/L^2,\qquad
 \sum_{h\le T}\sigma(h)^2\ll T.} \tag{5}
$$

The implied constant is absolute for the fixed exponent ranges.
In particular, for any set of gaps $\mathcal D\subset[1,T]$,

$$
 \sum_{h\in\mathcal D}P_i(h)\ll\frac{\sqrt{T|\mathcal D|}}{L^2}.
 \tag{6}
$$

Thus even an arbitrary $o(L^2)$ gaps among $O(L^2)$ possibilities
account for $o(1)$ mass. This is stronger than discarding every
fixed bounded gap. Averages over larger intervals of gaps will
also be useful in Section 5.

### A short upper sieve

We supply details to make clear the uniformity in the coefficients
of the linear forms. For an integer interval of length
$Y\gg X^{.001}$ suppose that exactly $\kappa$ residue classes
are forbidden at each prime $5\le v\le z$, $v\nmid h$, where
$\kappa=2$ or $3$. Take $D=X^{.0001}$ and $z=D^{1/20}$.
The count avoiding all these classes is

$$
 \ll \frac{Y}{L^\kappa}
   \prod_{\substack{v\mid h,\ v\ {\rm prime}\\v\ge5}}(1-\kappa/v)^{-1}.
 \tag{7}
$$

Here is the Selberg square argument. Use squarefree divisors
of the selected primes. Put $\rho(d)=\kappa^{\omega(d)}/d$,
$g_0(d)=\prod_{v\mid d}\kappa/(v-\kappa)$ and
$G=\sum_{d\le D}g_0(d)$. Choose coefficients $\xi_d$ supported
up to $D$ by inverting

$$
 \sum_{d\le D,\ r\mid d}\rho(d)\xi_d=\mu(r)g_0(r)/G .
$$

Indeed inversion gives $\xi_1=1$ and
$|\xi_d|\le g_0(d)/\rho(d)\le d$.
On a survivor the square of the sum of $\xi_d$ over products
of primes at which the entry is forbidden equals one.
On summing the square, the main coefficient of $Y$ is

$$
 \sum_{d,e}\xi_d\xi_e\rho([d,e])
 =\sum_{r\le D}\frac1{g_0(r)}
          \left(\sum_{r\mid d}\rho(d)\xi_d\right)^2
 =1/G,
$$

since $1/\rho((d,e))=\sum_{r\mid(d,e)}1/g_0(r)$.
By CRT the total error is $O(D^6)$, using at most $de$ classes
per pair and the above coefficient bound.

In the full Euler product $\prod_v(1+g_0(v))$ on the selected
primes, the mean of $\log d$ with weights proportional to
$g_0(d)$ is $\sum_v\kappa(\log v)/v\le\kappa\log z+O(1)$
by Mertens' estimate. Thus less than half the weight lies above
$D$ for large $X$. Mertens' product estimate now gives (7)
since $\log z\asymp L$ and $D^6=X^{.0006}$.

### Two successive applications

Write the other three right primes as $u,v,z'$ and let their
interval scales be $U_0,V_0,Z_0$ respectively. The free position
has scale $P$. The product of these scales is comparable to $X$.
In a fixed cell, fix $g,h,u,v$. Each of $x$ and $y=x+2gh$ must be
prime, and both are much larger than the sieving primes. For a
sieving prime not dividing $h$, the two roots are distinct since
$g$ is large. Thus (7) gives at most

$$
 \ll (P/L^2)\prod_{r\mid h,\ r\ge5}(1-2/r)^{-1}
$$

choices of $x$, with products here and below over primes.

Next $z'$ satisfies $xuvz'\equiv2\bmod g$. Write $z'=z_0+gk$
in this class. The three forms in $k$ are

$$
 z',\qquad (xuvz'-2)/g,\qquad (yuvz'-2)/g .
$$

Every prime factor of each form on a hit is above $X^{11/150}$.
At a sieving prime not dividing $h$, their leading coefficients
are units and the three roots are distinct. Indeed a common
root of the last two would imply $(y-x)uvz'=0$ there, whereas
$y-x=2gh$ and the first residual equation forces $z'$ to be
a unit. Since $Z_0/g\gg X^{.001}$, (7) now bounds the number
of $z'$ by

$$
 \ll \frac{Z_0}{g L^3}\prod_{r\mid h,\ r\ge5}(1-3/r)^{-1}.
$$

There are $O(U_0V_0/L^2)$ choices of the other primes.
Multiplying, including the bounded representation weights,
gives $O(X\sigma(h)/(gL^7))$ per cell and anchor. There are
$O(L^3)$ cells, $\sum_g1/g=O(1)$ and $\lambda\asymp L^2/X$,
proving the first part of (5). For the second, expand
$\sigma(h)^2=\prod_{r\mid h}(1+e_r)$ with $0\le e_r\ll1/r$.
Counting multiples bounds the mean by $\prod_r(1+e_r/r)<\infty$.
Cauchy–Schwarz gives (6).

## 4. A stronger necessary configuration for failure

For each choice of direction $i$ and anchor position let $M_i$
be the sum of the lengths of its rows, counting the integer
entries before requiring primality. The following bounds hold
for all large $X$,

$$
 \lambda M_i\le
 \begin{cases}
  33L^2 &\text{for }a\text{ or }b,\\
  250L^2 &\text{for }\ell .
 \end{cases} \tag{8}
$$

Indeed in a cell with free interval of length $P'$ at scale $P$,
each row has $P'/(2g)+O(1)$ entries, whereas the free prime
count is $(1+o(1))P'/\log P$ uniformly. The ratio is at most
$.316L/(2g)$ for large $X$, as $\log_X P\le.315+O(1/L)$.
Multiply by the number of triples, sum first over cells and
then over $g$, and use $\lambda N=L/(\mathfrak S A_*B_*)$.
Here $A_*,B_*>.0049$ and $E_*<.037$ eventually, by reciprocal
prime summation. Also $\mathfrak S\ge1$ by extending the
product after the factor 2 to all $1-1/n^2$ for $n\ge2$.
This proves (8).

**Claim.** If $\limsup\Delta(G_H)>.094$, along a subsequence
there is a set $S$ of hits with squarefree $t-2$ and $H(S)>.00015$
satisfying [the earlier bounds (4)](THREE_PAIRINGS.md#what-failure-would-force-on-actual-hits)
for any fixed $\eta>0$. Moreover for every hit of $S$, each
of its anchors $a,b,\ell$ and each right position $i$, another
hit of $S$ is in the same row at a displacement

$$
 2g h,\qquad c L^2\le |h|\le 20000000 L^2, \tag{9}
$$

where $c>0$ is fixed, independent of $X$. The residual factors
are disjoint as in (3). One can also forbid any prescribed
$o(L^2)$ gaps in this range. The lower bound in (9) is for
the absolute displacement parameter, allowing both signs.

**Proof.** On the subsequence $H>.3139$ with fixed slack.
Discard nonsquarefree left products and the exceptional starts
of Section 2 for all $|k_i|\le X^{.017}$. Discard the upper
exceptional fibres from the earlier (4), at cost $o(1)$ by
[the preceding excess estimate](THREE_PAIRINGS.md#1-uniform-bounds-when-one-prime-is-free).
By (5)–(6) discarding all endpoints of pairs with $h<cL^2$ in
any of the twelve families costs $O(c)$, and the prescribed
sparse sets cost $o(1)$. The hit mass at an endpoint is at most
twice its one-representation mass. Take $c$ sufficiently small
that the $O(c)$ cost is below $.00001$.

Now use these two kinds of deletion together.

* For each ordinary fibre $C$ of the earlier (4), charge
  $.0784\pi(C)$, where $\pi$ is uniform probability on $\mathcal T$.
* Divide each row into consecutive disjoint blocks of
  $\lfloor20000000 L^2\rfloor$ entries, allowing a last shorter
  block. For each block take the set of hits using its anchor
  and charge $2.1\lambda$.

Whenever a charged set has positive remaining mass below its
charge, delete **whole hits** in it. A charged set is paid for
at most once. Each row has length $\gg X^{.001}$, so (8) bounds
the limiting total cost by

$$
 4(.0784)+4(34+34+250)\frac{2.1}{20000000}.
$$

Subtracting this and $.00001$ from $.3139$ leaves more than
$.00015$. Each nonempty remaining block contains at least two
different hits, since no hit weighs more than $2\lambda$.
This proves (9). The selected companions are distinct across
directions. In a single direction the same companion cannot
work for two distinct anchors, since the nonzero difference
would be divisible by their product, of size at least
$X^{2(.1929)}$, while the free prime is $O(X^{.315})$.

## 5. A sufficient short correlation estimate

Now take $g=b$ only. The argument works independently for
each $i$. For a positive integer $K$, let $T_i(K)$ count all
length-$K$ translates of an integer window meeting at least one
entry of their row. Pad each row by zeros outside its endpoints,
so a row of length $m_0$ contributes $m_0+K-1$ translates.
Put

$$
 D_i(K)=\lambda T_i(K)/K,\qquad
 \boxed{J_i(K)=2D_i(K)\sum_{1\le h<K}(1-h/K)P_i(h).} \tag{10}
$$

Here $P_i(h)$ counts increasing pairs in **the same row**,
with the original multiplicities and normalization. Equivalently
it counts the determinant equations (1) with all their factor
conditions. The factor 2 counts both orders. We have

$$
 \boxed{H^2\le 2D_i(K)H+J_i(K).} \tag{11}
$$

For a window $W$ let $m_W$ be the sum of its entry weights.
Each entry occurs $K$ times. Thus $H=(\lambda/K)\sum_W m_W$.
Apply Cauchy–Schwarz to these $T_i(K)$ terms. The diagonal
inside $\sum_W m_W^2$ is at most $2\sum_W m_W$, because
$w_x^2\le2w_x$. Distinct entries separated by $h$ steps occur
together in exactly $(K-h)_+$ translates. This gives (11).
In particular, two representations at the **same** right
product do not count as a nearby pair.

For $K$ bounded by a fixed power of $L$, (8) and the minimum
row length give $D_i(K)\le (33+o(1))L^2/K$.
By (5), uniformly for such $K$, we get

$$
 J_i(K)\ll 1,\qquad
 J_i(K;\mathcal D)\ll\sqrt{|\mathcal D|/K} \tag{12}
$$

where the second expression retains only $h\in\mathcal D$
in (10). The gaps below $\delta K$ in fact cost $O(\delta)$.
There are two convenient numerical criteria.

| Window length | Sufficient estimate for any one $i$ |
|---|---|
| $K=\lceil40000L^2\rceil$ | $\limsup J_i(K)\le .098$ |
| $K=\lceil L^3\rceil$ | $\limsup J_i(K)\le .09853$ |

Either estimate implies $\limsup\Delta(G_H)\le.094$.
Indeed a failure gives $H>.3139$ with fixed slack along a
subsequence, and $H$ is bounded by the previous upper estimates.
The first choice gives $2D_i(K)\le .00165+o(1)$ and
$.3139(.3139-.00165)>.09801$. In the second case the diagonal
is $o(1)$ and $.3139^2>.09853$. In both cases (11) gives a
contradiction. Removing any $o(K)$ prescribed gaps from the
correlation does not affect the criterion.

There is a useful converse for the distribution of the gaps.
If the signed target fails, on the same subsequence, for **each**
direction and $K=\lceil40000L^2\rceil$ a positive proportion
of $1\le h<K$ must have

$$
 P_i(h)\ \ge\ .0029/L^2 .
$$

Indeed the terms below this threshold contribute at most
$33(.0029)+o(1)=.0957+o(1)$ to (10) since the triangular
weights sum to $(K-1)/2$. The remaining terms must contribute
more than $.002$ for large $X$, so (12) bounds their proportion
below by a positive constant. Each such gap has
$\gg X/L^4$ represented pairs. This also applies to the larger
window in the table. The sets of gaps can differ by direction.

The proof of (12) deliberately uses only roughness after
fixing $b$. It loses the density of the two narrow prime
intervals for $a,\ell$ on **both** sides of (2). Its implied
constant does not suffice in the table. The
[follow-up estimate](SHORT_DETERMINANTS.md#6-windows-weighted-by-both-exact-factorizations)
controls exceptional windows and joint selections of residual
divisors of product at most $X^{.588}$.

## 6. Controlling the choice of the common factor

There is a further restriction on the possible concentration
in (9). For the $b$ rows one can condition the upper estimate
on the entire triple **and the prime $b$ jointly**.

Let $C$ be an ordinary fibre fixing the cell and the three
other primes. Define $\nu_i(C,b)=\pi(C)/((b-1)B_*)$, a
probability on these rows. Let $H_i(C,b)$ be $\lambda$ times
the sum of the entry weights of this row. Then uniformly for
any selection $0\le W(C,b)\le1$,

$$
 \sum_{C,b}W(C,b)H_i(C,b)\le
 K_i\sum_{C,b}W(C,b)\nu_i(C,b)+o(1), \tag{13}
$$

where $K_p=9.22$, $K_q=10.93$, $K_j=12.28$, $K_f=18.52$
as in [the earlier bound (1)](THREE_PAIRINGS.md#1-uniform-bounds-when-one-prime-is-free).
In particular a set of $b$ labels of vanishing reciprocal
probability selected separately for each triple captures
$o(1)$ hit mass. This is a statement about total mass, allowing
exceptional rows.

### Why the joint coefficient is allowed

We use a small extension of the **proof** of
[Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20).
The printed proposition has separate coefficients
$\beta_m,\gamma_{q_1}$. In the present application their
product can be replaced by any one-bounded $B(m,q_1)$.
Here $m$ is the product of the three fixed primes and
$q_1=b$. In particular the coefficient does not involve the
free prime or the two other modulus variables.

Here are the details of the extension, with the references to
the preprint numbering. The proof of Proposition 4.4 splits
off the small prime factors of $q_2,q_3$ and uses the reduction
of [Maynard II, proof of Proposition 8.2, pp. 19–21](https://arxiv.org/pdf/2006.07088#page=19).
These factorizations leave $m,q_1$ intact. The discarded
large smooth parts cost arbitrary logarithmic savings by
absolute values. In our application this can also be seen
directly. The modulus $l=q_1q_2q_3$ is below $X^{.63}$, so
the progression and its comparison cost
$O(XL^{O(1)}/l)$ by counting integers with bounded
representation multiplicity. For the smooth part above
$X^{1/\log\log X}$, weight that part by the power
$1/\log z_0$, $z_0=X^{1/(\log\log X)^3}$. Its reciprocal sum
then saves $\exp(-(\log\log X)^2)$ up to logarithmic factors
by the Euler product, since $r^{1/\log z_0}\le e$ at the
selected primes. This is enough even with the two separated
sieve coefficients.

The reduction [Maynard II, Proposition 6.8](https://arxiv.org/pdf/2006.07088#page=10)
uses the argument of [Maynard I, Proposition 14.4, pp. 49–51](https://arxiv.org/pdf/2006.06572#page=49)
with the auxiliary averaging parameter $E=1$. In that proof
$q=q_1$ and the auxiliary smooth divisor is called $d$.
Up to the first Cauchy–Schwarz step, the preliminary
coprimality exclusions use absolute values, and the split
into residue classes fixes $m,q,d$ in each outer summand.
In the notation of [the Cauchy–Schwarz step on p. 51](https://arxiv.org/pdf/2006.06572#page=51),
one simply replaces $|\gamma_{q,d}|^2|\beta_m|^2$ in the
first factor by $|B(m,q)|^2$ times the squared modulus of
any remaining smooth-divisor coefficient. The same bound
applies. The second factor is identical, since neither
coefficient is in its inner sum. The coefficient on the
remaining rough modulus is still independent of $q$ as
required for the subsequent exponential-sum estimates.
All later inequalities are unchanged. This establishes the
extension for the bounded coefficients needed here.

Now run the [previous forward upper sieve](THREE_PAIRINGS.md#1-uniform-bounds-when-one-prime-is-free)
with $B(m,b)$ equal to the selected weight on the cell,
zero off its three-prime product set. These products have
unique representations. In particular the upper sieve is on
$(t-2)/(ab)$ after retaining $ab\mid t-2$, with the modulus
factors $b,av,w$ and with the same levels there. The main
mass is

$$
 A_*\sum_{C,b}\frac{|C|W(C,b)}{b-1}
      =N B_X\sum_{C,b}W(C,b)\nu_i(C,b).
$$

All remainder bounds are uniform in the selection, proving
(13). Taking the union of rows exceeding $K_i+\eta$ in density
as in the [earlier excess argument](THREE_PAIRINGS.md#1-uniform-bounds-when-one-prime-is-free)
shows they have total hit mass $o(1)$ for any fixed $\eta>0$.
They too may be removed before the deletions of Section 4.
If a hit has more than one representation, discard the whole
hit when one representation is removed, at a cost of at most
a factor of two.

## 7. Scope and verification

[AnchoredCompletions.lean](BitstringSieve/AnchoredCompletions.lean)
proves 16 finite results, including the progression and determinant
identities, elimination of the last coordinate, the root
separation, simultaneous deletion with overlapping charges,
the window inequalities and the rational thresholds.
[The independent checks](checks/test_anchored_completions.py)
exercise the determinant and its reverse on small prime products,
the common-divisor test with changes in multiple coordinates,
the sieve roots, deletion budgets and the translated windows
including multiplicities. These are finite checks. The analytic
arguments, including the joint coefficient extension in Section 6,
are mathematical proofs in this note, outside Lean.

The remaining task in (10) is an upper estimate for the actual
short determinants, keeping the factorizations on **both**
sides and the three-prime condition on the recovered quotient.
The disappearance of additional common factors and the upper
bound (13) on whole rows do not by themselves exclude a set
with the density and spacing required by (9).
