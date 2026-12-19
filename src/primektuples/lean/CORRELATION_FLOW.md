# Evolution of a pattern correlation in the bitstring sieve

Fix an admissible set $H$ of $k\ge1$ distinct nonnegative offsets.
Keep the interval of starts fixed as the sieve advances. The quantity
of interest is the local bias of the tuple divided by the $k$th power
of the local bias of single candidates, with the respective primorial
means already removed.

**The delay is one unit of $u=\log X/\log p$, and it changes the
pattern.** When prime $p$ hits the member at offset $h$, the new
offsets are $(j-h)/p$ computed **modulo the preceding primorial**.
The shorter interval contains about $X/p$ starts. Its full-period
density is exactly the original full-period density at that stage.

For starts in $[0,X)$, every sequence of $X$ tending to infinity has
a subsequence with a locally Lipschitz limiting profile $C_H$ on
$[2,\infty)$. On such a subsequence, for almost every $u>2$,

$$
\boxed{\quad u C_H'(u)=k D(u)\left[D(u)^{k-1}K_H(u)-C_H(u)\right],
\qquad D(u)=\frac{\omega(u-1)}{\omega(u)} .\quad}                 \tag{1}
$$

Here $\omega$ is Buchstab's function. $K_H$ averages the **transformed**
correlations at scale $u-1$ over the primes in a shrinking band and
the $k$ choices of anchor. Section 3 specifies the order of the limits.
This is a system involving other patterns. It leaves the distribution
of their actual counts to be determined. Neither uniqueness of the
profile nor positive density at $u=2$ for twins is assumed or proved.

For twins, a profile identically equal to one would require
$K_{\{0,2\}}(u)=1/D(u)$ almost everywhere. In particular the
required value tends to **one half** as $u\downarrow2$. There is a
substantial compensating correlation even when the original
pattern follows the square of the single-candidate profile perfectly.

An [exact average over all invertible multipliers](#6-an-exact-comparison-with-all-invertible-multipliers)
isolates the effect of the specific inverse selected at each prime.
On the Hardy–Littlewood scale the reference term for twins is
$2e^{-\gamma}-e^{-2\gamma}/2=0.96530059\ldots$. The actual count
is this term minus a signed excess of eliminations, up to $o(1)$.
The excess at the fixed gap two remains to be bounded.

## 1. The finite equation

Let $I=[y,y+L)$ have positive integer length. Write $A$ for the
number of starts $a\in I$ for which every $a+j$, $j\in H$, is
coprime to the current primorial, and $B$ for the count with
$H=\{0\}$. With the current sieve cutoff $z$, use

$$
 \rho_H(z)=\prod_{\ell\le z}\left(1-\frac{\nu_\ell(H)}{\ell}\right),
 \quad S_H(z)=\frac{\rho_H(z)}{\rho_1(z)^k},\quad
 M=L S_H(z)(B/L)^k,\qquad
 C=\frac{A}{M}=\frac{A/(L\rho_H(z))}{(B/(L\rho_1(z)))^k}.
$$

Products here and below are over primes. $\nu_\ell$ counts distinct
offset residues. The model $M$ uses the **observed** singleton count.
Write $-$ for the state just before sieving by $p$ and $+$ for the
state just after. Thus $-$ is the side of **larger** $u$.
For $p>\max H$ let

$$
 d_{p,h}=\#\{a\in I:\ a+H\text{ survives before }p,\ p\mid a+h\},
 \quad d_p=\sum_{h\in H}d_{p,h},\qquad m_p=M^- - M^+ .
$$

No two such offsets can be hit together. Hence $A^-=A^++d_p$ and

$$
 \boxed{ M^-(C^- - C^+)= d_p - m_p C^+. }                      \tag{2}
$$

This requires positive models, even allowing zero tuple counts.
The partial singular series is nonincreasing beyond a fixed cutoff
by [the local factor bound](BitstringSieve/SingularSeries.lean).
Then $m_p\ge0$. If $m_p>0$, increasing $u$ across the step gives

$$
 C^-=\left(1-\frac{m_p}{M^-}\right) C^+
       +\frac{m_p}{M^-}\frac{d_p}{m_p}.
$$

The form (2) also works at $m_p=0$. Subtracting the change of
the model from the change of the count telescopes exactly,

$$
 M_{\rm end}(C_{\rm end}-1)
 =M_{\rm start}(C_{\rm start}-1)-\sum_p(d_p-m_p).                \tag{3}
$$

The sum runs in the direction of increasing primes. Before the
offsets separate modulo $p$, count one representative per occupied
residue in $d_p$. Formula (3) in terms of $A-M$ needs no divisions.

## 2. A recurrence on the same bitstring

Let $P=\prod_{\ell<p}\ell$, and let $\bar p$ be the inverse of $p$
modulo $P$. Define

$$
 J_{p,h}=\{r\in\mathbb Z:y+h\le pr<y+L+h\},\qquad
 T_{p,h}H=\{\bar p(j-h)\bmod P:j\in H\}.
$$

Use representatives in $[0,P)$. Write $a=pr-h$. For every $j$,

$$
 a+j \equiv p\big(r+\bar p(j-h)\big)\pmod P .
$$

The factor $p$ is a unit. Thus, writing $A_E(J;P)$ for the count
with pattern $E$ in $J$ at modulus $P$, we have the exact delay

$$
 \boxed{d_{p,h}=A_{T_{p,h}H}(J_{p,h};P).}                       \tag{4}
$$

The map $r\mapsto pr-h$ permutes the residues modulo $P$, so the
full-period counts agree. Also $|T_{p,h}H|=k$ once $P>\max H$.
Consequently the two patterns have the same partial singular series
at this stage. No assertion about admissibility at primes above $p$
is needed. Recursive application at smaller primes is possible by
choosing one anchor per distinct forbidden residue at each step.

For $H=\{0,2\}$ the patterns are $\{0,2\bar p\}$ and
$\{0,-2\bar p\}$ modulo $P$. Equivalently, among the surviving
$r$, the tests on the other member are coprimality of $pr+2$ and
$pr-2$ with $P$, respectively. For instance, at $p=7$ the shifts
are $26$ and $4$ modulo $30$.

### Why the ordinary smaller-scale twin count does not suffice

Take $p=7$ and intervals of length 14. They differ by four periods
of the previous sieve. The old bitstrings match position by position.

| Starts | Old twin starts | Old singles | Singleton deleted | Twin starts left |
|---|---|---:|---:|---|
| $[70,84)$ | 71, 77 | 5 | 77 | 71 |
| $[190,204)$ | 191, 197 | 5 | 203 | 191, 197 |

The ordinary twin counts on the two $h=0$ cofactor intervals,
$[10,12)$ and $[28,30)$, are both one, with one singleton each.
But $11+26$ survives modulo 30 and $29+26$ does not. This accounts
for the different outcomes. It rules out a finite update based on
just these scalar statistics. It does not rule out a relation after
averaging over many primes.

## 3. From steps to an equation in u

Use integer $X\to\infty$, $I=[0,X)$, $\mathcal L=\log X$,
$z=X^{1/u}$ and $v_p=\mathcal L/\log p$. The state at $z$ includes
all primes $\le z$. Define

$$
 S_H=\lim_{z\to\infty} S_H(z)>0,\quad
 T_X=S_H X/\mathcal L^k,\quad b(u)=u\omega(u),\quad W(u)=b(u)^k,
 \quad F_X(u)=A_X(u)/T_X,\quad W_X(u)=M_X(u)/T_X.
$$

Buchstab's estimate and Mertens' product give, uniformly on
compact subintervals of $[2,\infty)$,

$$
 B_X(u)\sim X b(u)/\mathcal L,\qquad W_X(u)\to W(u),
 \qquad b'(u)=\omega(u-1)\quad(u>2).
$$

See [Fan, §1, especially (1.3)](https://arxiv.org/pdf/2306.03347#page=2)
for the rough-number estimate, its prime-only range and the
convergence of $\omega$ to $e^{-\gamma}$. Endpoint rounding changes
the singleton count by $O(1)$. For the reciprocal prime sums below,
Mertens' product and $\sum_{p>Y}p^{-2}=o(1)$ give

$$
 \sum_{a\le v_p<b}\frac1p\longrightarrow\log(b/a)
 \qquad(2\le a<b<\infty).
$$

### Compactness without a tuple asymptotic

For each offset take the nonnegative measures

$$
 \mu_{h,X}=\frac1{T_X}\sum_{p\le\sqrt X}d_{p,h}\,\delta_{v_p}.
$$

On a fixed compact interval eventually all these $p$ exceed $\max H$.
The count $d_{p,h}$ is a single progression at the previous sieve
depth. Its length parameter $X/p$ is at least $p$. Hence
[the class upper bound](BitstringSieve/ClassSieve.lean) gives

$$
 \frac{d_{p,h}}{T_X}
 \ll_H\frac{X\rho_H(p^-)}{pT_X}\ll_H\frac{v_p^k}{p}.              \tag{5}
$$

The same bound for modulus one gives $F_X(2)=O_H(1)$. Extract a
subsequence on which $F_X(2)$ and all the measures converge locally
(the latter weakly against compactly supported continuous tests).
This follows by bounded mass on compact sets and diagonal extraction.
Every limiting measure is dominated by a constant times
$u^{k-1}\,du$ by (5) and the reciprocal prime sums. In particular it
has no atoms, even at 2. Write $f_h$ for its density. The exact equality

$$
 F_X(b)-F_X(a)=\sum_{h\in H}\mu_{h,X}([a,b))
$$

holds for large $X$ on every fixed compact interval. Thus
$F(u)=F(2)+\int_2^u\sum_h f_h(t)\,dt$ is locally Lipschitz.
Monotonicity and continuity of the limit give uniform convergence on
compacts by a finite partition. Since $W$ is positive, $C_X=F_X/W_X$
also converges there uniformly to $C_H=F/W$. This argument works
along a further subsequence of **any** sequence tending to infinity.
It never differentiates a pointwise asymptotic.

### The arithmetic meaning of the right-hand side

For $v_p$ in a compact subinterval of $(2,\infty)$, let
$c_{p,h}$ be the correlation of the transformed pattern in $J_{p,h}$
at modulus $P$. Compute it using that interval's **own** singleton
count $B_{p,h}$ and length $l_{p,h}=X/p+O(1)$. The previous prime
is asymptotic to $p$, and

$$
 \frac{\log(X/p)}{\log p}=v_p-1,\qquad
 \frac{B_{p,h}}{l_{p,h}}=
 \frac{\omega(v_p-1)+o(1)}{\log p}.
$$

This is uniform away from $v_p=2$. For the range below cofactor
exponent 2 use the prime number theorem and subtract the primes up
to the old cutoff. The ratio of that cutoff to $X/p$ tends uniformly
to zero here. Above exponent 2 use (1.3) of Fan. They agree at the
transition. By (4) and equality of the partial singular series,

$$
 \frac{d_{p,h}}{T_X}
 =\frac{l_{p,h} S_H(p^-)}{T_X}
       \left(\frac{B_{p,h}}{l_{p,h}}\right)^k c_{p,h}
 =\frac{(v_p\omega(v_p-1))^k+o(1)}{p}\,c_{p,h}.                 \tag{6}
$$

In particular $c_{p,h}$ is bounded on these compact sets by (5).
The measures $\sum_p c_{p,h}\delta_{v_p}/p$ therefore have limits
on the same subsequence, with densities $K_h(u)$ relative to $du/u$.
Equivalently, for almost every $u>2$,

$$
 K_h(u)=\lim_{\eta\downarrow0}\lim_{X\to\infty\ \mathrm{along\ the\ subsequence}}
 \frac{\sum_{u\le v_p<u+\eta} c_{p,h}/p}
      {\sum_{u\le v_p<u+\eta} 1/p}.
$$

This is differentiation of a locally absolutely continuous measure.
Set $K_H=k^{-1}\sum_h K_h$. It is a mean over many **different**
patterns. Equation (6) gives

$$
 f_h(u)=u^{k-1}\omega(u-1)^k K_h(u),\qquad
 F'(u)=\frac{k}{u}W(u)D(u)^k K_H(u),\qquad
 W'(u)=\frac{k}{u}W(u)D(u).
$$

The quotient rule now proves (1). Another useful version is

$$
 G_H(u)=D(u)^{k-1}K_H(u),\qquad
 F'=W'G_H,\qquad C_H'=\frac{W'}{W}(G_H-C_H).                     \tag{7}
$$

$G_H$ is the limiting ratio of actual to model losses in a shrinking
band after taking the large-$X$ limit. On a fixed band use the
$W'$-weighted average of $G_H$. The formulas extend by integration
down to 2 using (5). They do not predict a ratio for an individual
prime or for each interval between consecutive prime squares.

### Local bands and the moving prime-square windows

The same equation applies to a fixed multiplicative band such as
$[X,2X)$. Extract the prefix limits simultaneously at $X$ and
$2X$, denoted by superscripts $(1)$ and $(2)$. At the common
cutoff $X^{1/u}$ the second prefix has parameter
$u\log(2X)/\log X=u+o(1)$ locally uniformly. Since
$T_{2X}/T_X\to2$, subtraction gives
$$
 F^{\rm band}=2F^{(2)}-F^{(1)},\qquad
 C_H^{\rm band}=2C_H^{(2)}-C_H^{(1)} .
$$
The second identity uses the common singleton limit $b(u)$ on
the band, obtained by the same subtraction. The oriented counts
subtract as well. On compact subintervals of $u>2$ the two
endpoints of each cofactor interval have ratio tending to 2.
Subtracting their singleton asymptotics in (6) gives the same
normalization, so $K_H^{\rm band}=2K_H^{(2)}-K_H^{(1)}$ almost
everywhere. Equations (1) and (11) follow by linearity. Distinct
subsequential profiles need not be identified with one another.

There is a stronger correspondence for the cumulative experiment
in [SURVIVAL.md](SURVIVAL.md). Take $X=p_N^2$. Assign a start by its
last member $a+\max H$ and use the cutoff $p_n^{2/u}$ in window
$[p_n^2,p_{n+1}^2)$. This produces **the same subsequential
profile as the prefix at $X$**. Indeed, discard last members below
$X^{1-\epsilon}$ at a cost $o(T_X)$ for fixed $0<\epsilon<1/2$.
On the rest, Bertrand's bound gives, for large $X$,
$$
 X^{(1-2\epsilon)/u}\le p_n^{2/u}\le X^{1/u}.
$$
The moving count divided by $T_X$ lies between $F_X(u)$ and
$F_X(u/(1-2\epsilon))$ up to $o(1)$, including the bounded
endpoint change from assigning by last member. Use continuity
and send $\epsilon$ to zero. The same squeeze works for singles
on their own scale and for the sums of interval lengths times
period densities, the latter by Mertens' product. The ratio of
the two biases thus has exactly the limit $C_H(u)$ obtained
above. This explains how to read (1) in the paper's variable
$\alpha=2/u$ under cumulative averaging.

## 4. A boundary condition and an absolutely convergent signed integral

The limit $C_H(u)\to1$ alone would leave an arbitrary homogeneous
term $c/W(u)$ in (7). The sieve gives the stronger boundary condition

$$
 \lim_{u\to\infty}W(u)(C_H(u)-1)=0.                            \tag{8}
$$

In fact the small primes contribute negligibly even when their errors
are taken in absolute value **before** addition. Fix
$z_0\ge\max(3,\max H)$, independent of $X$. For every fixed $N>0$,

$$
 \boxed{\quad
 \limsup_{X\to\infty}\frac1{T_X}
 \sum_{z_0<p\le X^{1/U}}\sum_{h\in H}
 \left|d_{p,h}-\frac{m_p}{k}\right|
 \ll_{H,N} U^{-N}\qquad(U\ge2).\quad}                          \tag{9}
$$

The implied constants can be very large. This estimate gives no
useful numerical bound at $U=5$.

### Proof of (9)

We spell out the uniformity in the starting depth. For a fixed
admissible pattern $E$ of size $j$, let $r_E=\rho_E(p^-)$ at the
prime immediately before $p$. At either length parameter $t=X$
or $t=X/p$ the relative error of the corresponding class count
at that old depth is
$$
 O_{E,a}\left(\left(\frac{1+\log p}{1+\log t}\right)^a\right)
 =O_{E,a}(v_p^{-a})                                            \tag{10}
$$
for $p\le\sqrt X$ and any fixed integer $a\ge 27j(j+1)+1$.
Use modulus one for the full count and modulus $p$ for each hit.
Both are coprime to the old primorial.

Here are details for using an arbitrary exponent in (10).
[ClassSieve.lean](BitstringSieve/ClassSieve.lean) proves the estimate
at $a_0=27j(j+1)+1$. Write $g_i$ for the scale of
[SieveScale.lean](BitstringSieve/SieveScale.lean) after $i$ primes.
For any $a\ge a_0$ use the absolute error majorant
$$
 E_i(t)=t\left(\frac{6a}{a+\log t}\right)^a
            \rho_E(p_i)g_i^a,\qquad t\ge1 .
$$
The weight inequality for $a_0$ continues to hold after multiplication
by $g_i^{a-a_0}$ since $g_i$ is nondecreasing. Explicitly, on adding
$q=p_{i+1}$ it yields $E_{i+1}(t)\ge (1+2\nu_q(E)/q)E_i(t)$.
At the empty sieve $E_0(t)\ge1$ by monotonicity of
$t(6a/(a+\log t))^a$. Now induct on the sieve depth for every class
coprime to the current primorial.

* If $\log t\ge 2a\log q$, each of the $\nu_q(E)$ removed
  progressions has length parameter $t/q\ge1$ and error at most
  $2 E_i(t)/q$, since $(1-\log q/(a+\log t))^a\ge1/2$.
  The parent error and all these errors fit within $E_{i+1}(t)$.
* Otherwise $g_i\ge1+\log p_i\ge\max(1,\log q)$ by Bertrand's
  bound, with $p_0=1$ as the initial sieve index.
  Hence $6ag_i\ge a+\log t$ and $E_i(t)\ge t\rho_E(p_i)$.
  The new count lies between zero and the old count. Its negative
  error is at most the old mean, and its positive error is at most
  the old error plus $\nu_q(E)/q$ times the old mean.

Finally $g_i\le3(1+\log p_i)$. This proves (10) with any such $a$.
Only the choice $a=a_0$ is in the existing Lean class estimate.

Apply (10) both to $H$ and to the singleton, with the same large
$a$. In particular, writing $s^\pm=B^\pm/(X\rho_1(p^\pm))$ and
$d_1=B^- - B^+$, we have
$$
 d_{p,h}=\frac{Xr_H}{p}(1+O(v_p^{-a})),\qquad
 s^-=1+O(v_p^{-a}),\qquad d_1=\frac{Xr_1}{p}(1+O(v_p^{-a})).
$$
The singleton recurrence gives the extra factor $1/p$ that is
needed for summation,
$$
 s^- -s^+=\frac{d_1-B^-/p}{Xr_1(1-1/p)}=O(v_p^{-a}/p).
$$
Since $M^\pm=X\rho_H(p^\pm)(s^\pm)^k$, the exact change is
$$
 \frac{m_p}{k}=\frac{Xr_H}{p}(s^-)^k+
 \frac{Xr_H(1-k/p)}{k}\big((s^-)^k-(s^+)^k\big).
$$
Both singleton biases are bounded. Subtracting and using
$r_H\ll_H(\log p)^{-k}$ gives
$$
 \frac{|d_{p,h}-m_p/k|}{T_X}\ll_{H,a}\frac{v_p^{k-a}}p .
$$
Each band $V\le v_p<2V$ has bounded reciprocal prime sum by
Mertens' product (also when the endpoints are bounded).
Sum over $V=2^j U$ with $a>k+N$ to get (9).

### Integrating back to the square

At the fixed initial cutoff $z_0$ periodicity gives $A-M=O_H(1)$
with $z_0$ chosen as a function of $H$. Now (3) and (9) give (8),
even with $O_{H,N}(u^{-N})$ in place of convergence to zero after
taking the subsequence limit. On each compact band the measures
with masses $m_p/T_X$ converge to $W'(u)\,du$ by telescoping
$W_X$. By (9), their differences from the corresponding actual
loss measures have summable tails in total variation. More explicitly,
on $[U,V]$ test the signed differences against continuous functions
bounded by one, use (9), then let $V$ tend to infinity. Thus (7)
gives the absolutely convergent identity
$$
 \boxed{\quad W(u)(C_H(u)-1)
    =-\int_u^\infty W'(t)\,[G_H(t)-1]\,dt .\quad}              \tag{11}
$$

Since $b(2)=1$, one obtains
$$
 C_H(2)=1-\int_2^\infty W'(t)\,[D(t)^{k-1}K_H(t)-1]\,dt.         \tag{12}
$$

For starts below $X$, the cutoff $\sqrt X$ leaves only prime
members above the cutoff and possibly 1, apart from $O_H(1)$ starts
at the upper edge where a shifted member can exceed $X$. Prime
tuples with a small member cost $O_H(\sqrt X)$, negligible on the
scale $T_X$. Thus $C_H(2)$ is a subsequential limit of the actual
prime-tuple count divided by $T_X$. This agrees with the normalization
in [the transfer to the paper's windows](transfer/WINDOWS.md) after
removing the singleton bias.

* The integral in (12) less than one for **one** limiting profile
  implies infinitely many prime tuples. If there are only finitely
  many, it must equal one for **every** profile. Equality can also
  occur for infinite sets of zero relative density.
* Vanishing of the integral for **every** limiting profile gives the
  Hardy–Littlewood asymptotic. It does not force the integrand to
  vanish.
* A flat profile $C_H\equiv1$ is equivalent to $K_H=D^{1-k}$ almost
  everywhere, using (8). This stronger target distinguishes the
  effects of the pattern transformation throughout the sieve.

There is also a local necessary condition for extinction. Suppose
$C_H(2)=0$, and put $a=\sup\{u\ge2:F(u)=0\}$. By (8) and
monotonicity, $2\le a<\infty$ and $F>0$ to its right.
For $a<s<V$, (7) gives
$$
 \int_s^V\frac{kD(t)}{t}\frac{G_H(t)}{C_H(t)}\,dt
   =\log\frac{F(V)}{F(s)}\ \ge\ \log\frac1{s-a}-O_{H,V}(1).
$$
The last inequality uses the local Lipschitz bound on $F$. Thus an
upper bound on **relative** losses which is integrable up to every
possible first zero would suffice. The absolute bound (5) alone
allows this divergence. The [earlier positive lower bound at the
fifth root](transfer/LOWER.md) ensures $F(5)>0$ for pairs, so
$a<5$ in that case.

## 5. What the transformed twin counts measure

For $2<u\le3$,
$$
 b(u)=1+\log(u-1),\qquad
 D(u)=\frac{u}{(u-1)(1+\log(u-1))}.
$$
At a fixed $u$ strictly between 2 and 3, surviving cofactors
$r$ are primes $\ge p$ apart from 1. In contrast, the other
member $pr\pm2$ can be prime or the product of two primes
$\ge p$. This asymmetry explains why treating the transformed
pattern as a fixed small gap at scale $u-1$ is unjustified.
It also suggests a specific test at the border. For a flat twin
profile one needs
$$
 \lim_{\epsilon\downarrow0}\frac1\epsilon
     \int_2^{2+\epsilon} K_{\{0,2\}}(t)\,dt=\frac12.
$$
This takes the large-$X$ subsequence limit first. A numerical test
in the very last few primes can have a large endpoint bias.

### Connection with the prime and semiprime counts

Take $X=p_N^2$, $u=2+\epsilon$ and $\alpha=2/u$ with
$15/16\le\alpha<1$. Use $M_{N,h}(\alpha)$ for the
[mixed count](MIXED.md) in which the member at offset $h$ is
composite and the other is prime. For either offset the
corresponding initial part of the limiting measure satisfies
$$
 \limsup_{X\to\infty\ \mathrm{along\ the\ subsequence}}
 \left|\frac{M_{N,h}(\alpha)}{T_X}
             -\int_2^{2+\epsilon}\frac{t}{(t-1)^2}K_h(t)\,dt\right|
       \ll \epsilon^2 .
$$
Indeed, on changing from the moving to the fixed cutoff the
survivor sets are nested, up to bounded endpoint corrections.
Their difference has size $o(T_X)$ by Section 3. Apart from
$O(\sqrt X)$ small starts and bounded edge effects, a mixed
survivor disappears at exactly the least prime of its composite
member, in $[2,2+\epsilon)$ in the $v_p$ coordinate. The extra
hits in that band have both members composite. They are bounded
by the [quadratic estimate](QUADRATIC.md) at the moving cutoff,
since the latter is no deeper than the fixed one. Here
$1-\alpha=O(\epsilon)$ and the full window expectation is
asymptotic to $4e^{-2\gamma} T_X$. The density in the integral
is (6) with $k=2$ and $\omega(t-1)=1/(t-1)$.

Thus, up to $O(\epsilon^2)$, the integral is
$2\int_2^{2+\epsilon}K_h(t)\,dt$ by boundedness from (5)–(6).
For example, the upper bound in [MIXED.md, §5](MIXED.md#5-upper-bound-with-constant-four)
gives $\limsup_{\epsilon\downarrow0}\epsilon^{-1}
\int_2^{2+\epsilon} K_h(t)\,dt\le2$ since
$\log((2-\alpha)/\alpha)=\log(1+\epsilon)$.
The predicted first-order mixed coefficient in either orientation
would correspond to an average of $1/2$ for that offset. A flat
diagonal profile alone specifies only the average of both offsets.

### A finite experiment

For a band of sieve steps, let $Q$ be the sum of the **transformed**
models $l_{p,h}S_H(p^-)(B_{p,h}/l_{p,h})^k$ over its primes and anchors.
The observed column is $\sum d_p/Q$, a weighted average on the
smaller intervals. The comparison column is $\sum m_p/Q$, the
value that would leave the unscaled difference $A-M$ unchanged.
Their quotient is the actual to model loss ratio. All counts use
a single prefix. These are different samples from the moving
prime-square windows in [SURVIVAL.md](SURVIVAL.md).

At $X=10^9$ for twins, using the direction of increasing primes,

| $u$ from | to | Hits at 0 | Hits at 2 | Observed | Comparison | Loss ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 3,869,723 | 3,869,583 | 0.998957 | 0.998971 | 0.999986 |
| 4 | 3 | 3,208,621 | 3,207,639 | 1.020937 | 1.021092 | 0.999848 |
| 3 | 2.5 | 1,449,178 | 1,450,567 | 0.900268 | 0.900763 | 0.999450 |
| 2.5 | 2.25 | 739,423 | 739,326 | 0.721873 | 0.722569 | 0.999036 |
| 2.25 | 2 | 486,204 | 486,517 | 0.798471 | 0.804083 | 0.993021 |

The final band illustrates the importance of the order of limits.
The comparison itself turns upward. As $p$ approaches $\sqrt X$,
the interval below $X/p$ contains fewer primes above the old cutoff,
and both numerator and denominator in a transformed correlation
can be small. The band ratio does not estimate a point value at 2.

Over $5\to2$ the signed sum in (3) is $-0.003206$ times the final
model, while the sum of $|d_{p,h}-m_p/2|$ before cancellation is
$0.028668$ times that model. For $H=\{0,2,6\}$ at $X=10^8$ the
corresponding ratios are $-0.016189$ and $0.312552$. These finite
observations furnish no bound for arbitrarily large $X$.

## 6. An exact comparison with all invertible multipliers

We can now measure a specific arithmetic bias. Replace the selected
multiplier $\bar p$ in (4) by a uniformly chosen unit modulo $P$,
keeping the cofactor interval, anchor and old sieve unchanged. The
mean count is exactly
$$
 U_{p,h}=B_{p,h}\,\frac{\rho_H(p^-)}{\rho_1(p^-)}.               \tag{13}
$$
Indeed, the anchor forces $r$ to be a unit. For each such $r$, as
the multiplier $v$ runs through the units, $v^{-1}r-h$ runs once
through every residue $a$ with $a+h$ a unit. The other tests then
require the whole original pattern at $a$ by the same change of
variables as in (4). This proves (13) with no randomness assumption
on the actual prime.

The averaging is redone on the **actual** preceding bitstring at
each step. It gives a reference for the sum of the losses. The
survivors of one randomized choice are never fed into the next
step, so the reference has no a priori positivity property.

With $c=e^{-\gamma}$ define the signed excess
$$
 \mathcal E_H(X)=\frac{1}{T_X}\sum_{z_0<p\le\sqrt X}\sum_{h\in H}
                    (d_{p,h}-U_{p,h}).
$$
For example the summands for twins count, over surviving cofactors
$r$ in the two intervals, the indicators of coprimality of $pr+2$
and $pr-2$ with $P$, each centered by $\rho_2(p^-)/\rho_1(p^-)$.
The centering is computed from a complete period. **It differs
from the model loss $m_p/k$ in (9).**

### Evaluation of the comparison

There is a constant depending only on the number of offsets such
that, along the full sequence,
$$
 \boxed{\quad\frac{\pi_H(X)}{T_X}=\beta_k-\mathcal E_H(X)+o(1),
 \qquad
 \beta_k=(2c)^k-kc^{k-1}\int_2^\infty
             t^{k-1}[\omega(t-1)-c]\,dt .\quad}                \tag{14}
$$
Here $\pi_H(X)$ counts prime tuples with start below $X$.

To prove this, telescope the actual counts from $z_0$ to $\sqrt X$,
adding and subtracting the unit means (13). On a fixed compact
band inside $u>2$ the limiting **total** unit mean measure after
division by $T_X$ has density
$$
 k c^{k-1} u^{k-1}\omega(u-1).
$$
This follows from the singleton estimate in Section 3 and
$\rho_H(p^-)/\rho_1(p^-)\sim S_H(c/\log p)^{k-1}$.
The estimate extends in measure to $u=2$ because $B_{p,h}$
differs from $d_1$ by $O_H(1)$ and the singleton version of (5)
bounds $d_1$. This gives the same no-atom argument. At the other
end (10) shows $U_{p,h}=Xr_H(1+O(v_p^{-a}))/p+O_H(1)$.
Thus (9) holds also with $U_{p,h}$ in place of $m_p/k$.
The total rounding error $O_H(\sqrt X)$ is negligible.

In particular, first taking $X\to\infty$ at fixed $V>2$, then
$V\to\infty$, the normalized count after the reference losses alone
has limit
$$
 \lim_{V\to\infty}\left[ W(V)-kc^{k-1}\int_2^V
                      t^{k-1}\omega(t-1)\,dt\right].
$$
Indeed, at $X^{1/V}$ the true count differs from the model by
$O_{H,N}(V^{-N})$ on the limiting scale by (8)–(9), and the
earlier signed unit excess satisfies the same bound. These
estimates are uniform over subsequences. Since
$\omega(t)-c$ decays faster than any power by
[the classical estimate summarized by Fan](https://arxiv.org/pdf/2306.03347#page=2),
$W(V)=(cV)^k+o(1)$. Subtracting the integral of the constant part
proves (14).

### The twin constant for this comparison

Put $g(t)=\omega(t)-c$ and $A_j=\int_1^\infty t^j g(t)\,dt$.
The identity $(t g(t))'=g(t-1)$ for $t>2$ determines the moments.
Integration from 2 to infinity gives $A_0=2c-1$. Multiplication
by $t$ and integration by parts gives
$$
 A_1+A_0=-2(1-2c)-A_1+\int_1^2(1-ct)\,dt,\qquad A_1=c/4.
$$
It follows that
$$
 \boxed{\beta_2=4c^2-2c(A_0+A_1)=2c-\tfrac12 c^2
             =0.96530059129\ldots .}                          \tag{15}
$$
The corresponding threshold for any $k$ can be computed without
quadrature. For $m\ge1$ the same integration gives
$$
 (m+1)A_m=-2^m(1-2c)+m\int_1^2 t^m(1/t-c)\,dt
                 -\sum_{j=0}^{m-1}\binom mj A_j ,
 \qquad
 \beta_k=(2c)^k-kc^{k-1}\sum_{j=0}^{k-1}\binom{k-1}j A_j .
$$
For example $\beta_1=1$ and $\beta_3=0.88671270046\ldots$.

For twins, a signed excess with $\liminf\mathcal E_H(X)<\beta_2$
would give positive normalized counts along a subsequence and hence
infinitely many twin primes. Finiteness would force
$\mathcal E_H(X)\to\beta_2$. Hardy–Littlewood predicts instead
$\mathcal E_H(X)\to\beta_2-1=-0.03469940871\ldots$.
The comparison constant is **not a lower bound** on the prime
count. Controlling the actual inverse multipliers is the open step.

[Conditioning on part of the preceding primorial](INVERSE_PROJECTION.md)
gives a limsup bound of 0.7068 for the signed excess when the actual
inverse is kept through the sixth root and the remaining unit choices
are averaged. The difference from the full excess has a primitive
character expansion. Its low conductors cancel in aggregate.

For clarity, the signed quantity in this test for $H=\{0,2\}$ is
$$
 \mathcal E_H(X)=\frac{1}{T_X}
 \sum_{z_0<p\le\sqrt X}\ 
 \sum_{h\in\{0,2\}}\ 
 \sum_{\substack{r\in J_{p,h}\\(r,P)=1}}
 \left[\mathbf 1_{(pr+2-2h,P)=1}-
        \prod_{2<\ell<p}\frac{\ell-2}{\ell-1}\right].
$$
Here $P$ changes with $p$, and the product is over odd primes.
The $h=2$ term uses $pr-2$ even though the cofactor interval is
shifted to enforce $0\le pr-2<X$. The term $p=2$ in the density
ratio contributes a factor one.

There is a useful further simplification peculiar to gap two.
Unify the cofactor intervals at a cost $O(\sqrt X/T_X)=o(1)$.
For each remaining $r$, put $n=pr$ and let $\chi_3(n)$ be $1$
for $n\equiv1\bmod 3$ and $-1$ for $n\equiv-1\bmod 3$.
Exactly one of $n-2,n+2$ is already excluded by 3. Its counterpart
is $n-2\chi_3(n)$. The two copies of the centering term absorb
the factor $1/2$ at 3. Therefore
$$
 \boxed{\quad \mathcal E_{\{0,2\}}(X)=
 \frac{1}{T_X}\sum_{z_0<p\le\sqrt X}
 \sum_{\substack{1\le r<X/p\\(r,P)=1}}
 \left[\mathbf 1_{(pr-2\chi_3(pr),P)=1}-
           \prod_{3<\ell<p}\frac{\ell-2}{\ell-1}\right]+o(1).
 \quad}                                                       \tag{16}
$$
The two trials have become one test on the unique neighbor of
$pr$ in its pair $\{6j-1,6j+1\}$. This also explains why treating
the two orientations as independent would introduce a spurious
source of variance.

The relation to (1) is especially simple. At a fixed $u>2$ the
ratio of observed losses to the unit mean in shrinking bands tends
almost everywhere along the subsequence to
$$
 \left(\frac{\omega(u-1)}c\right)^{k-1} K_H(u).
$$
Thus a flat original profile requires this ratio to be
$(\omega(u)/c)^{k-1}$. For twins it approaches $e^\gamma/2$ at
the square. The factor $1/2$ in Section 5 uses the **cofactor
singleton model** as denominator. The two comparisons are consistent.

### Numerical check of the unit comparison

The script uses $z_0=\max(3,\max H)$ in this experiment, which
suffices because each subsequent prime exceeds every offset.
Changing the fixed starting cutoff in (14) changes its normalized
signed sum by $o(1)$ by periodicity. The finite scale here is
$\widehat T_X=S_H(\sqrt X)X/(\log X)^k$. The reference is
$(A(z_0)-\sum U_{p,h})/\widehat T_X$, and the final column
counts actual survivors at $\sqrt X$ on the same scale.

| $X$ for twins | Reference | Signed excess | Final |
|---:|---:|---:|---:|
| $10^6$ | 1.140705 | −0.035011 | 1.175716 |
| $10^7$ | 1.112968 | −0.045875 | 1.158844 |
| $10^8$ | 1.091653 | −0.039405 | 1.131058 |
| $10^9$ | 1.075236 | −0.038471 | 1.113707 |

The reference is still appreciably above its limiting value.
The signed excess is negative in these examples. No inference
about its eventual sign follows.


## 7. Verification

[CorrelationFlow.lean](BitstringSieve/CorrelationFlow.lean) proves
the finite count, modular change of variables, preservation of period
counts, normalized recurrence, telescoping identity, class bounds
and the two-interval example. `profile_equation` and
`delayed_derivative` check the calculus given the derivative inputs.
The limit, measure, large-exponent, integral and unit-average
arguments in Sections 3–6 are mathematical proofs outside the Lean build.

Run from this directory with Python and NumPy.

```sh
python checks/test_correlation_flow.py
python checks/correlation_flow.py 1000000000
python checks/correlation_flow.py 100000000 --pattern 0 2 6
```

[The check](checks/test_correlation_flow.py) compares independent
gcd counts with least-factor histograms, explicit cofactors and
transformed offsets. It checks the identities with rational
normalizations, enumerates all unit multipliers for small primorials
and checks (15) numerically by integration of the delay equation.
[The experiment](checks/correlation_flow.py) uses
integer counts and floating-point models.
