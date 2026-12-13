# Occupied and missing members on the cubic lattice

The [mixed fourfold comparison](FOURFOLD_RELATIONS.md#43-fix-the-two-member-orbit)
leaves a direct question. Does the sum of the centered mass
at the unique band members agree, to $o(1)$, with its sum at
the unique missing members? I get a restriction on where
the two lists can interact, using the arithmetic of the
other two members of each orbit.

* The neighboring fractions give a primitive point $(P,Q)$
  on the lattice $P\equiv\zeta Q\bmod p$. Its integer label
  is $\nu=(P^2+PQ+Q^2)/p$. Let $A_\nu$ be the sum of the
  absolute distinguished scores of **both** types at that
  label. Then $\sum_\nu A_\nu^2\ll K^{-107/660+o(1)}$.
* We can discard every pair whose labels differ by at most
  $K^{3/20}$, and every pair with
  $|PQ'-P'Q|\le pK^{1/16}$, in the square of the signed
  difference. The combined absolute cost is
  $O(K^{-2/165+o(1)})$.
* This gives a criterion using **two** independent arithmetic
  samples. Among the remaining pairs, the sum for different
  types must be at least that for equal types up to $o(1)$.
  The other inequality follows from the square. The required
  lower bound remains open.

The key estimate combines two counts. Small labels allow
only a few possible lattice points. Large labels permit
few ways to scale their factors back into the grid.
The bounds are analytic arguments for review, using the
earlier estimates in this project. The [Lean companion](BitstringSieve/MixedOrbitNorms.lean)
checks finite steps. The Hardy–Littlewood conjecture remains open.

## 1. Two scores with the same sign convention

Keep the [original law and masses](CUBIC_ROTATIONS.md#1-the-three-masses)
at gap two. Thus $p\asymp K^4$ is prime, $p\equiv1\bmod6$,
$\Gamma=\mathbb F_p^\times/\{\pm1\}$, $\zeta$ is a nonidentity
cube root of unity, $J=\lfloor\sqrt p/2\rfloor$ and
$h(g)=\mathbf1_{K<\mathfrak h(g)\le J}$ uses the least maximum
of positive numerator and denominator representing $g$ up to
sign. Use the original anchor weight $W=1$. We allow three
lists $C$, all clean pairs $C_0$, the list $C_6$ with six
different rows and six different columns, or $C_{30}$ also
requiring 30 different inputs. Write
$$
 w(g)=\frac{C(\zeta g)+C(\zeta^2 g)-2C(g)}3 .
$$

Index the partial cubic orbits by $i$. In each choose $z_i$
to be the member of different occupancy from both others.
Call its type $+$ if it is in the band, type $-$ if it
is missing. Let $w_i=w(z_i)$ in **both** cases, and put
$$
          L=\sum_{i:+}w_i,\qquad R=\sum_{i:-}w_i,\qquad S=L-R .
$$
The sum of $w$ on a whole orbit is zero. In a doubly
occupied orbit the two band scores therefore sum to
$-w_i$. In the [fourfold notation](FOURFOLD_RELATIONS.md#1-the-comparison-at-the-prescribed-phase)
we have $L=S_1$ and $R=-S_2$. In particular
$$
 S=\sum_{g\in\Gamma} h(g)w(g)
   =\sum_g C(g)\left(\frac{h(\zeta g)+h(\zeta^2g)-2h(g)}3\right).
                                                                    \tag{1}
$$
This is $\Delta(F)$ exactly for $C_0$, and differs from it
by $O(K^{-1/130+o(1)})$ for $C_6,C_{30}$ by
[the separation estimates](CUBIC_ROTATIONS.md#5-which-orbits-still-matter).

The two neighbors of $z_i$ are both outside the band for
type $+$ and both inside for type $-$. This gives two
expressions on the same set of ratios.
$$
 \begin{aligned}
 L&=\sum_g w(g)(1-h(\zeta g))(1-h(\zeta^2 g)),\\
 R&=\sum_g w(g)h(\zeta g)h(\zeta^2 g).
 \end{aligned}                                                    \tag{2}
$$
Empty and full orbits drop out after summation. The
parametrization below uses only the one distinguished
member on each partial orbit.

## 2. A primitive point for each orbit

### 2.1. Take both neighbors, including those outside the band

Every class has a positive coprime representative with
both coordinates at most $N=\lfloor\sqrt p\rfloor$.
Indeed among the $N+1$ multiples of a unit from zero
through $N$, two cyclically consecutive residues have
distance at most $p/(N+1)<N+1$. Take absolute differences
in residues and indices, use the sign quotient, and
divide by the gcd. Choose a representative of minimum
height, breaking ties by the smaller coordinate, then by
the numerator. All arguments below allow any fixed choice
among ties.

Write $\zeta z_i=[a/b]$, $\zeta^2 z_i=[c/d]$ in these
representatives. Set
$$
 x=\gcd(a,c),\quad y=\gcd(b,d),\qquad
       a=xr,\quad c=xs,\quad b=yt,\quad d=yu.
$$
Now $st$ and $ru$ are coprime. The four required coprimalities
follow from $(r,s)=(t,u)=1$ and the two reduced fractions.
Since $[bc/(ad)]=[\zeta]$, exactly one sign gives
$$
   P=\pm st,\qquad Q=ru>0,\qquad P\equiv\zeta Q\pmod p.
$$
In particular $(P,Q)=1$. This removes **both** common scales
from the two cross products. Define
$$
   \boxed{\nu_i=\frac{P^2+PQ+Q^2}{p}\in\mathbb Z_{>0},\qquad
                     \nu_i(xy)^2\le3p .}                       \tag{3}
$$
Integrality follows from $\zeta^2+\zeta+1=0$. The bound
uses $xy|P|=bc\le p$ and $xyQ=ad\le p$. The form is the
Eisenstein norm of $P-\omega Q$ for a complex primitive
cube root $\omega$. In particular a prime $\ell\ne3$
dividing $\nu_i$ must be $1\bmod3$, since $P/Q$ has
order three modulo $\ell$. The prime 3 can occur only
once, as $P\equiv Q\bmod3$ gives
$P^2+PQ+Q^2=(P-Q)^2+3PQ$ with $3\nmid PQ$.

### 2.2. Few points per label

For any given $\nu$ there are $K^{o(1)}$ possible primitive
points. Put $m=p\nu$. Since $Q$ is coprime to $m$ the
residue $P/Q\bmod m$ is a root of $T^2+T+1$. There are
at most $2^{\omega(m)}$ such roots, now writing $\omega(m)$
for the number of different prime divisors. Away from 3
each root modulo a prime is simple, so has one lift at
each successive power by the linear expansion. Modulo 3
there is one root and none modulo 9. Use the Chinese
remainder theorem and the elementary divisor bound.

For two points giving the same root the determinant
$PQ'-P'Q$ is divisible by $m$. Both squared Euclidean
lengths are at most $2m$ by
$P^2+PQ+Q^2\ge(P^2+Q^2)/2$. Nonparallel points have sine
of their angle at least $1/2$. Parallel primitive points
with positive second coordinate coincide. Thus only
boundedly many points give that root. For each point
there are again $K^{o(1)}$ possible factorizations
$|P|=st$, $Q=ru$.

The same determinant argument with modulus $p$ shows
that among **all** the distinct points with $\nu\in[T,2T)$
the angular spacing is $\gg 1/T$, allowing angles modulo
$\pi$. We use this later for pairs of different labels.

### 2.3. Short boxes of scales

For one fixed factorization, the distinguished ratio is
$$
 z_i=[\zeta^{-1}(r/t)(x/y)],\qquad
   x\le X=\frac{N}{\max(r,s)},\qquad
   y\le Y=\frac{N}{\max(t,u)} .
$$
For $\nu\in[T,2T)$ we have
$$
               XY\ll m_T=\frac{K^2}{\sqrt T},                  \tag{4}
$$
because the product of the two maxima is at least
$\max(|P|,Q)\gg\sqrt{pT}$. In estimates we enlarge $m_T$
by an absolute factor if needed to ensure $m_T\ge1$.
Enlarging the boxes by dropping coprimality, tie-breaking
and occupancy conditions is safe for the upper bounds.
The actual indices still have distinct $z_i$.

## 3. Squared mass across labels

Let $A_\nu=\sum_{\nu_i=\nu}|w_i|$ and
$B(T)=\sum_{T\le\nu<2T}A_\nu^2$. I get
$$
 \boxed{B(T)\ll K^{o(1)}
       \min\left(K^{31/80}T^{-1/2},\
                 K^{-10/21}T^{2/7}\right).}                     \tag{5}
$$
First use $C_0$ or $C_6$. The
[improved squared mass](FOURFOLD_RELATIONS.md#23-the-threshold-for-four-factors)
bounds $\sum_i |w_i|^2$ by $K^{-129/80+o(1)}$. This
holds also for missing members. The proof bounds the
square over **all** ratios before selecting a sublist.
By Section 2 each fiber contains at most $K^{o(1)}m_T$
indices. Cauchy in each fiber gives the first term of (5).

### 3.1. Any selected labels in a dyadic interval

Select any $q\ge1$ labels from this interval. Write $m=m_T$.
The sum of their $A_\nu$ is at most
$$
 K^{o(1)}\left(
 K^{-31/12}qm+
 K^{-145/72}q m^{5/6}+
 K^{-23/21}q^{6/7}m^{3/7}\right)                               \tag{6}
$$
up to a fixed factor. This is where the two reduced
cross products enter the estimate.

Group factorizations by dyadic sizes of $X,Y$, at most
$O(\log^2 K)$ groups. In one group all boxes fit into
translates of a common rational box $[1,X_0]/[1,Y_0]$
with $X_0Y_0\ll m$. For the centered scores include the
three rotations of each translate. Let $\Omega$ be the
union of these sets for the group and $M=|\Omega|$.
The number of translates is $q K^{o(1)}$ at most, so
$M\ll q m K^{o(1)}$.

For a quotient of two ratios from fixed translates,
both unreduced cross products are $O(m)$ with at most
$K^{o(1)}$ decompositions. The [lattice count](PRIME_COSETS.md#2-short-ratios-in-a-subgroup)
bounds its multiplicity at $g$ by
$K^{o(1)}(m^2/p+m/\mathfrak h(g/c))$ up to constants,
for the relative translate $c$. Summing with weight
$1/\mathfrak h(g)$ as in the
[rational height estimate](CUBIC_ROTATIONS.md#3-rational-heights-admit-a-longer-cutoff)
gives $K^{o(1)}(m^2/K^2+m)\ll K^{o(1)}m$. Indeed
$\sum_g1/\mathfrak h(g)\ll K^2$,
$\sum_g1/\mathfrak h(g)^2\ll\log(2K)$, and Cauchy
handles the product of the two reciprocal heights.
Thus
$$
 \mathcal W(\Omega)=\sum_{g,g'\in\Omega}
           \frac1{\mathfrak h(g/g')}\ll K^{o(1)}q^2m,\qquad
 V=K^9 M^2+K^{11}\mathcal W(\Omega)
                     \ll K^{11+o(1)}q^2m .
$$
Apply the [two-degree estimate (12)](CUBIC_ROTATIONS.md#24-the-other-degree-levels)
$$
 \sum_{g\in\Omega}|C(g)|\ll K^{o(1)}
 \left(K^{-31/12}M+K^{-277/72}V^{1/6}M^{2/3}
                         +K^{-122/21}V^{3/7}\right).
$$
A ratio occurs at most three times in the actual rotated
list of distinct distinguished indices. Substitution
and summation over the dyadic groups prove (6).

### 3.2. Sum the ranks

In decreasing order of $A_\nu$, a block of ranks $q$
through $2q-1$ has squared sum at most the square of
the mass of the first $q$ ranks divided by $q$. Squaring
(6), paying a constant for the three terms, all resulting
powers of $q$ are positive. Take $q\ll T$ and use
$m\ll K^2/\sqrt T$. Summing dyadically gives
$$
 \begin{aligned}
 B(T)&\ll K^{o(1)}
   \left(K^{-31/6}Tm^2+K^{-145/36}Tm^{5/3}
                       +K^{-46/21}T^{5/7}m^{6/7}\right)\\
 &\ll K^{o(1)}
   \left(K^{-7/6}+K^{-25/36}T^{1/6}+K^{-10/21}T^{2/7}\right).
 \end{aligned}
$$
The last term dominates, proving (5). For $C_{30}$ the
[total cross-input error](CUBIC_ROTATIONS.md#2-a-bound-for-selected-ratios)
is $O(K^{-1+o(1)})$ in first norm. Taking cubic differences,
absolute values and grouping by label costs at most a
constant times this in the first norm of the change.
Its squared second norm is $O(K^{-2+o(1)})$, absorbed
in both bounds of (5) for $1\le T\le 3p$.

The two terms meet at $T=K^{1451/1320}$, or
$m=K^{3829/2640}$. Consequently
$$
                  \boxed{\sum_\nu A_\nu^2
                         \ll K^{-107/660+o(1)}.}                \tag{7}
$$
This bounds the total absolute product mass of all ordered
pairs at the same label, even across the two types.

For later use the sum on any $q$ labels, without a
dyadic restriction, is
$$
       \sum_{\nu\ {\rm selected}} A_\nu
           \ll K^{-5/21+o(1)} q^{9/14}+O(K^{-1+o(1)}).         \tag{8}
$$
For $T\le q$ use Cauchy with the second bound of (5).
For $T>q$ apply (6) to the selected labels in the block
with $m\ll K^2/\sqrt q$, and add the transfer error just
once for $C_{30}$. The three exponents of $q$ are
$1/2,7/12,9/14$ with coefficients of respective orders
$K^{-7/12},K^{-25/72},K^{-5/21}$. The last dominates.
Thus any $K^{10/27-\epsilon}$ labels can be removed from
the linear sum at cost $o(1)$.

## 4. Separate the two directions

Write
$$
             k_{ij}=\frac{P_i Q_j-P_j Q_i}{p}\in\mathbb Z .
$$
This uses the **primitive** points. Both satisfy the
same signed congruence, so the division is exact.
For a pair to be retained require
$$
        |\nu_i-\nu_j|>K^{3/20},\qquad |k_{ij}|>K^{1/16}.       \tag{9}
$$
The absolute product mass of all omitted pairs is
$O(K^{-2/165+o(1)})$.

For the first exclusion, each label has $O(K^{3/20})$
neighbors. Use $2A_\nu A_{\nu'}\le A_\nu^2+A_{\nu'}^2$
and (7), with $-107/660+3/20=-2/165$. This works for
any prescribed symmetric relation with this degree bound.

### 4.1. Different length scales in the determinant test

Consider $\nu_i\in[T,2T)$ and $\nu_j\in[U,2U)$ with
$T\le U$. Use $H=K^{1/16}$. The angle modulo $\pi$
of a pair with $|k_{ij}|\le H$ lies within
$O(H/\sqrt{TU})$ of zero by the norm bounds in Section 2.
This remains an upper bound for the angular width when
it exceeds the whole angular range. By the spacing in
Section 2.2, a fixed small point has
$O(1+H\sqrt{U/T})$ possible large points. In reverse there
are $O(1+H\sqrt{T/U})$ possibilities. These bounds count
**points**, with all the fractions at a point grouped
before applying them.

At each point sum the absolute values of its scores. In
each dyadic interval the sum of squares of the point
masses is at most the corresponding $B$, since grouping
further into norm labels can only increase it. Cauchy
over edges therefore gives a cost
$$
      \ll \left(H+\sqrt H\,(U/T)^{1/4}\right)
                                  \sqrt{B(T)B(U)}.             \tag{10}
$$
The first term costs $O(K^{1/16-107/660+o(1)})$.
For the second use the small-label estimate at $T$
and the large-label estimate at $U$. The dependence
on $U$ disappears.
$$
 \sqrt H\,(U/T)^{1/4}
       K^{-5/21+31/160+o(1)} T^{1/7}U^{-1/4}
   = K^{-11/840+o(1)} T^{-3/28}.
$$
Both powers save more than $2/165$. Summing the dyadic
ranges proves the claim. Using just the global estimate
(7) on both sides would lose too much for unequal lengths.

One can instead delete all $\nu_i\le K^{7/20}$ in the
**linear** sum first. The cost by (8) is
$O(K^{-11/840+o(1)})$. On this shorter list one can raise
the determinant cutoff to $K^{7/50}$, since the second
term of (10) then has exponent at most
$7/100-5/21+31/160-(3/28)(7/20)<-1/130$.
The first term also has exponent below $-1/130$.
This variant compares the square of the shortened sum.

### 4.2. The remaining signed comparison

Let $U_{\rm same}$ and $U_{\rm cross}$ be the sums of
$w_i w_j$ over **ordered** pairs satisfying (9), with
the same and different types, respectively. They use
the same sign convention for each $w_i$ and include both
orders in the cross term. Products of weights are products
of arithmetic averages. Only the two shapes within a
single weight share their sample. We have
$$
 \boxed{(L-R)^2=U_{\rm same}-U_{\rm cross}
                         +O(K^{-2/165+o(1)}).}                  \tag{11}
$$
In particular $U_{\rm cross}\le U_{\rm same}+O(K^{-2/165+o(1)})$.
For the reverse direction, write $t_+=\max(t,0)$.
The elementary inequality $|\sqrt{s_+}-\sqrt{t_+}|
\le\sqrt{|s-t|}$ and (1) yield
$$
 \boxed{\begin{aligned}
 |\Delta(F)|&=\sqrt{(U_{\rm same}-U_{\rm cross})_+}
                                   +O(K^{-1/165+o(1)}),\\
 \Delta(F)=o(1)&\quad\Longleftrightarrow\quad
                     U_{\rm cross}\ge U_{\rm same}-o(1).
 \end{aligned}}                                                 \tag{12}
$$
This keeps the earlier separation error outside the
square, with no boundedness assumption on $\Delta(F)$.
Neither of the two retained signed sums has to be positive.
The argument controls concentration on related lattice
points. It does not show balance among the separated ones.

## 5. Arithmetic samples

### 5.1. Restore the original weight

The [earlier separated archive](checks/cubic_rotations.csv)
excluded parallel anchor cells. I computed the
[parallel contribution](checks/cubic_parallel.csv) using the
same trace products, active vectors, denominator law, signs
and directions at $K=6$, $p=1297$. The coordinate test
permits 450 unordered anchor-cell pairs, of which 435 were
already included. The remaining 15 are pairs of different
diagonal cells in this grid. The exact ordered rectangle
comparison restores both orientations, including the
30-input mask before summation. Adding the two ratio
archives gives $W=1$ for each separated list.

For $C_0$ I used the [unrestricted clean correlations](checks/mobius_correlations.csv)
at all archived primes with a nontrivial cube root.
The table reports $10^9$ times the values in the
[summary](checks/orbit_norms.csv), which already include
the common factor 256. The counts under $+$ and $-$
refer to orbits, with one score per orbit.

| $K$ | $p$ | List | $+$ | $-$ | Labels | $L$ | $R$ | $L-R$ |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 631 | $C_0$ | 56 | 8 | 13 | −946.425302 | 911.172842 | −1857.598144 |
| 6 | 1297 | $C_0$ | 102 | 30 | 28 | 62.272656 | −107.861698 | 170.134354 |
| 8 | 4099 | $C_0$ | 314 | 112 | 80 | −3.287503 | −5.695459 | 2.407956 |
| 6 | 1297 | $C_6$ | 102 | 30 | 28 | 6.762446 | 0.433209 | 6.329237 |
| 6 | 1297 | $C_{30}$ | 102 | 30 | 28 | 5.264559 | 0.481246 | 4.783313 |
| 6 | 1297 | $C_{30}$ nonparallel only | 102 | 30 | 28 | 4.242239 | 0.306629 | 3.935610 |

The [individual distinguished scores](checks/orbit_norms_detail.csv)
for $C_{30}$ with $W=1$ show 14 occupied and 16 missing
members at $\nu=1$. They give $L_1=2.347259$ and
$R_1=-0.474173$, so this label alone accounts for
$2.821432$ of $4.783313$. By (8) even a label chosen for
its large contribution costs $o(1)$ asymptotically.
The samples show different signs at different stages.
They do not support extrapolating a sign from one grid.

### 5.2. Where both types occur in one box

Grouping the 132 rows of the [detail table](checks/orbit_norms_detail.csv)
by $(r,s,t,u)=(a/x,c/x,b/y,d/y)$ gives 112 different
factorizations. Only two have both types. They are
interchanged by inversion and have $\nu=1$.

| $(r,s,t,u)$ | $(x,y)$ | Distinguished fraction | Type | $w_i$ |
| --- | --- | --- | --- | ---: |
| $(3,4,8,13)$ | $(3,1)$ | $31/30$ | Missing | −0.219926 |
| $(3,4,8,13)$ | $(7,1)$ | $12/1$ | Occupied | 0.256041 |
| $(13,8,4,3)$ | $(1,3)$ | $30/31$ | Missing | −0.219926 |
| $(13,8,4,3)$ | $(1,7)$ | $1/12$ | Occupied | 0.256041 |

For the first box the neighbors change from $9/8,12/13$
to $21/8,28/13$ as $x$ changes from 3 to 7. Both cross
the upper cutoff 18. The two scores have opposite signs,
so they reinforce in $L-R$. These four rows contribute
$0.951934$ together. They all lie in the same small label
removed by (8).

### 5.3. The size of the omitted pairs

Use the square of the units above. At these sizes the
integer cutoffs in (9) are both 1 after rounding down.
The last column is the signed contribution of the
**union** of the two exclusions.

| $K$ | List | $\sum A_\nu^2$ | $U_{\rm same}$ | $U_{\rm cross}$ | Omitted |
| ---: | --- | ---: | ---: | ---: | ---: |
| 5 | $C_0$ | 1815554.699 | 234683.394 | −1416641.050 | 1799346.422 |
| 6 | $C_0$ | 107000.290 | −21724.009 | 1117.109 | 51786.817 |
| 8 | $C_0$ | 1269.481 | −5.904 | 73.280 | 84.981 |
| 6 | $C_{30}$ | 81.248 | 12.806 | 7.076 | 17.150 |

For example the last row gives
$12.806476-7.076240+17.149846=22.880082$ up to rounding.
This is the square of the signed difference. The omitted
pairs still account for most of it on this grid.
The asymptotic error bound is not a relative estimate.

### 5.4. Reproduction and scope

Run from the Lean directory. The first command recomputes
the new parallel archive on standard output. The next
two read the saved data.

```text
python -B checks/cubic_rotations.py --parallel
python -B checks/orbit_norms.py
python -B checks/orbit_norms.py --details
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

The [calculation](checks/orbit_norms.py) chooses one
representative of each sign class, orients the two
neighbors by the cube root and uses the signed primitive
point in the determinant. The [tests](checks/test_orbit_norms.py)
check heights against an independent computation, verify
the scale and norm identities and both versions of (1),
compare the separated sums with literal ordered pairs
and regenerate both norm tables. The [rectangle tests](checks/test_cubic_rotations.py)
now also check parallel pairs by direct ordered enumeration
on a small subfamily. The full trace archives are inputs
to the norm tests.

[MixedOrbitNorms.lean](BitstringSieve/MixedOrbitNorms.lean)
checks the cubic and scale identities, norm inequalities,
fiber and rank estimates, subtraction of a neighborhood,
the signed expansion and exponent arithmetic. The
number-theoretic counting, angular spacing, input moment
estimates and asymptotic conclusions are outside Lean.

## 6. Next question

For a fixed primitive point and a fixed factorization in
Section 2.3, the type is decided by where the two dilated
neighbors fall relative to the height cutoff. I would
study the signed sum over the two free scales $x,y$
inside that box. In particular, when both neighbors cross
the upper cutoff, does the change in type compensate for
the change in the centered mass at $[\zeta^{-1}rx/(ty)]$?
The two mixed boxes at $K=6$ give reinforcement. The
first question for larger $K$ is how much mass can even
belong to boxes admitting both types once the small
labels have been removed.
