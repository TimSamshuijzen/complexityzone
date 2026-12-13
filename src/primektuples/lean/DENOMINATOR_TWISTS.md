# A second character from the denominator product

The [short shifted sum](EVEN_RATIOS.md#8-the-next-arithmetic-estimate)
asks about the constant vector at gap two. I keep both
triangular matrices fixed and introduce a second variable
by changing the two denominators in opposite directions,
$$
                    (d,e)\longmapsto(ad,e/a).
$$
This preserves their product in the field. The character
of $a$ resolves each gap ratio into a column index. Summing
over all columns recovers the original ratio exactly.

The main arithmetic result is a **uniform mean at every
fixed gap multiplier** in the new variable. An ordinary
dilation preserves the ratio $d/e$, which has bounded
multiplicity. The new change preserves $de$, which has
multiplicity $K^{o(1)}$ by the divisor bound. The two
facts control different sums.

* At **each** denominator character we can sum any interval
  of the even gap ratios with error $K^{-6/5+o(1)}$, in
  every generator ordering. There is no common term to
  subtract in a single column. The same holds for any
  disjoint collection of $K^{6/5-\epsilon}$ such intervals
  with total error $o(1)$.
* The joint coefficients have fourth norm
  $O(K^{-6/5}\sqrt{\log(2K)})$. Even an arbitrary choice
  of up to $K^{8/5-\epsilon}$ individual entries has
  total absolute mass $o(1)$.
* For the shorter triangular test, the entire row and
  column through the trivial characters can be removed.
  What remains is an explicit signed sum with **both**
  frequencies nontrivial. The last estimate on this sum
  remains open.

The analytic argument below is for review. Section 7
describes the finite proofs and computations.

## 1. Extending the squared amplitude

Use the [constant direction normalization](CONSTANT_DIRECTION.md#1-the-matrix-and-the-complete-estimate).
Write $N=K^2$, $p\asymp K^4$ prime, $G=\mathbb F_p^\times$,
$q=p-1$, $\Gamma=G/\{\pm1\}$ and $n=q/2$. Let
$$
 \mathcal P=\{(d,e):N<d,e\le2N,\ (d,e)=(de,1080p)=1\},
                   \qquad P=|\mathcal P|\asymp K^4.
$$
Write $c=g/1080$ for fixed $g\ge1$ and
$$
 U=-c/(d^2 e),\qquad V=c/(de^2),\qquad V/U=-d/e.
$$
The gap two is included in the amplitude below. A field
pair $(u,v)\in G^2$ is admissible here if $ux+vy$ is
nonzero and injective on the grid $[K,2K)^2$ of integers.
All the pairs $(U,V)$ are admissible for large $K$ by the
[grid argument](FIXED_TRIANGLES.md#1-the-square-and-its-surviving-terms).
We impose this particular zero extension to keep the
partner mean estimate available over the entire field.

Write $T_1,T_2$ for the scalar forms of the first matrix
and $T_1,S_2$ for those of the second, with each two of
the three distinct forms linearly independent. Keep the
chosen set $\mathcal B$ of $B\ll K^4$ primitive vectors
of height $O(N)$ from the previous calculation. Set
$$
 \begin{aligned}
 Z(u,v)&=N^{-2}\sum_{b\in\mathcal B}
         F_{v/u}\big(2uT_1(b),2uT_2(b)\big),\\
 W(u,v)&=|Z(u,v)|^2
 \end{aligned}
$$
on admissible pairs and set both to zero otherwise.
Here $F_\lambda$ is the signed sum for exactly one common
cell, with the partner scalar $2uS_2(b)$ and its complete
mean subtracted, including the individual scalar exclusions.
The grid transpose gives $W(v,u)=W(u,v)$. Indeed for the
actual term every input uses $2(ux+vy)$ times its form,
and the mean is unchanged by rescaling the free scalar.
In particular $\mathcal C=\mathbb E_{de}W(U,V)$, the
squared norm of the original constant-vector sum.

We will use
$$
            \mu_0:=\mathbb E_{u,v\in G} W(u,v)\ll K^{-6/5}.    \tag{1}
$$
To justify the extension from the denominator sample, take
the [complete moment proof](EVEN_RATIOS.md#6-the-complete-moment)
before restriction to the sampled directions. Its expanded
bound already sums over every $\lambda\in G$ by positivity.
Dividing by $q$ in place of $P$ costs a bounded factor.
On all injective nonzero grids the
[partner estimate](CONSTANT_DIRECTION.md#44-partner-centering)
is uniform, since its scalar Gram and singleton estimates
only require distinct nonzero labels. The other directions
have been set to zero. For each $\lambda$, the map
$(u,b)\mapsto(2uT_1(b),2uT_2(b))$ has bounded multiplicity
by the [primitive lift count](GAP_CHARACTER_MOMENT.md#21-returning-to-primitive-pairs).
Cauchy in $b$ costs the factor
$B p^2/(q N^4)=O(1)$ against this complete mean. This gives
(1) with the same analytic inputs as the preceding note.

## 2. Two uniform means

For $\rho,a\in G$ put
$$
 T_0(\rho,a)=\mathbb E_{de} W(\rho U/a,\rho aV),\qquad
 T(\rho,a)=\tfrac12\big(T_0(\rho,a)+T_0(-\rho,a)\big).
$$
The change of denominators is auxiliary and takes place
in the field. We do not require the changed denominators
to lie in the initial interval. Since
$T_0(\rho,-a)=T_0(-\rho,a)$, $T$ descends to $\Gamma^2$.
Swapping $d,e$ changes $(U,V)$ to $(-V,-U)$ and yields
$T_0(\rho,a)=T_0(-\rho,1/a)$. Therefore
$$
 T(\rho,a)=T(\rho,1/a),\qquad T(\rho,1)=T_0(\rho,1)
  =\|A_\rho\mathbf1\|^2,\qquad T(1,1)=\mathcal C.              \tag{2}
$$

**Proposition.** The following bounds hold with the
unaveraged variable prescribed, including at one.
$$
 \boxed{
 \sup_{a\in\Gamma}\mathbb E_\rho T(\rho,a)\ll K^{-6/5},
 \qquad
 \sup_{\rho\in\Gamma}\mathbb E_a T(\rho,a)\ll K^{-6/5+o(1)}.}   \tag{3}
$$

**Proof.** Count preimages of $(u,v)=(\rho U/a,\rho aV)$
using the full group before folding. We have
$$
      v/u=-a^2d/e,\qquad uv=-\rho^2c^2/(de)^3.                \tag{4}
$$
At fixed $a$, $d/e$ is determined. A field direction has
$O(1)$ primitive lifts in the denominator box and each
lift fixes $\rho$. At fixed $\rho$, the product $de$ lies
in at most three residue classes by the second identity.
Each class contains $O(1)$ integer products in $(N^2,4N^2]$
as $p\asymp N^2$. For each integer product $m$ there are
at most $\tau(m)=K^{o(1)}$ ordered factorizations. For
completeness, for every $\eta>0$ the factors $b+1$ in the
divisor formula are bounded by $\ell^{\eta b}$ for powers
$\ell^b$ of sufficiently large primes. The remaining finite
set of primes costs a constant depending on $\eta$.
Once $(d,e)$ is chosen, $u$ fixes $a$. Both domain sizes
are $Pq\asymp q^2$. Apply positivity, (1) and the two
multiplicity bounds, then fold the signs. This proves (3).

The overall mean $\mathbb E_{\rho,a}T$ is at most
$2\mu_0$ even without any counting of denominators. For
fixed $(d,e)$ the map $(\rho,a)\mapsto(\rho U/a,\rho aV)$
has kernel of size two after removing the constant factors.

## 3. Entire intervals of gap ratios

For $\psi,\delta\in\widehat\Gamma$ define
$$
 H(\psi,\delta)=\mathbb E_{\rho,a} T(\rho,a)
                            \overline{\psi(\rho)\delta(a)}.
$$
The first index is a gap character ratio. The second is
a character of the reciprocal change of denominators.
Inverting in one coordinate at a time gives
$$
 \begin{aligned}
 \sum_\delta H(\psi,\delta)
       &=\mathbb E_\rho \overline{\psi(\rho)}\|A_\rho\mathbf1\|^2,\\
 \sum_\psi H(\psi,\delta)
       &=\mathbb E_a \overline{\delta(a)}T(1,a).
 \end{aligned}                                                \tag{5}
$$
The first expression uses the constant vector throughout,
as in [the previous Section 8](EVEN_RATIOS.md#8-the-next-arithmetic-estimate).
It may differ from the sum of the individual right-mode
ratios. The second expression is real by (2). Both complete
sums are bounded by the appropriate mean in (3).

For every generator $\theta$ of $\widehat\Gamma$, every
cyclic interval $J\subseteq\mathbb Z/n$ and every $\delta$,
$$
          \boxed{\left|\sum_{k\in J}H(\theta^k,\delta)\right|
                       \ll K^{-6/5+o(1)}.}                    \tag{6}
$$
Indeed, the absolute value is at most
$$
 \sup_\rho\mathbb E_a T(\rho,a)\cdot
                 \mathbb E_\rho\left|\sum_{k\in J}\theta(\rho)^k\right|.
$$
The last mean is $O(\log(2n))$ by the geometric series,
with bound $n$ at the identity and $n/(2\min(j,n-j))$
at $\theta(\rho)=\exp(2\pi i j/n)$, $1\le j<n$.
This also works for an interval in the second coordinate
at fixed $\psi$. Hence even $K^{6/5-\epsilon}$ disjoint
intervals chosen from arbitrary rows and columns contribute
$o(1)$ in total, taking absolute values **per interval**.
The orderings, starts and lengths can all differ.

This does not give a direct estimate for a whole interval
of the original ratios across every column simultaneously.
There are $n\asymp K^4$ columns in (5).

### 3.1. When the denominator character varies with the ratio

There is a related estimate for slanted lines of the joint
array. Fix the generator $\theta$ in advance. Then
$$
 \mathbb E_{s\bmod n}\max_{\delta,J}
 \left|\sum_{k\in J}H(\theta^k,\delta\theta^{sk})\right|
                              \ll K^{-6/5+o(1)}.                \tag{7}
$$
This time only the first bound of (3) is needed. The
geometric series is evaluated at $\theta(\rho a^s)$.
For fixed $\rho,a$, let $m$ be the order of $a$ in
$\Gamma$. As $s$ varies the argument runs uniformly over a
rotated set of $m$ equally spaced points on the unit circle.
The mean of the largest interval kernel is
$O(n/m+\log(2m))$. Indeed the nearest point to one costs
at most $n$, and the $i$-th nearest for $i\ge2$ costs
$O(m/(i-1))$ by spacing. Bound the maximum before
integrating $T$, then use
$$
 \mathbb E_{a\in\Gamma} \frac{n}{\mathrm{ord}(a)}
                =\sum_{m\mid n}\frac{\varphi(m)}m\le\tau(n).
$$
This proves (7). For any $\epsilon>0$ the maximum is
$O(K^{-6/5+\epsilon})$ for a proportion tending to one
of slopes. The product count in (4) certifies the specific
slope zero in (6), which need not follow from (7).

## 4. A fourth moment for arbitrary joint selections

Let $\kappa,\ell$ run over **all** characters of $G$. Set
$$
 \widehat W(\kappa,\ell)=\mathbb E_{u,v\in G}
             W(u,v)\overline{\kappa(u)\ell(v)},\qquad
 M(\kappa,\ell)=\mathbb E_{de}\kappa(U)\ell(V).
$$
Then $|\widehat W|\le\mu_0$. Fourier inversion gives
$$
 H(\psi,\delta)=
 \sum_{\substack{\kappa\ell=\psi\\\ell/\kappa=\delta}}
           \widehat W(\kappa,\ell) M(\kappa,\ell).              \tag{8}
$$
In fact the input pair contributes
$(\kappa\ell)(\rho)(\ell/\kappa)(a)$ before folding.
Averaging the sign retains the even first characters and
then the second characters are even as well. If a generator
of the full dual indexes $\psi,\delta$ by $2i,2j$, the two
lifts have indices $(i-j,i+j)$ and
$(i-j+n,i+j+n)$ modulo $q$. Keeping both lifts matters.

**Proposition.** The denominator multiplier satisfies
$$
             \sum_{\kappa,\ell}|M(\kappa,\ell)|^4
                          \ll (\log(2K))^2.                    \tag{9}
$$
By orthogonality the left hand side is $q^2/P^4$ times
the number of ordered quadruples of denominator pairs with
$U_1U_2=U_3U_4$ and $V_1V_2=V_3V_4$. If $D=d_1d_2$,
$E=e_1e_2$, the product coordinates are
$$
                 \left(\frac{c^2}{D^2 E},\frac{c^2}{D E^2}\right).
$$
The map on field units $(D,E)$ has fibres of size at most
three. Indeed the ratio recovers $D/E$ and the remaining
common scale is fixed up to a cube root of unity.

Let $r(x)$ count ordered products of two integers from
$(N,2N]$ equal to $x$ modulo $p$. Discard the coprimality
conditions for an upper bound. The number of pairs of
denominator pairs at $(D,E)$ is at most $r(D)r(E)$.
Cauchy in each fibre bounds the quadruple count by
$3(\sum_x r(x)^2)^2$. Each residue has $O(1)$ integer
product lifts. A second Cauchy reduces $\sum_x r(x)^2$
to a constant times the count of integer equalities
$ab=cd$ in the same interval. Write $a/c=d/b=h/k$
in lowest terms. At height $m=\max(h,k)$ there are
$O(m)$ choices and $O((N/m)^2)$ choices of the two
integer scales. This gives
$\sum_x r(x)^2\ll N^2\log(2N)$. Now $q,P\asymp N^2$
give (9).

Applying $|z+w|^4\le8(|z|^4+|w|^4)$ to (8), each input
pair is used at most once. Thus
$$
 \boxed{\left(\sum_{\psi,\delta}|H(\psi,\delta)|^4\right)^{1/4}
            \ll K^{-6/5}\sqrt{\log(2K)}.}                       \tag{10}
$$
Here the fourth norm uses a sum with no division by $n^2$.
Hölder gives, for any set of $R$ entries even after seeing
their values,
$$
          \sum_{(\psi,\delta)\in\mathcal S}|H(\psi,\delta)|
              \ll R^{3/4}K^{-6/5}\sqrt{\log(2K)}.              \tag{11}
$$
In particular $R\le K^{8/5-\epsilon}$ costs $o(1)$. Each
original gap ratio is the sum of an entire row. The count
in (11) applies to individual joint entries.

## 5. Removing both trivial characters from the short test

Use $L=\lceil n/K\rceil$ and a generator $\theta$ of the
even characters. Define
$$
 \begin{aligned}
 P_L(\rho)&=\left|L^{-1}\sum_{j=0}^{L-1}\theta(\rho)^j\right|^2,\\
 Q_L(a)&=\sum_{\rho\in\Gamma}T(\rho,a)P_L(\rho),\\
 B_\delta&=\mathbb E_a \overline{\delta(a)}Q_L(a)
       =\frac n{L^2}\sum_{|k|<L}(L-|k|)\,H(\theta^k,\delta).
 \end{aligned}                                                \tag{12}
$$
The last equality expands the square and uses symmetry of
the weights. At $a=1$ the first two lines give precisely
the [constant-vector triangular bound](EVEN_RATIOS.md#8-the-next-arithmetic-estimate).
Since $P_L(1)=1$ and $\sum_\rho P_L(\rho)=n/L$, we have
for **every** generator
$$
 \mathcal C\le Q_L(1)=\sum_\delta B_\delta,\qquad
 |B_\delta|\le B_1=\mathbb E_a Q_L(a)
                    \ll (n/L) K^{-6/5+o(1)}=K^{-1/5+o(1)}.     \tag{13}
$$
This includes all $2L-1$ shifts in a single column. In
particular, we can discard any $K^{1/5-\epsilon}$ full
weighted columns. By (11) one may instead remove any
$K^{4/15-\epsilon}$ weighted individual entries at this
normalization, since the maximum weight is $n/L$.

Write $\mu_\rho=\mathbb E_\rho T(\rho,1)$ and
$\mu_*=\mathbb E_{\rho,a}T(\rho,a)$. Define the mixed sum
$$
 R_L(\theta)=\frac n{L^2}
       \sum_{0<|k|<L}(L-|k|)
                    \sum_{\delta\ne1} H(\theta^k,\delta).
$$
It is real by conjugate pairing. Exactly,
$$
 Q_L(1)=R_L(\theta)+B_1+\frac nL(\mu_\rho-\mu_*).              \tag{14}
$$
The subtraction of $\mu_*$ prevents counting the origin
twice. The last two terms together are $O(K^{-1/5+o(1)})$
by (3) and (13). Apply the
[earlier generator average](EVEN_RATIOS.md#31-a-single-block-that-bounds-the-full-answer)
to $T(\rho,1)$, which has mean $O(K^{-6/5})$. This gives
$$
 \mathbb E_\theta (Q_L(1)-\mathcal C)\ll K^{-1/5}\log(2K).
$$
Combining with the one-sided estimate for every generator,
$$
 \boxed{\begin{aligned}
 \mathcal C&\le R_L(\theta)+O(K^{-1/5+o(1)})
                                      &&\text{for every }\theta,\\
 \min_\theta R_L(\theta)&=\mathcal C+O(K^{-1/5+o(1)}).
 \end{aligned}}                                               \tag{15}
$$
A one-sided bound on the mixed sum for one generator
would therefore suffice. The mixed sum can be negative
at finite sizes. Neither a relative error nor a sign is
asserted in (15).

## 6. What the multiplicity estimates cannot prove

Let $\mathcal S$ consist of the original $(U,V)$ and their
simultaneous negatives. Take $W_0=\mathbf1_{\mathcal S}$.
This function is nonnegative, symmetric under the grid
transpose, supported on admissible pairs and has mean
$O(1/p)$, much smaller than (1). All the arguments after
(1) apply. Yet it gives $\mathcal C=1$ exactly and
$Q_L(1)\ge1$ for every generator. Even the mixed sum has
minimum $1+o(1)$.

A related model gives **nonnegative joint coefficients**.
Let $m(u,v)$ be the multiplicity of $(u,v)$ in the original
list together with its negatives. Using $m$ in place of
$W_0$, the even terms of (8) become
$(2P/q^2)|M(\kappa,\ell)|^2$ before adding the two lifts,
because its Fourier coefficient is the complex conjugate
of the multiplier times $2P/q^2$. If the support has
collisions the indicator and multiplicity models can differ.
The multiplicity model still gives $\mathcal C\ge1$ and
mean $2P/q^2$.

Thus estimates using positivity, sparsity of the denominator
list and small mean alone cannot answer the question. The
arithmetic issue in (8) is whether the actual transform
$\widehat W$ aligns with $\overline M$ over the remaining
frequencies. The two models here are artificial and do not
use Kloosterman sums.

## 7. Numerical and formal checks

The [calculation](checks/denominator_twists.py) forms the
entire array $W$ for the
[earlier sample](CONSTANT_DIRECTION.md#6-exact-degrees-in-the-small-boxes)
at $K=4,5,6$. It evaluates one multiplicative line at a
time, uses grid transposition, and forms the two-dimensional
Fourier transform in (8). It includes both lifts. As before
the [archive](checks/denominator_twists.csv) includes a
factor $256$ in squared quantities. The first table uses
archive units of $10^{-6}$ apart from $K,n$ and the factor.

| $K$ | $n$ | Fixed $\mathcal C$ | Sum of all absolute values | Sum of absolute column totals | Reduction factor |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 128 | 210.798 | 20285.56 | 1353.17 | 14.99 |
| 5 | 315 | 103.638 | 12039.41 | 664.57 | 18.12 |
| 6 | 648 | 59.213 | 3783.41 | 165.10 | 22.92 |

The factor divides $\sum_{\psi,\delta}|H(\psi,\delta)|$
by $\sum_\delta|\sum_\psi H(\psi,\delta)|$. At $K=6$ the
largest absolute nontrivial column total is $0.750$ in
these units, while the trivial column totals $26.394$.
The sum of absolute column totals still exceeds the
fixed answer by a factor of $2.79$. Resolving a ratio into
columns can greatly increase the initial absolute mass.
These numbers measure cancellation inside the joint array
and do not give an asymptotic rate for the original sum.

For each size take the generator minimizing $Q_L(1)$ and
keep that same generator for the entire decomposition
(14). Again use units of $10^{-6}$.

| $K$ | $L$ | $Q_L(1)$ | $B_1$ | $(n/L)(\mu_\rho-\mu_*)$ | Mixed $R_L$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 32 | 342.060 | 508.750 | −79.539 | −87.151 |
| 5 | 63 | 285.631 | 345.318 | 10.080 | −69.767 |
| 6 | 108 | 158.029 | 159.060 | 4.968 | −6.000 |

The mixed term happens to be negative in all three samples.
At these sizes the terms estimated in (13) and (14) are still
larger than the precision needed to infer its sign in a limit.
The generator above minimizes the bound at one. Minimizing
the mixed term alone is a different optimization.

The [tests](checks/test_denominator_twists.py) compare the
transform with direct moves of the denominators and with
a literal character matrix. They count product collisions,
check the two signs on nonsymmetric data, compare cyclic
windows including those crossing zero, verify the slanted
line and mixed sum identities, and check both artificial
examples. They also compare the fixed answer and its gap
mean with the [original archive](checks/constant_direction.csv).

[MixedDenominatorTwists.lean](BitstringSieve/MixedDenominatorTwists.lean)
checks the reciprocal change, the invariants (4), the
frequency change, multiplicity inequality, column and
weighted bounds, the product energy identity given
orthogonality, the two-lift inequality, the fourth-norm
selection inequality and exponents. The analytic input,
integer counting estimates and asymptotic deductions are
outside Lean. From this directory run

```text
python -B checks/denominator_twists.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

## 8. The next correlation

I would separate the two lifts in (8) according to the
characters actually seen by $d$ and $e$. Explicitly,
$$
 M(\kappa,\ell)=\kappa(-c)\ell(c)\,
   \mathbb E_{de}(\kappa^{-2}\ell^{-1})(d)
                 (\kappa^{-1}\ell^{-2})(e).
$$
If either denominator character is principal then
$\delta=\psi^3$ or $\delta=\psi^{-3}$, respectively.
For example $\ell=\kappa^{-2}$ gives
$\psi=\kappa^{-1}$ and $\delta=\kappa^{-3}$. For each such
lift the average involves a single nontrivial denominator
character, apart from the fully trivial case.
They are **specified** slopes, and (7) permits exceptions.
Conversely, lying on the line alone does not force both
lifts to have a principal denominator character.

There is a direct arithmetic interpretation without
choosing the lifts. If $s=\pm3$, the entire line satisfies
$$
 \sum_\psi H(\psi,\psi^s)=\mathbb E_a T(a^{-s},a).
$$
For $s=3$ the arguments of $W$ on the right, before
averaging the simultaneous sign, are $(a^{-4}U,a^{-2}V)$.
These are exactly the inputs at denominators $(a^2d,e)$.
For $s=-3$ they come from $(d,e/a^2)$. Thus the full line
completes one denominator within its square class while
retaining the original other denominator. The two line
sums are equal by the reciprocal symmetry in (2).

The triangular weight has a similarly precise meaning.
Define
$$
 D_s(\theta)=\frac n{L^2}\sum_{|k|<L}(L-|k|)
                              H(\theta^k,\theta^{sk}).
$$
Then
$$
 D_s(\theta)=\mathbb E_a\sum_{\rho\in\Gamma}
        T(\rho,a)P_L(\rho a^s)\ge\mathbb E_a T(a^{-s},a).
$$
Averaging over generators loses only a small additive term,
$$
 0\le \mathbb E_\theta D_s(\theta)-\mathbb E_a T(a^{-s},a)
                         \ll K^{-1/5}\log(2K).                \tag{16}
$$
Indeed apply the [interval estimate](EVEN_RATIOS.md#2-intervals-in-a-cyclic-ordering)
to the nonnegative function $b\mapsto\mathbb E_a T(ba^{-s},a)$.
Its mean is $\mu_*$ and its value at one is the full line.
The same triangular summation as in (9b) of that note gives
(16). For large $K$, the two short lines in (14) are
disjoint since $6L<n$. Their $k=0$ terms are each
$(n/L)\mu_*=o(1)$ and have already been removed there.

The next concrete question is whether the nonnegative
average $\mathbb E_a T(a^{-3},a)$ tends to zero. Equation
(16) makes this equivalent to removing these two particular
lines at cost $o(1)$ in mean over generators. The full
fixed-gap correlation and the prime-tuple conjecture remain
open.

The [follow-up on the cubic lines](CUBIC_LINES.md) removes
additional input collisions and, for the fixed matrices,
a growing set of small rational ratios across the two
copies. The correlation at the remaining inputs is open.
