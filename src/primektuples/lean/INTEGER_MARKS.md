# Putting the small primes back into the integer comparison

The [integer weight at fixed gap](TWO_COMPOSITE_DIVISORS.md#8-an-integer-weight-without-logarithms)
is independent of the roughness cutoff when written
with ordinary Möbius functions. We can put back
**all primes through the cutoff** and keep track of
their exact identities, independently on each member.
The error estimate sums absolute values over the
pairs of small parts. It leaves one cell unresolved,
the one with no small primes on either side.

## 1. Statement

Fix a positive even gap $h$ and put $L=\log X$,
$Y=\exp(\sqrt L)$, $J=\lfloor L^{1/4}\rfloor$,
$Z=Y^J$, $W=Z^2\sqrt X$, $T=X^\delta$ with
$0<\delta<1/10$. For squarefree $m$ put
$$
 \begin{aligned}
 I(m)&=P(m)-D_0(m)+E_0(m),\\
 D_0(m)&=\sum_{\substack{a\mid m\\a<m/W}}\mu(a),\\
 E_0(m)&=\tfrac12\sum_{\substack{sxy=m,\ s\le T\\x,y\le W}}
                     (\mu*\mu)(s),\\
 t(m)&=\prod_{\substack{p\mid m\\p\le Y}}p .
 \end{aligned}                                                    \tag{1}
$$
The free factors $x,y$ are ordered and $P$ denotes
the prime indicator. The support rule and prime-free
method for evaluating (1) on squarefree members still
apply by [the direct proof](TWO_COMPOSITE_DIVISORS.md#82-direct-proof-of-support).

On $X<n\le2X$ put $n_1=n$, $n_2=n+h$. Require
only that $n_1n_2$ be squarefree in the following
cell sums. For $t_1,t_2\ge1$ put
$$
   B(t_1,t_2)=
      \sum_{\substack{X<n\le2X,\ n_1n_2\ {\rm squarefree}\\
                      t(n_1)=t_1,\ t(n_2)=t_2}}
                                  I(n_1)I(n_2).
$$
Writing $\Pi_h(X)=\sum_{X<n\le2X}P(n)P(n+h)$, we have
for every $A>0$
$$
 \boxed{\quad |B(1,1)-\Pi_h(X)|+
       \sum_{(t_1,t_2)\ne(1,1)}|B(t_1,t_2)|
                    \ll_{h,\delta,A} X/L^A .\quad}                \tag{2}
$$
One may use arbitrary bounded complex coefficients on
the **pairs** $(t_1,t_2)$, with the coefficient at
$(1,1)$ multiplying the prime-pair count. One can
also sum the absolute discrepancies after any
regrouping, such as by counts in prime intervals.

The first term in (2) is the
[previous transfer](TWO_COMPOSITE_DIVISORS.md#84-fixed-even-gaps-and-an-absolute-estimate-across-the-short-factors).
It is essential to retain $\Pi_h$ there. No estimate
of the form $B(1,1)\sim\mathfrak S_h X/L^2$ has
been proved. Here $\mathfrak S_h$ is the singular
series for $\{0,h\}$.

With different parameters, [Section 7](#7-prescribing-additional-divisors-of-fixed-power-size)
also allows one to prescribe divisibility by a
number up to $X^{0.033}$ on each member, irrespective
of its factorization.

## 2. Prescribing the two small parts

Fix $J'=\lfloor J/4\rfloor$, $Z'=Y^{J'}$.
We may restrict to $t_1t_2\le Z'$. Indeed the
exceptional starts have at least $J'$ distinct
prime divisors through $Y$ on the two members.
Their number is at most
$$
     \frac{X}{J'!}\left(2\sum_{p\le Y}\frac1p\right)^{J'}
                    +O((2Y)^{J'}).
$$
This saves every log power, even after Cauchy with
divisor moments since the total absolute weight per
start is divisor bounded. The same exceptional-set
argument applies to every small-prime expansion below,
using [the one-scale estimates](ROUGH_INVERSE.md#21-elementary-error-bounds-for-the-sieve).
It suffices to have a bound on the **combined** error
over the cells. After opening or relaxing the conditions
each start has at most a fixed divisor power of possible
assignments, including the two prescribed small parts.

Only squarefree $t_1,t_2$ with primes through $Y$,
coprime to one another and to $h$, can occur. Write
$$
                    n_i=t_i m_i .
$$
Each $m_i$ is free of primes through $Y$. We call
this condition roughness and use $R$ for its
indicator, $M=\mu R$, $M_2=M*M$. In terms with
$P(n_i)$ we must have $t_i=1$. The product of two
prime indicators is exactly the term subtracted in
(2). Expand the other products in (1). We will show
that each has negligible total after taking absolute
values around the sum in each cell.

In the nonprime expressions one may drop the
squarefree restriction on rough $m_i$ at total cost
$O_A(X/L^A)$. A square then lies above $Y$ in base
and the union bound is $O_h(X/Y+\sqrt X)$ before
divisor powers. The conditions on the $t_i$ remain
in force. For fixed $t=t_i$, $m=m_i$, and $z=n_i$,
split the divisors as follows.

* In $D_0$ take $a=a_0 b$ with $a_0\mid t$,
  $b\mid m$, $b<z/(a_0W)$, giving weight
  $\mu(a_0) M(b)$.
* In $E_0$ write $t=s_0 x_0 y_0$,
  $s=s_0 b$, $x=x_0 c$, $y=y_0 a$.
  The weight is $(\mu*\mu)(s_0)M_2(b)/2$ and
  the remaining conditions are
  $$
           abc=m,\quad b\le T/s_0,\quad
           \frac{z y_0}{tW}\le bc,\quad c\le W/x_0 .              \tag{3}
  $$
  In particular $bc\le U=TW$.

Keep the selected factors $b$ or $b,c$ explicitly
rough as in the original comparison. The lower
endpoints depending on $z$ may be frozen on
$O(L^j)$ pieces to any desired accuracy as in
[the ordinary counts](TWO_COMPOSITE_DIVISORS.md#4-counting-the-ordinary-pairs).
For clarity, a changing divisor in the original
member is $a_0 b$ in the first case or $s_0 x_0 b c$
in the second. Its size must cross $z/W$.
The same exceptional-start bound thus holds for
all cells together, without paying a factor $Z'$.
In the model this freezing is optional since all
the estimates below are uniform in the frozen value.

## 3. Vanishing of the separate harmonic models

Measure reciprocal divisor densities inside $m$,
leaving the prescription of $t$ in the outside
density. Write $V=\prod_{p\le Y}(1-1/p)$.
For fixed $a_0$ the sum of $M(b)/b$ through
the moving cutoff is negligible to every log
power since $z/(a_0W)\ge X/(Z'W)>X^{0.49}$
eventually. In (3) the corresponding sum apart
from the constant coefficient is
$$
  \sum_{b\le T/s_0}\frac{M_2(b)}b
       \sum_{z y_0/(t W b)\le c\le W/x_0}\frac{R(c)}c .
$$
The inner sum equals
$$
                 V\log(W^2 s_0 b/z)+O_N(L^{-N})                   \tag{4}
$$
for every fixed $N$. The lower limit is at least
$X/(Z'WT)>X^{0.39}$ for large $X$, and the interval
is nonempty since $W^2>3X$. Sum the short markers
on $c$ with rounding by an integral as in
[the harmonic estimates](TWO_COMPOSITE_DIVISORS.md#3-the-harmonic-sums).
Both the zeroth and first log moments of $M_2$
are negligible through $T/s_0\ge X^{\delta/2}$ by
the same box argument as in
[the two-free-factor calculation](TWO_COMPOSITE_DIVISORS.md#72-the-model-of-the-removed-term).
Thus both individual models vanish to arbitrary
log precision, uniformly in the small factors.
All their outside coefficients and factorizations
are bounded by divisor powers of $t$. The cell
density contributes $1/(t_1t_2)$ up to log powers,
so all model errors are summable in absolute value.

## 4. Two divisor expressions

For these terms sieve the residual $m_1,m_2$ jointly
with at most $J'$ small primes in each marker product.
There is one class of starts modulo $t_1t_2$.
Writing $n=n_0+t_1t_2 j$, each residual $m_i$ is
affine in $j$ with slope $t_{3-i}$. At a prime
dividing the slope the constant is a unit since
the prime does not divide $h$. Thus each marker
prime gives at most two distinct roots on $j$.
A coincident root is counted once. A specified
root for a marker $v\le Z'$ gives a class of
starts modulo
$$
                           t_1t_2 v .
$$
This also treats a marker prime dividing its own
prescribed small part, when a square can occur
after relaxation.

The selected rough moduli $e_i$ in $m_i$ are $b$
or $bc$ above. They are coprime to the entire
small modulus. Between positions they must also
be coprime. In the model remove this last condition
at cost $O(XL^{O(1)}\sum_{p>Y}p^{-2})$ after summing
the cells. The resulting density for a marker root
is $1/(t_1t_2 v e_1 e_2)$ in the original start.
All outer reciprocal sums with multiplicities
are bounded by fixed log powers, as required in
Section 3.

For two $D_0$ terms use ordinary progression counts
with $e_i\le D=3X/W$. The total rounding cost is
$\ll D^2(Z')^2 L^{O(1)}$, which saves every log
power. If one side is $E_0$, take it first. In the
variable $m_1=abc$, after division by $t_1$, the
condition on the start gives one class modulo
$t_2 v e_2$. The class modulo $e_2$ is a unit
because the shift is fixed and $e_2$ is rough.
There is no unit requirement modulo $t_2 v$.
Keep $(bc,t_2 v e_2)=1$, expand the roughness of
$c$ by another marker and restore it in the model.
The [inverse rectangle estimate](DOMINANT_DIVISOR.md#31-a-rectangle-estimate)
and the [summation of its errors](TWO_COMPOSITE_DIVISORS.md#4-counting-the-ordinary-pairs)
apply with $t_2 v$ as extra modulus and free length
at most $U/b$. The change of variable from $m_1$
to $n_1$ contributes $1/t_1$ to the main density.
The total error including all small-part choices
is $X^{o(1)}(T U^{3/2}+U^{3/2})$, with a strict
power saving since $\delta<1/10$. The mesh argument
for the varying interval of the free cofactor is
unchanged after scaling by $t_1$. Its endpoint
strips in the original start variable have the
same relative width in every cell.

## 5. One prime position

In either orientation call the nonprime-test member
$z=t m$ and the prime $z+h'$ with $h'=\pm h$.
In this paragraph the prime indicator is evaluated
on the second position, and the first is allowed
to be prime too. Omit primes dividing $h$ in the
markers because $z$ is already coprime to $h$.
For $D_0$ the modulus is $t b v$ with $v\le Z'$,
hence at most $D(Z')^2$. This is well inside the
[Bombieri–Vinogradov range](https://kskedlaya.org/18.785/bombieri.pdf).
All multiplicities at a modulus are divisor bounded,
so one may sum absolute errors over the cells.
The density $1/\varphi(t v b)$ separates off
$1/\varphi(b)$, equal to $(1+O(L/Y))/b$ on rough
inputs. The reciprocal sum on $t,v$ costs only
log powers.

For $E_0$ in (3) expand $R(c),R(a)$ separately
with markers $u\mid c$, $v\mid a$ as in
[the free-modulus argument](TWO_COMPOSITE_DIVISORS.md#52-the-free-factor-of-the-longer-modulus).
The modulus of the prime progression is now
$$
           r q,\qquad r=t b u v,\quad q=c/u,
           \qquad r\le T(Z')^3,\quad q\le W .
$$
The residue is $h'$. There is no coprimality
condition between $q,r$. They are both restricted
to be coprime to $h$. The free prefix limits
are given by (3), after division by $u$. They
are at least $X^{0.38}$ for large $X$. Choose
$\delta<\lambda<1/10$. Then $T(Z')^3<X^\lambda$
and $T(Z')^3 W<X^{0.7}$ for large $X$.

Apply [Bombieri–Friedlander–Iwaniec, stated in Fiorilli, Theorem 1.4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6F019883E34D9946AFD27A30A4061440/S0008414X00009342a.pdf/on-a-theorem-of-bombieri-friedlander-and-iwaniec.pdf#page=2)
after the same relative grid approximation as
in the free-modulus argument. Every cell sign and
factorization weight is outside the sum over $q$
once the limits are frozen. Indeed $t$ and all
the factorizations of its small part are among
the divisor-bounded choices for fixed $r$. The
theorem takes absolute values across $r$ and the
grid error sums by the reciprocal weights of
$t,b,u,v$. This is why the cell estimate can take
absolute values before adding the cells. An
arbitrary sign on each individual $q$ would
require another estimate.

Restore $R(c)$ first. Then
$1/\varphi(t v b c)=1/(\varphi(t v)\varphi(b c))$,
and the factor on $bc$ can be replaced by $1/(bc)$
as before. The remaining small factors contribute
only reciprocal sums with log losses. Equation (4)
kills the model even for fixed $t,s_0,x_0,y_0$.
Partial summation removes the prime log as in
[the unweighted transfer](TWO_COMPOSITE_DIVISORS.md#81-proof-of-the-transfer).
This proves (2).

## 6. What remains after marking primes

For comparison, the bands in
[Hughes, Section 2 and Lemma 14](https://arxiv.org/pdf/2612.15815#page=7)
have upper prime endpoints at most $\exp(L^\vartheta)$
with $\vartheta<1/2$. These lie entirely below $Y$.
This comparison uses only the definitions in that
preprint. No result from it is needed for (2).

For (1) even the full identities of the marked
primes through $Y$ give negligible aggregate signed
contribution off the cell $(1,1)$. In particular
an estimate confined to starts with a mark at
either member leaves the entire target at the
unmarked cell. This observation concerns this
particular representation of the prime count.
It does not rule out using marks in a different
identity.

The [finite checks](checks/test_dominant_divisor.py)
compare the two divisor splittings and the roots
of the sieve on the residual members for several
gaps. The analytic estimates here are outside Lean.

## 7. Prescribing additional divisors of fixed power size

There is a version that can see individual primes
of **fixed positive exponent**, or products of them.
Use a little more room at the square root for this
version. Keep $Y$ as before but take the constants
$$
     W=X^{0.534},\qquad T=X^{0.034},\qquad
     V_*=X^{0.033}.
$$
Write $I_*$ for (1) with these changed parameters.
The support proof still applies, since $T^2 W<X$
and $W^2>3X$. For each pair of $Y$-rough integers
$v_1,v_2\le V_*$ put
$$
 B_*(t_1,t_2;v_1,v_2)=
   \sum_{\substack{X<n\le2X,\ n_1n_2\ {\rm squarefree}\\
               t(n_i)=t_i,\ v_i\mid n_i\ (i=1,2)}}
                              I_*(n_1)I_*(n_2).
$$
Then for every $A>0$,
$$
  \sum_{t_1,t_2}\ \sum_{\substack{v_1,v_2\le V_*\\
                                   R(v_1)R(v_2)=1}}
 \left| B_*(t_1,t_2;v_1,v_2)
       -\mathbf1_{t_1=t_2=v_1=v_2=1}\Pi_h(X)\right|
                  \ll_{h,A} X/L^A .                              \tag{5}
$$
The new tests are divisibilities. Different choices
of $v_i$ can count the same member. The absolute
values precede all four summations.

### 7.1. Changes to the proof

In Sections 2–5 replace the prescribed factor $t_i$
by $l_i=t_i v_i$, retaining only $t_1t_2\le Z'$.
They remain squarefree, pairwise coprime and coprime
to $h$. The residual $m_i=n_i/l_i$ is required
to be $Y$-rough. Before dropping squarefreeness its
factors are disjoint from $l_i$, so the splits of
Section 2 are exact with $l_i$ in place of $t_i$.
Afterwards extend the split formulas by their displayed
products of coefficients. A repeated prime between
$v_i$ and $m_i$ already forces a square above $Y$
in base and is covered by the same exceptional-set
argument. Multiplicities over the new choices are
bounded by divisor powers. This observation also
applies to freezing the endpoints and removing any
excess of small primes.

Now $l_i\le X^{0.033+o(1)}$. In the separate
harmonic models, the cutoff of the signed $D_0$
factor exceeds $X^{0.432}$, the $M_2$ endpoint in
(4) exceeds $X^{0.0009}$ and the free-factor lower
limit exceeds $X^{0.398}$, all for sufficiently large
$X$. Thus all model estimates still save arbitrary
log powers. Any prime of a prescribed $v_i$ shared
by a selected divisor on the opposite side rules out
the count. Remove such conditions in the model
after summing with $1/(l_1l_2)$. This costs a
negligible error by $\sum_{p>Y}p^{-2}$ as in
Section 4. Primes shared between $l_i$ and the
selected factor on the **same** side do not obstruct
progression counting, since the divisor of the
original member is their product.

Here are all the size checks for the counting errors.
Let $D=3X/W$, $U=TW$, $\eta=0.033$.

* For two $D_0$ terms the rounding cost is at most
  $X^{o(1)}D^2 X^{2\eta}=X^{0.998+o(1)}$.
* For an inverse rectangle let $z'$ be the residual
  marker. In the first residual member the modulus
  is $l_2 e_2 z'$. Apply the rectangle estimate with
  unit part $v_2 e_2$ and extra modulus $t_2 z'$.
  The two parts are coprime, and the class is a
  unit on the first by the fixed shift. For fixed
  $v_1,v_2$ the error per $e_2,b$ is bounded up to
  $X^{o(1)}$ by
  $$
           \sqrt{e_2}\big(X^\eta+U/(be_2)\big).
  $$
  This even allows $X^\eta$ in place of $X^{\eta/2}$
  from the square root of $v_2$. Summing over the
  two marked divisors as well gives at most
  $$
      X^{3\eta+o(1)}(T U^{3/2}+U^{3/2})
                  \ll X^{0.985+o(1)} .
  $$
* For the mixed short-modulus estimate the modulus
  is at most $DX^{\eta+o(1)}=X^{0.499+o(1)}$.
  For the free-modulus estimate the outer variable
  $r$ in Section 5 is at most $X^{0.067+o(1)}$.
  One may take $\lambda=0.08$ there. The inner
  variable is at most $W$, so the product bound has
  ample margin. All the variable grid endpoints
  still exceed $X^{0.38}$. For a given outer variable
  the new choices are among its divisor assignments.
  In the density, for rough $d$ and a marker $v$,
  use
  $$
      \frac1{\varphi(l_i v d)}
       =\frac{1+O(L/Y)}{\varphi(l_i v)d}.
  $$
  This holds even with primes shared by $d$ and
  $v_i$, since each new Euler correction is at a
  prime above $Y$.

These strict margins prove (5). In particular one
can sum absolute values of the signed correlations
with one **specified** prime between $Y$ and $X^{0.033}$
dividing each member, over both prime choices.

### 7.2. The limit of this conclusion

For any coefficients of modulus at most one on
the marked pairs, (5) controls their linear combination.
For example one may insert
$$
   \left(\sum_{\substack{Y<p\le X^{0.033}\\p\mid n}}\alpha_p\right)
   \left(\sum_{\substack{Y<q\le X^{0.033}\\q\mid n+h}}\beta_q\right)
$$
into the signed correlation and get a negligible
sum. Replacing the sums by indicators of nonempty
lists requires controlling multiple occurrences.
The product of two marked primes can exceed $V_*$,
and (5) gives no corresponding joint test on that
member. Thus (5) alone does not permit increasing
the full roughness cutoff to a fixed power of $X$.

There is a useful exact deletion even with this
limitation. On the $Y$-rough sample put
$$
     I^\dagger(m)=I_*(m)
             \sum_{\substack{v\mid m\\v\le V_*}}\mu(v).
$$
Taking $t_1=t_2=1$ and the product of the two Möbius
coefficients in (5) shows that the correlation of
$I^\dagger$ at the same fixed gap is
$\Pi_h(X)+O_A(X/L^A)$. Thus on **each** contributing
member either there are no primes through $V_*$
or the product of the primes through $V_*$ exceeds
$V_*$. Indeed, if that product is in $(1,V_*]$,
the sum over $v$ is a complete divisor sum of
Möbius and vanishes. In particular a member with
exactly one prime up to $V_*$ is excluded. Products
of three primes above $T$ satisfying (11) of the
[integer comparison](TWO_COMPOSITE_DIVISORS.md#7-removing-the-two-largest-primes-from-each-member)
still have weight two.

[Truncating separately in prime intervals](ROUGH_BLOCKS.md)
now controls the error of imposing a true fixed-power cutoff.
The argument combines (5) with an upper bound on the exceptional
starts that uses the absence of all smaller prime divisors.
