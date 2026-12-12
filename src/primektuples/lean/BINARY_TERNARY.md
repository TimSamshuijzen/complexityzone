# The binary and ternary interaction at one parent modulus

The [fixed-power correction](FIXED_POWER.md#42-a-sufficient-test-at-just-one-fixed-power)
leaves a positive term $I_{p,6}(k)$. It is a measure of how the
**binary imbalance varies between the three ternary classes**.
The binary and ternary totals can both be perfectly balanced while
this term is large.

There are three results for the actual counts.

* At $k=30$ the interaction is exactly the energy of 96 Dirichlet
  character sums modulo 1080. The characters have full conductor
  at 2 and 3. Just [18 primitive twists](#21-reduction-to-18-primitive-twists)
  suffice to recover the energy. Either member of the pair $n,pn+h$
  gives the same energy. For any fixed parent, small interaction is equivalent to
  cancellation of a finite set of linear twists, absolutely across
  the smaller trial prime $p$.
* Complementing primality of the shifted partner within the allowed
  classes preserves this energy up to an error smaller than any
  prescribed logarithmic scale after summation. One can complement
  both forms away from the upper edge of the range of $p$.
* Varying the depths of the two digits separately gives a grid of
  order $\log^2 X$ positions. The sum of the interactions over
  that grid is $O(W_p)$ in **each** retained row.

There is also a finer calculation for the **local divisibility
model**. Once normalized to have the same diagonal, the binary,
ternary and joint distinct-pair terms all have limiting mean
$-1/4$. The joint term differs from each of the others at order
$1/\log X$. Subtracting these differences with the appropriate
weights leaves a positive term with coefficient $\log(9/8)$
at order $1/\log^2 X$. This coefficient is independent of the
fixed parent. The corresponding asymptotic for the actual prime
indicators is open.

## 1. Six cells and one frequency pair

Use the [same rows](FIXED_POWER.md#1-quantities-being-compared)
for $h=2$ and $h=-2$ separately. Write $P=p_N$, $X=P^2$,
$L=\log X$, and $L^{-A}\le 1-\alpha\le1/10$ with $A$ fixed.
The interval $I_p$ consists of $n\ge p$ with $pn\ge X/L^F$ and
$$
 p_i^2\le pn+\max(h,0)<p_{i+1}^2,\quad
 3\le i<N,\qquad p>p_i^\alpha .
$$
Take the same sufficiently large fixed $F>24$ and keep
$H_p=|I_p|\ge X^{1/3}$. Within one row put
$$
 f(n)=\mathbf1_{n,\ pn+h\ \mathrm{both\ prime}},\qquad
 w(n)=\frac{\mathfrak S(p-1)}{(p-2)\log n\log(pn+h)},\qquad
 N=\sum_{I_p}f(n),\quad W=W_p=\sum_{I_p}w(n).
$$
Here $\mathfrak S=2\prod_{\ell>2}(1-(\ell-1)^{-2})$ with $\ell$
prime. We use $W\asymp H_p/L^2$, $N\ll W$ on these rows and
$\sum_p W_p\sim Z\sim\mathfrak S\log((2-\alpha)/\alpha)X/L^2$.
All sums over $p$ below use the retained rows unless specified.

Write $n=n_0+6t$ in the only allowed class modulo six, with $n_0$
its first representative in $I_p$. Let $\mathcal H_p$ be the set
of hit indices $t$. Fix $k=R_z^j$ with $R_z=\prod_{\ell\le z}\ell$,
$z\ge3$ and $j\ge1$. The argument also allows fixed multiples of
six. For $D$ with factors among the primes dividing $k$ put
$$
 a_D=D\prod_{\ell\mid D,\ \ell\ge5}(1-2/\ell),\qquad
 V_p(D)=\frac{a_D}{W}\sum_b N_b(D)^2-2N+W,
$$
where $N_b(D)$ counts hits modulo $D$ in $t$, and $a_D$ counts
the allowed classes. As before $V_p(D)$ is nonnegative and increases
under divisibility. Define
$$
 \begin{aligned}
 I_2&=V_p(2k)-V_p(k),\qquad I_3=V_p(3k)-V_p(k),\\
 I_6&=I_{p,6}(k)=V_p(6k)-V_p(2k)-V_p(3k)+V_p(k).
 \end{aligned}                                                    \tag{1}
$$
In the fixed-power signed projection $I_6$ has coefficient $1/2$.
In the corrected projection it has coefficient one.

For an allowed parent $b\bmod k$, put $t=b+ku$. Sort the hits
by $u\bmod2$ and $u\bmod3$. Denote the two rows of counts by
$(x_0,x_1,x_2)$ and $(y_0,y_1,y_2)$. In order of increasing
ternary digit, the even lifts are $u=0,4,2\bmod6$ and the odd
lifts are $u=3,1,5\bmod6$. These labels can differ from canonical
next digits by a permutation in each parent. Write
$$
 d_i=x_i-y_i,\qquad s_i=x_i+y_i,\qquad
 Q(v)= (v_0-v_1)^2+(v_1-v_2)^2+(v_2-v_0)^2 .
$$
Using $a_{rk}=r a_k$ for $r\mid6$, expansion of (1) gives
$$
 \boxed{\quad
 \frac W{a_k} I_2=\sum_b\left(\sum_i d_i\right)^2,\quad
 \frac W{a_k} I_3=\sum_b Q(s),\quad
 \frac W{a_k} I_6=\sum_b Q(d).\quad}                             \tag{2}
$$
Indeed $Q(v)=3\sum_i v_i^2-(\sum_i v_i)^2$. The last sum
vanishes precisely when $d_0=d_1=d_2$ in each parent. For example
the table with rows $(2,0,1)$ and $(0,2,1)$ has both margins
uniform and $Q(d)=24$. Adding effects depending on just the row
or just the column does not change $Q(d)$.

With $e(x)=\exp(2\pi i x)$ the same identity reads
$$
 I_6=\frac{2a_k}{W}\sum_b
       \left|\sum_{\substack{t\in\mathcal H_p\\t\equiv b\bmod k}}
                         e\left(\frac{t-b}{6k}\right)\right|^2.  \tag{3}
$$
This follows by pairing opposite residues of $u$ and using
$|d_0+d_1 e(-1/3)+d_2 e(1/3)|^2=Q(d)/2$. The two primitive
sixth roots are conjugate. They account for the two real degrees
of freedom left by the two margins.

## 2. A finite list of multiplicative twists

Put $m=6k$, $M=6m=36k$. Let $\mathcal X_k$ be the set of Dirichlet
characters modulo $M$ which factor through neither $M/2$ nor $M/3$.
Equivalently the 2-part and 3-part of the conductor are as large
as possible. No such restriction is imposed at the other primes.
For any of $g(n)=n,pn,pn+h$ we have the exact identity
$$
 \boxed{\quad
 I_6=\frac{a_k}{W\varphi(m)}
       \sum_{\chi\in\mathcal X_k}
         \left|\sum_{n\in I_p} f(n)\chi(g(n))\right|^2.\quad}    \tag{4}
$$
Every hit gives a unit in each of these three coordinates for
large $X$. By character orthogonality the kernel for the sum in
(4), divided by $\varphi(m)$, is
$$
 6\mathbf1_{M\mid n-n'}-3\mathbf1_{3m\mid n-n'}
       -2\mathbf1_{2m\mid n-n'}+\mathbf1_{m\mid n-n'} .
$$
Indeed inclusion-exclusion removes the two families of characters
coming from $M/2$ and $M/3$. Their intersection comes from $m$,
by the Chinese remainder theorem. The totient ratios are $6,3,2,1$
because $6\mid m$. Differences of the last two choices of $g$
are $p(n-n')$ with $p$ a unit, so they give the same kernel.
Summing it on hit pairs proves (4). In particular
$|\mathcal X_k|=2\varphi(m)$. For $k=30$ we have $a_k=18$,
$m=180$, $M=1080=8\cdot27\cdot5$ and $2\varphi(180)=96$.

For a fixed $k$ the precise linear target is therefore
$$
 \sum_p I_{p,6}(k)=o(Z)
 \quad\Longleftrightarrow\quad
 \sum_p\left|\sum_{n\in I_p} f(n)\chi(g(n))\right|=o(Z)
                  \quad\text{for every }\chi\in\mathcal X_k.    \tag{5}
$$
Weighted Cauchy–Schwarz gives the forward direction. Conversely
each twist has magnitude at most $N\ll W$, so its square divided
by $W$ is bounded by a constant times its magnitude. The list
is finite. The absolute value across $p$ matters. Cancellation
between different row primes alone would not give (5).

### 2.1 Reduction to 18 primitive twists

The 96 terms in the identity have redundancy. The entire linear
test (5) at this parent reduces to **18 specified primitive
characters of conductor 1080**, the same list for both signs of
$h$ and all row primes. Here is an explicit choice.

For a unit $x$ write
$$
 x\equiv(-1)^u5^v\bmod8,\qquad
 x\equiv 2^w\bmod27,\qquad
 x\equiv 2^q\bmod5 .
$$
Here $u,v$ are binary and $w,q$ are taken modulo 18 and 4.
The decompositions follow by enumerating the powers of 5 modulo
8 and of 2 modulo 27 and 5. Put
$$
 \chi_{s,r,j}(x)=(-1)^{su+v} e(rw/18+jq/4),\qquad
 T_{s,r,j}=\sum_{n\in I_p} f(n)\chi_{s,r,j}(g(n)).
$$
The 96 characters have $s=0,1$, $0\le r<18$ with $3\nmid r$
and $j=0,1,2,3$. Use only the following box,
$$
 \boxed{\quad s\in\{0,1\},\qquad r\in\{1,2,4\},\qquad
             j\in\{1,2,3\}.\quad}                              \tag{5a}
$$
In particular all three local conductors are now full. Let
$E_{18}$ be the sum of the 18 squared magnitudes in (5a). Then
$$
           \frac{3}{2W} E_{18}\ \le\ I_6\ \le\ \frac6W E_{18}.
                                                                    \tag{5b}
$$
Consequently the 18 absolute row estimates in (5) are necessary
and sufficient.

First, the value of $g(n)$ modulo 3 is constant on hits in a row.
Adding 9 to $r$ multiplies the twist by a fixed sign, since
$(-1)^w$ is the sign character modulo 3. Conjugation negates
$r,j$ together and leaves the factor at 8 unchanged. The six
possible $r$ modulo 9 are $\pm1,\pm2,\pm4$. Hence the complete
energy is four times that for $s=0,1$, $r=1,2,4$ and all four $j$.

Second, exactly one unit $a$ modulo 5 is forbidden to $g(n)$ by
the two forms. It is $-h/p$ for $n$, $-h$ for $pn$ and $h$ for
$pn+h$, all modulo 5. If $a=2^{q_a}$ there, orthogonality at
this missing unit gives
$$
        T_{s,r,0}=-\sum_{j=1}^3 e(-j q_a/4)T_{s,r,j}.
$$
By Cauchy–Schwarz the squared magnitude on the left is at most
three times the sum of the other three. This reconstructs the
omitted terms and bounds the energy in (4) between $4E_{18}$
and $16E_{18}$. Since $a_k/\varphi(m)=18/48$, this proves (5b).

The count 18 is minimal **for complex linear measurements of
arbitrary real profiles on the allowed classes**. Each of the
18 parents has two independent real contrasts in (2), and
profiles in different parents can be chosen independently.
Thus the kernel of $I_6$ has real codimension 36. Fewer than
18 complex linear measurements have a common kernel of smaller
codimension, which cannot be contained in that of $I_6$.
This dimension argument makes no assertion about additional
relations specific to actual primes.

### 2.2 Complementing the primality tests

There is a useful feature of the fully ramified twists. Restrict
to integers in $I_p$ with $\gcd(n(pn+h),M)=1$. Within this
restriction call the four cells $PP,PC,CP,CC$ in the order
$(n,pn+h)$, with $C$ meaning any composite. These labels inside
a row are separate from the two choices of the original gap.
Define $I_6^{ij}$ by (2) on each cell with the **original** $W$.
The restriction retains all hits. For every fixed $J>0$,
$$
 \sum_p |I_6^{PP}-I_6^{PC}|\ll_{k,J} X L^{-J}.                 \tag{6}
$$
For $B=B(k,J)$ sufficiently large,
$$
 \sum_{p\le P/L^B}\left(
   |I_6^{PP}-I_6^{CP}|+|I_6^{PP}-I_6^{CC}|\right)
                          \ll_{k,J} X L^{-J}.                 \tag{7}
$$
In particular the sign of a linear twist reverses under one
complement and is preserved under two, up to summable errors.

To prove this fix a character in (4), use $g(n)=n$ and write
$T_{ij}$ for the four linear sums. For each allowed class modulo
$m$ all six lifts to $M$ are allowed. The sum of $\chi$ on
these lifts is zero since the character is nontrivial on the
kernel of reduction to $m$. In particular the sum of all four
$T_{ij}$ is $O_k(1)$ per row by complete periods.

For $T_{PP}+T_{PC}$ count primes $n$ in each allowed class
modulo $M$. The main term is the same in all six lifts so drops
out. The fixed-modulus prime number theorem with arbitrary log
saving bounds the error by $O_{k,D}((X/p)L^{-D})$ in each row.
For $T_{PP}+T_{CP}$ count primes $pn+h$ in the corresponding
classes $pa+h\bmod pM$, with $a$ an allowed lift. These classes
are reduced since $(p,h)=1$. Again all main terms cancel. Use
[Bombieri–Vinogradov, Kedlaya, Theorem 17.1](https://kskedlaya.org/ant/chap-bombieri.html)
in the [maximal interval form (9)](ALIGNMENT.md#21-a-common-truncation-argument)
at $2X$. Off the edge, $pM\le PM/L^B$ is in range after $B$
is chosen. Each $p$ gives a different modulus. This bounds the
sum of absolute errors by $O_{k,D}(XL^{-D})$ for arbitrarily
large fixed $D$. The fixed-modulus estimate above also follows
from this interval theorem at $2X/p$.

We have thus bounded $T_{PC}+T_{PP}$ on all rows, and
$T_{CP}+T_{PP}$ and $T_{CC}-T_{PP}$ off the edge. For any two
sums $U,V$ the difference of squared magnitudes is bounded in
absolute value by $(|U|+|V|)|U\pm V|$ with either choice of sign.
The first factor divided by $W$ is $O(L^2)$ even for the composite
counts. Use (4) and choose $D>J+4$, allowing $\sum_{p\le P}1/p\ll L$.
This proves (6) and (7).

If $(1-\alpha)L/\log L\to\infty$, the
[edge estimate](ALIGNMENT.md#41-size-of-a-row-and-the-edge)
gives $\sum_{p>P/L^B}W_p=o(Z)$. Since $I_6^{PP}\ll_k W_p$,
one may delete the edge from the prime test **before** using (7).
No estimate for the discarded composite energy is needed. In
thinner strips the edge is still present in the two-complement
version. Equation (6) has no such restriction.

## 3. How often can an actual interaction be large?

Keep $k$ fixed and increase the binary and ternary depths
separately. For any positive integers $r,s$ write
$V_{i,j}=V_p(k2^i3^j)$. Equation (1) is a mixed finite difference,
so the entire rectangle telescopes,
$$
 \boxed{\quad
 \sum_{0\le i<r,\ 0\le j<s} I_{p,6}(k2^i3^j)
     =V_{r,s}-V_{r,0}-V_{0,s}+V_{0,0}\le V_{r,s}.\quad}        \tag{8}
$$
Every summand is nonnegative. The modulus $k2^i3^j$ need not be
a primorial power here.

**Uniform estimate.** For fixed $0<\epsilon<1$ and
$D=k2^r3^s\le H_p^{1-\epsilon}$ one has
$V_p(D)\ll_{k,\epsilon}W_p$. In particular the bound in (8)
is independent of both depths in this range.

Indeed one allowed class gives an interval of
$H_p/(6D)+O(1)$ candidate indices in an arithmetic progression
of step $6D$ in $n$. Write $T=H_p/(6D)$, so $\log T\asymp_\epsilon L$.
Sieve $n,pn+h$ on this progression only at primes not dividing
$6k$, up to $T^{1/(2(4s_0+4))}$ with $s_0\ge2$ fixed. The row
prime and both tested values exceed this cutoff. At every sieving
prime there are two forbidden classes because $p$ and $6D$ are
units and $h=\pm2$. The
[upper block sieve](ALIGNMENT.md#21-a-common-truncation-argument)
uses moduli at most $\sqrt T$. Its endpoint errors cost
$O(\sqrt T L^{O(1)})$ by counting at most $2^{\omega(d)}$
classes per squarefree modulus $d$. Its main bound is
$O_k(T/\log^2 T)$ by the survival product. Consequently
$$
 \max_b N_b(D)\ll_{k,\epsilon} W_p/a_D,\qquad
 \frac{a_D}{W_p}\sum_b N_b(D)^2\ll_{k,\epsilon} N\ll W_p .
$$
This proves the assertion. The fixed prime support of $D$ is
what permits the sieve to reach polynomially large moduli here.

For example take $r=\lfloor L/(16\log2)\rfloor$ and
$s=\lfloor L/(16\log3)\rfloor$. For large $X$ one has
$D\le k X^{1/8}\le H_p^{1/2}$ in every retained row. It follows
that
$$
 \frac1{rs}\sum_{i<r,j<s}\frac1Z\sum_p I_{p,6}(k2^i3^j)
                         \ll_k \frac1{L^2}.                   \tag{9}
$$
Even within a single row at most $O_k(1/\eta)$ positions have
$I_{p,6}(k2^i3^j)\ge\eta W_p$ for $\eta>0$. The estimate allows
a persistent interaction at the particular position $i=j=0$.

## 4. A finer question after the diagonal is removed

For this section and the next use **per-row averages**, before
dividing by prime mass. Put
$$
 J_2=I_2/a_k,\qquad J_3=I_3/(2a_k),\qquad J_6=I_6/(2a_k).
$$
All three now contain the same diagonal $N/W$. For a sequence
$S_D$ define the linear projections
$$
 \begin{aligned}
 \mathcal P_2 S&=2S_{2k}-S_k,\\
 \mathcal P_3 S&=(3S_{3k}-S_k)/2,\\
 \mathcal P_6 S&=(6S_{6k}-3S_{3k}-2S_{2k}+S_k)/2 .
 \end{aligned}                                                    \tag{10}
$$
With $S_D$ the number of ordered **distinct** hits in the same
class modulo $D$ divided by $W$, (1) gives
$J_i=N/W+\mathcal P_i S$. Equivalently a pair with $t-t'=ku$
has weights $c_2(u),c_3(u)/2,c_6(u)/2$ in these projections,
where $c_i$ is the Ramanujan sum. Self-pairs have weight one in
each case.

For the local prediction use the actual weights and the
[four-form ratio](SHARED_PRIME.md#11-four-local-forms) from the
shared-prime calculation,
$$
 B_p(d)=\frac1W\sum_{n,n+d\in I_p}w(n)w(n+d),\qquad
 S_D^{\rm loc}=2\sum_{\substack{d\ge1\\6D\mid d}} B_p(d)K_p(d),
 \qquad M_i=\mathcal P_i S^{\rm loc}.
$$
The variable $d$ here is a distance in the original integer
cofactor, accounting for the factor six. This model predicts
only the distinct-pair part. It uses no predicted diagonal.

For any triple $v=(v_2,v_3,v_6)$ define
$$
 F_{62}(v)=\frac{v_6-v_2}{(3/2)\log3},\qquad
 F_{63}(v)=\frac{v_6-v_3}{2\log2},\qquad
 \Phi(v)= F_{62}(v)-F_{63}(v).
$$
These quantities are unchanged on adding a common diagonal.

**Local theorem.** Write $\langle\cdot\rangle$ for the sum over
retained rows divided by $\pi(P)$. For every fixed $k$ as above
and either orientation,
$$
 \begin{aligned}
 \langle M_i\rangle
     &=-\tfrac14+O_{A,k}(\log L/L)\qquad(i=2,3,6),\\
 \langle F_{62}(M)\rangle,\quad \langle F_{63}(M)\rangle
     &=1/L+O_{A,k}(\log L/L^2),\\
 \boxed{\displaystyle\langle \Phi(M)\rangle
     =\frac{\log(9/8)}{L^2}
                   +O_{A,k}\left(\frac{\log L}{L^3}\right).}
 \end{aligned}                                                    \tag{11}
$$
The second line holds for each of the two indicated averages.
The same estimates hold with the actual number of retained rows
in the denominator. This last distinction costs less than the
stated errors by the central-row bounds below.

### 4.1 The triangular sum to constant precision

First use the [unit-averaged kernel](SHARED_PRIME.md#3-the-missing-zero-separation)
$$
 K_0(d)=C_0\mathbf1_{6\mid d}
     \prod_{\ell\mid d,\ \ell\ge5}(1+2/(\ell-3)),\qquad
 C_0=6\prod_{\ell\ge5}\left(1-\frac2{(\ell-1)(\ell-2)}\right).
$$
For $D=k,2k,3k,6k$ and $x=H/(6D)\ge1$ we claim
$$
 2\sum_{\substack{d\ge1\\6D\mid d}}(1-d/H)_+ K_0(d)
    = H/a_D+P_k(\log x)+O_k(x^{-\eta}),\quad
 P_k(v)=-\frac{v^2}{2\mathfrak S}+b_k v+c_k                  \tag{12}
$$
for some $\eta>0$. The **same polynomial** works at all four
moduli. Keeping the error below the constant term is important.
An $O(\log x)$ error in the triangle would hide the last line
of (11).

Write $C_k=C_0\prod_{\ell\mid k,\ \ell\ge5}(1+2/(\ell-3))$.
Let $g(b)=\prod_{\ell\mid b}2/(\ell-3)$ for squarefree $b$
coprime to $6k$, zero otherwise. For all four $D$,
$K_0(6Dn)=C_k\sum_{b\mid n}g(b)$.
We need the sharper form of the
[divisor estimate](SHARED_PRIME.md#31-an-elementary-divisor-sum),
$$
 G(t)=C_k\sum_{b\le t}g(b)=Q_k(\log t)+O_k(t^{-\eta_0}),\qquad
 Q_k(v)=\frac{v^2}{2\mathfrak S}+b'_k v+c'_k                   \tag{13}
$$
with some $\eta_0>0$. Here are details. Factor the Dirichlet series
of $g$ as $\zeta(1+s)^2\sum h(b)b^{-s}$. At $\ell\nmid6k$ the
remaining factor is
$(1+2\ell^{-s}/(\ell-3))(1-\ell^{-1-s})^2$ and at $\ell\mid6k$
it is $(1-\ell^{-1-s})^2$. The first-order coefficient at large
$\ell$ is $O(\ell^{-2})$ and the other coefficients are
$O(\ell^{-2})$ or smaller. Hence $\sum |h(b)|b^{1/4}<\infty$.
Also $C_k\sum h(b)=1/\mathfrak S$ by multiplication, since
each deleted factor at $\ell\mid k$, $\ell\ge5$, reappears
in $C_k$.

The divisor hyperbola identity
$$
 \sum_{n\le t}\tau(n)=2\sum_{u\le\sqrt t}\lfloor t/u\rfloor
       -\lfloor\sqrt t\rfloor^2
$$
gives $t\log t+(2\gamma-1)t+O(\sqrt t)$.
Partial summation gives
$\sum_{n\le t}\tau(n)/n=\tfrac12\log^2t+2\gamma\log t+c+O(t^{-1/2})$.
Convolving with $h$, the error is $O_k(t^{-1/4})$ and the
polynomial tails are $O_k(t^{-1/8})$ by the absolute moment.
This proves (13).

Use the exact formula
$$
 2\sum_{r\le x/b}(1-br/x)=x/b-1+(b/x)\{x/b\}(1-\{x/b\})
 \qquad(b\le x).
$$
The complete bulk is $C_k x\sum_b g(b)/b=H/a_D$ by the Euler
product. After subtracting it the triangle is exactly
$$
 -G(x)+ C_k\sum_{b\ge1} g(b)\phi(b/x),\qquad
 \phi(v)=
 \begin{cases}
  v\{1/v\}(1-\{1/v\}), & 0<v\le1,\\
  -1/v, & v>1.
 \end{cases}                                                     \tag{14}
$$
The second term is
$$
 \int_0^\infty \phi(v)Q_k'(\log x+\log v)\,\frac{dv}{v}
                     + O_k(x^{-\eta}).
$$
Indeed $b\le\sqrt x$ costs $O_k(x^{-1/2}\log^2(2x))$ by
$|\phi(v)|\le v$ for $v\le1$, and the corresponding omitted
integral has the same bound. On $v\ge x^{-1/2}$ the total
variation of $\phi$ is $O(\log(2x))$. Between reciprocal
integers its derivative is $O(1/v)$ below 1, the pieces join
continuously there, and there is one bounded jump at 1.
Apply partial summation to (13) on the two sides of 1 with
the atom at 1 in the first piece. The error is
$O_k(x^{-\eta_0/2}\log(2x))$. Both integrals of
$|\phi(v)|(1+|\log v|)/v$ at zero and infinity converge. Thus
the integral is affine in $\log x$. Combining with $-G(x)$
proves (12) with some smaller $\eta>0$.

### 4.2 Why the remaining coefficient is positive

In the triangle of length $H$ put $v=\log(H/(6k))$, $b=\log2$,
$c=\log3$. The four bulk terms are proportional to
$(1,1/2,1/3,1/6)$ and each projection in (10) kills them.
For a quadratic $P(v)=Av^2+Bv+C$ the four polynomial terms are
$$
             P(v),\quad P(v-b),\quad P(v-c),\quad P(v-b-c).
$$
Apply (10) to these four numbers and call the resulting triple $T$.
Direct expansion gives
$$
 F_{62}(T)=-P'(v)+A(4b+c),\qquad
 F_{63}(T)=-P'(v)+A(b+3c).
$$
The subtraction cancels every dependence on $v,B,C$. With the
quadratic coefficient from (12) one obtains
$$
                \Phi(T)=A(3b-2c)
                         =\frac{\log(9/8)}{2\mathfrak S}.       \tag{15}
$$
This sign comes from $3^2>2^3$. Neither the parent primes nor
the constants in the divisor sum affect it.

### 4.3 The true row weights

On the central primes $P/L^8\le p\le P-P/L^8$ use
[the length and weight bounds (11)](SHARED_PRIME.md#33-the-actual-lengths-and-weights).
Uniformly,
$$
 P/L^{A+10}\le H=H_p\le PL^8,\qquad
 w_i=w(p+i)=w_*(1+O_A(\epsilon_L)),\qquad
 w_*=2\mathfrak S/L^2,\quad \epsilon_L=\log L/L .
$$
All central primes are retained. Write $B(d)=B_p(d)$, extended
by zero for $d\ge H$, and $\alpha_d=B(d)-B(d+1)$ for $d\ge0$.
There is an exact decomposition into triangles,
$$
 B(d)=\sum_{u=1}^H b_u(1-d/u)_+,\qquad
 b_u=u(\alpha_{u-1}-\alpha_u),\qquad
 \sum_{u=1}^H b_u=B(0).                                       \tag{16}
$$
It follows by taking first differences and telescoping. We need
control of the possibly signed coefficients. For $0\le d<H$,
$$
 W\alpha_d=w_{H-1-d}w_{H-1}
         +\sum_{i=0}^{H-2-d} w_i(w_{i+d}-w_{i+d+1}).
$$
The first term increases with variation $O_A(\epsilon_L w_*^2)$.
The second decreases and starts at most at $w_0(w_0-w_{H-1})$.
Indeed each reciprocal logarithm is positive decreasing and convex
on this range, hence so is their product. Therefore
$$
 b_H=w_*(1+O_A(\epsilon_L)),\qquad
 \sum_{u<H}|b_u|\ll_A\epsilon_L w_*,\qquad
 B(0)=w_*(1+O_A(\epsilon_L)).
$$
The boundary coefficient follows from $W\alpha_{H-1}=w_0 w_{H-1}$.

Apply (12) and (15) to each triangle. For lengths below $36k$
use the trivial $O_k(1)$ bound for the projected triangles.
For all lengths $u\le H$, the bounds for the three projections,
the two first differences and $\Phi$ are respectively
$O_k(\log^2(2u)),O_k(\log(2u)),O_k(1)$. At $u=H$ the corresponding
leading terms are $-L^2/(8\mathfrak S)+O_{A,k}(L\log L)$,
$L/(2\mathfrak S)+O_{A,k}(\log L)$ and
$\log(9/8)/(2\mathfrak S)+O_k(H^{-\eta})$.
Multiplication by $b_H$ and the bound on the other coefficients
give (11) in every central row with $K_0$.

### 4.4 Averaging the actual local ratio

To pass back to $K_p$ one must justify the new divisibility
restrictions in (10). For each fixed $D=k,2k,3k,6k$ the
[prefix comparison (17)](SHARED_PRIME.md#52-the-discrepancy-on-a-prefix)
still holds with $6D\mid d$ inserted. Explicitly for every
interval $J$ of central primes, $t\le PL^8$ and fixed $E>0$,
$$
 \left|\sum_{p\in J}\sum_{\substack{d\le t\\6D\mid d}}
                  (K_p(d)-K_0(d))\right|\ll_{D,E}PL^{-E}.
                                                                    \tag{17}
$$
In the [positive divisor expansion (16)](SHARED_PRIME.md#51-the-divisor-expansion-and-its-tail)
use its indices $b,m$ and put $a=6\operatorname{lcm}(b,D)$.
Imposing $6D\mid d$ changes $d=6bj$ to $d=aj$. If $(a,m)>1$
both the cross congruence and the compared unit condition are
impossible. Otherwise $a$ is invertible modulo $m$ and the
[prime inverse estimate (13)](SHARED_PRIME.md#4-averaging-the-inverse-of-the-row-prime)
applies to the incomplete period with the new unit
$\rho\bar a$. Complete periods still cancel. The positive tail,
the exceptional $p\mid m$ and the replacement at $\ell=p$ cost
at most the previous bounds. This proves (17).

Sum by parts first in $d$ using the weights $\alpha_t$, then in
$p$ using [the variation bound (18)](SHARED_PRIME.md#53-varying-the-interval-and-the-logarithmic-weights).
The prefix at $t$ is multiplied by $\alpha_t$, so (17) with an
arbitrary saving gives $O_{k,E}(PL^{-E})$ total signed error on
the central primes. No individual row estimate for this change
is asserted.

Finally, on any other retained row the elementary prefix bound is
$$
 \sum_{\substack{d\le t\\6D\mid d}} K_p(d)
        =t/a_D+O_k(L^4)\qquad(1\le t\le H_p).
$$
Use the [local expansion for (6)](SHARED_PRIME.md#21-uniform-local-sums)
with the extra divisibility condition. The mean is obtained by
multiplying the density $1/(6D)$ by 6 at the first two primes
and by $\ell/(\ell-2)$ at each $\ell\ge5$ dividing $D$. All
other local means equal one. This is valid for large $X$ since
$p\nmid 6D$. The sum of endpoint errors is unchanged in order.
Each projection kills the bulk and $B(0)\ll L^{-2}$, so the
projected local contributions are $O_k(L^2)$ per such row.
There are $O(P/L^8)$ noncentral primes. Their cost after division
by $\pi(P)$ is $O_k(L^{-5})$. This completes (11).

## 5. Numerical separation of the two effects

[The prime data](checks/binary_ternary.csv) use the
[previous ten samples](FIXED_POWER.md#5-numerical-check),
$\alpha=0.99$ and $p>43$, without the asymptotic lower product
or row length cutoffs. The original prime-square windows and all
varying local factors are retained. The constant products are
truncated at five million. There are four choices of parent in
each sample. In this table each number is an average **per row**
at $P=100003$, over 9578 rows per orientation.

| side | $k$ | $J_6$ | $N/W$ | $J_6-N/W$ | distinct model $M_6$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| CP | 6 | 0.914115 | 0.995772 | -0.081657 | -0.083164 |
| PC | 6 | 0.912724 | 1.003450 | -0.090726 | -0.083164 |
| CP | 30 | 0.934181 | 0.995772 | -0.061591 | -0.059945 |
| PC | 30 | 0.941485 | 1.003450 | -0.061965 | -0.059945 |
| CP | 210 | 0.960693 | 0.995772 | -0.035079 | -0.034701 |
| PC | 210 | 0.968216 | 1.003450 | -0.035235 | -0.034701 |
| CP | 900 | 1.002424 | 0.995772 | 0.006652 | 0.006968 |
| PC | 900 | 1.010238 | 1.003450 | 0.006789 | 0.006968 |

For CP at $k=30$, the signed mean of $J_6-N/W-M_6$ is
$-0.001646$, while the mean of its absolute value is $0.158032$.
In the earlier normalization $\sum_p I_6/\sum_p W_p=0.587587$,
twice the archived positive contribution to the signed projection.
These figures describe different scales. In particular a visible
positive interaction in the earlier experiment includes a large
self-pair contribution. The distinct contribution can have either
sign, even though (2) is a sum of squares.

For the finer contrast at $k=30$, the CP values of $F_{62}(M)$
and $F_{63}(M)$ average $0.0303711$ and $0.0302803$. Their
difference multiplied by $L^2$ is about $0.0481$. The corresponding
scaled contrast of **actual hits** is $0.5964$ in CP and $0.3072$
in PC. The two orientations overlap heavily. These finite values
provide no basis for asserting the same small secondary term for
the primes.

A separate [triangle experiment](checks/binary_ternary_triangles.csv)
checks (12)–(15) directly with constant weights and the unit kernel.
It computes $2\mathfrak S\,\Phi(T)$ at $H=6kx$. The target
$\log(9/8)$ is approximately $0.117783$.

| $x$ | $k=6$ | $k=30$ | $k=210$ |
| ---: | ---: | ---: | ---: |
| 10000 | 0.174688 | 0.131795 | 0.109495 |
| 100000 | 0.115753 | 0.125726 | 0.109844 |
| 1000000 | 0.117994 | 0.116591 | 0.121988 |
| 10000000 | 0.116058 | 0.116640 | 0.116935 |

The triangle experiment varies the length independently of any
prime row. The displayed approximations are nonmonotone. The
computation uses double precision and the stated truncation of
the constant products.

### Reproduction and verification

Run from the Lean directory with NumPy and Numba installed.

```text
python -B checks/binary_ternary.py
python -B checks/binary_ternary.py --triangles
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The counter](checks/binary_ternary.py) computes (2) directly from
the hits and (10) separately from the weighted autocorrelation.
[Tests](checks/test_binary_ternary.py) compare the tables with
residue squares, the two sixth roots and explicit enumeration
of all 96 multiplicative characters and their reconstruction
from 18 primitive twists for both coordinates. They
also check the depth grid, the lag kernel, the quadratic
calculation, and agreement with the preceding two archives.

[MixedBinaryTernary.lean](BitstringSieve/MixedBinaryTernary.lean)
checks the finite six-cell identities, a balanced example with
nonzero interaction, complement identities, the telescoping grid
and its upper bound, the diagonal and bulk identities, and the
quadratic calculation yielding $\log(9/8)$. Character
orthogonality as applied in (4), the analytic estimates and the
passage to limits in this note are outside Lean.

The remaining fixed-position question is (5). Even its resolution
for $k=30$ would control only one of the positive interactions
in the [corrected test](FIXED_POWER.md#42-a-sufficient-test-at-just-one-fixed-power).
The parent variance and other joint terms also require bounds.

The [next study](SINGLE_TWIST.md) follows $\chi_{0,2,2}$ from
(5a) through the shift by $h$. It gives an exact six-character
formula, removes contributions from small divisors and isolates
the remaining sum over large factors.
