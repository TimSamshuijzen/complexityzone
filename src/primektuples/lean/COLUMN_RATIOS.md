# Column ratios and the sharp prime-square moment

The [short-interval question](PRIME_SQUARES.md#61-the-sharp-scale-for-short-intervals)
has a positive answer. For $P\asymp\sqrt p$ the fourth moment
of the Kloosterman rectangle modulo $p^2$ has order **$p^2$**,
uniformly in the location of the interval. The previous upper
bound was $O(p^{5/2})$.

The surprise is that the **first** digit already gives the
needed upper bound. We can count all critical choices, including
those failing the second-digit test. The useful change is to
take the fourth norm before averaging over the columns. This
replaces four different column pairs by **one common pair**
and eight independent row coordinates. If one row value occurs
only once, the critical equations allow just a bounded number
of ratios between the two columns. Short intervals can favor
individual ratios, so their multiplicities matter.

## 1. Statements

Put $e_q(t)=\exp(2\pi i t/q)$ and
$$
 f_q(z)=q^{-1/2}\sum_{a\bmod q}^* e_q(a+z\bar a),\qquad
 T_q(u,v)=\mathbb E_{y,z\in I}
    \left(\mathbb E_{x\in I} f_q(ux+vy)f_q(ux+vz)\right)^2 .
$$
Here $I$ is any interval of $P\ge1$ consecutive integers,
averages are uniform with replacement, and stars denote units.
The function $f_q$ is real by $a\mapsto-a$. Define the
unnormalized moment $M_4(q,I)=\sum_{u,v\bmod q}^*T_q(u,v)^4$.

**Prime squares.** For every odd prime $p$,
$$
 \boxed{\displaystyle M_4(p^2,I)\ll p^2+p^4/P^4.}              \tag{1}
$$
In fact let $\bar E,\bar L$ be the averages over the original
four independent rectangles of the [two counts in (4)](PRIME_SQUARES.md#2-a-signed-test-at-the-second-digit).
Then
$$
    \bar L\le\bar E\ll 1/p+p/P^4,\qquad
      M_4(p^2,I)=(p^3\bar L-p^2\bar E)/2.                     \tag{2}
$$
In the regime $P\asymp\sqrt p$,
$$
          M_4(p^2,I)\asymp p^2,\qquad
                       \bar L\asymp\bar E\asymp 1/p.            \tag{3}
$$
Sections 2 to 4 prove this without any trace-function estimates.

**Cubefree moduli.** For $q$ cubefree and $(q,1080)=1$,
$$
 \boxed{\displaystyle M_4(q,I)\ll_\epsilon
                q^{1+\epsilon}(1+q/P^4).}                     \tag{4}
$$
This removes the factor $q_2^{1/2}$ in the
[earlier estimate (8)](PRIME_SQUARES.md#33-combining-prime-and-prime-square-factors),
where $q_2$ is the product of primes occurring exactly twice.
For squares of squarefree numbers the argument still needs
only prime-square estimates. For primes occurring once we use
[Theorem 2.4 in the preprint of Fouvry, Kowalski, Michel and Sawin](https://arxiv.org/pdf/2511.09459v4#page=14)
with a different family of complete sums from the one in
[KLOOSTERMAN_BOXES.md](KLOOSTERMAN_BOXES.md).

**Application.** The [joint second moment (10)](PRIME_SQUARES.md#4-a-weighted-second-moment)
now holds for each **individual cubefree** $y\sim B$, with
the normalization for a single $y$. In particular at
$X=K^{11}$, $H=R=K^6$, $A=K^2$, $B=K^4$ the normalized
second moment for one $y=p^2$ improves from
$O_\epsilon(K^{-1/16+\epsilon})$ to $O_\epsilon(K^{-1/8+\epsilon})$.
Section 7 explains the role of the matrix rank here. The
previous bounds for the averaged step and the prime counts
are unchanged.

## 2. Using the same two columns eight times

For a finite family of real matrices $g_\omega(x,y)$ and
nonnegative weights $\mu_\omega$, define
$$
 G_\omega(y,z)=\mathbb E_x g_\omega(x,y)g_\omega(x,z),\qquad
 T(g_\omega)=\mathbb E_{y,z}G_\omega(y,z)^2.
$$
The triangle inequality in $L^4(\mu)$ gives
$$
 \left(\sum_\omega\mu_\omega T(g_\omega)^4\right)^{1/4}
 \le\mathbb E_{y,z}
    \left(\sum_\omega\mu_\omega G_\omega(y,z)^8\right)^{1/4}.  \tag{5}
$$
Expanding the eighth power uses the same $y,z$ in all eight
rows. This inequality applies to the actual Kloosterman
matrices. To bound even $\bar E$ we first apply it to a
family over the residue field.

### 2.1 Recovering the critical count by orthogonality

Take $c$ in a set consisting of $1$ and one nonsquare in
$\mathbb F_p^\times$, $t\in\mathbb F_p^\times$ and
$\alpha,\beta\in\mathbb F_p$. Use the real matrix
$$
     g_{c,t,\alpha,\beta}(x,y)=
      \sum_{\substack{r\in\mathbb F_p^\times\\r^2=c(x+ty)}}
                    e_p(\alpha r+\beta ty/r).
$$
Allow both roots independently at every occurrence. Opposite
roots give conjugate terms. Vanishing of the total of $ty/r$
is equivalent to vanishing of the total of $cy/(2r)$, since
$t,c$ are units. Thus summing over $\alpha,\beta$ and dividing
by $p^2$ tests exactly the two critical equations. In particular
$$
       \bar E=p^{-2}\sum_{c,t,\alpha,\beta}
                           T(g_{c,t,\alpha,\beta})^4 .
$$
Let $E_8(\mathbf x;y,z)$ be the critical count for the sixteen
corners $(x_i,y),(x_i,z)$ with $1\le i\le8$. It counts all
$c,t$ and all the signs. Expand the right side of (5) with
the same measure. We obtain
$$
       \bar E^{1/4}\le\mathbb E_{y,z}
                  \left(\mathbb E_{\mathbf x\in I^8}
                              E_8(\mathbf x;y,z)\right)^{1/4}.  \tag{6}
$$
This step uses positivity after summing the characters. An
individual arrangement of sixteen corners need not have a
positive signed Kloosterman correlation.

### 2.2 The two-variable system

Suppose $yz(y-z)\ne0\bmod p$. Write $A=ty$, $B=tz$ and
$\rho=B/A=z/y$. For each $c$ the equations are
$$
 \begin{aligned}
 r_i^2&=c(x_i+A),& s_i^2&=c(x_i+B),\qquad r_i s_i\ne0,\\
 \sum_i(r_i+s_i)&=0,&
              A\sum_i1/r_i+B\sum_i1/s_i&=0 .
 \end{aligned}                                                 \tag{7}
$$
We will allow $A,B$ to vary independently over all nonzero
distinct elements. A **singleton** is a value among the
$x_i\bmod p$ occurring exactly once.

**Lemma.** For fixed $\mathbf x$ with a singleton, the number
of solutions of (7) with $A B(A-B)\ne0$, summed over both
$c$ and including all root choices, is absolutely bounded.
Consequently there is a set $\mathcal R_p(\mathbf x)$ of
$O(1)$ ratios with
$$
       E_8(\mathbf x;y,z)\ll
          \mathbf 1_{z/y\in\mathcal R_p(\mathbf x)}             \tag{8}
$$
on the indicated column pairs. Indeed $t=A/y$ is then fixed.
With no singleton or with excluded columns, we always have
$E_8\ll p$.

## 3. Why the critical solutions are isolated

We prove the lemma over $\overline{\mathbb F}_p$ for all
sufficiently large $p$. At smaller primes the assertion over
$\mathbb F_p$ follows by increasing the absolute constant.
Divide the chosen roots by $\sqrt c$. Write the corresponding
signed sums as
$$
          U(A)=\sum_i\sqrt{x_i+A},\qquad
          V(B)=\sum_i\sqrt{x_i+B}.
$$
Each radical here can have either sign. Equation (7) becomes
$$
             U(A)+V(B)=0,\qquad AU'(A)+BV'(B)=0 .              \tag{9}
$$
At every point being counted, all roots are nonzero, so they
extend uniquely with the chosen constant terms as formal
power series. This follows by solving for each coefficient
using twice the constant root.

### 3.1 Excluding lines of constant ratio

Fix $\rho\ne0,1$. No signed choice can satisfy
$$
                    U(A)+V(\rho A)\equiv0                     \tag{10}
$$
as an algebraic function of $A$. To see this, group radicals
by their branch points. A sum of multiples of $\sqrt{A+a}$
with distinct $a$ can vanish identically only if each coefficient
vanishes. At $A=-a+w^2$ that radical contributes a term linear
in $w$ while all other radicals are even.

Let $x_*$ be a singleton. At $A=-x_*$ the first sum has a
single radical. Each matching term in the second sum has
coefficient $\pm\sqrt\rho$. Cancellation requires
$\rho m^2=1$ for an integer $1\le m\le8$, by taking the
absolute signed multiplicity. At $A=-x_*/\rho$ the second
sum has a single radical, so cancellation requires $\rho=n^2$
with $1\le n\le8$. These arguments also apply when the two
branch points coincide. Hence $(mn)^2=1\bmod p$, and for
$p>4096$ this forces $m=n=1$ and $\rho=1$. This proves the
exclusion.

### 3.2 Singular points and stationary ratios

If $V'(B)=0$ in (9), then $U'(A)=0$ as well. Each derivative
has boundedly many possible zeros over all choices of signs.
For example, multiply all signed sums of $1/\sqrt{x_i+A}$
by taking their product after clearing the radical denominators.
The resulting polynomial has bounded degree by sign symmetry
and is nonzero. Near $A=-x_*+w^2$ every such sum has a simple
pole from the singleton. This handles the singular case.

Otherwise put $B=\rho A$ and $F(A,\rho)=U(A)+V(\rho A)$.
At the solution,
$$
           F_A=0,\qquad F_\rho=A V'(B)\ne0.
$$
The local equation $F=0$ therefore gives a formal series
$\rho(A)$ with $\rho'(A)=0$ at the point. In detail the
coefficient of each new term in the implicit equation is
$F_\rho$, and the derivative identity is
$U'+(\rho+A\rho')V'=0$.

Take the product of $F$ over the $2^{16}$ formal sign choices
before substituting the radicands. This yields a polynomial
$H(A,\rho)$ of absolutely bounded degree by evenness in every
radical. By Section 3.1 for **every** fixed $\rho\ne0,1$ the
polynomial $H(\cdot,\rho)$ is nonzero. Although the product
may have repeated factors, some irreducible factor $H_i$
vanishes identically on the formal branch. Differentiating
there gives
$$
            H_i(A,\rho)=\partial_A H_i(A,\rho)=0
$$
at the original point. If $\partial_A H_i$ is nonzero the two
polynomials are coprime. Their resultant in $A$ is a nonzero
polynomial of bounded degree in $\rho$ and vanishes at the
point's ratio. If the derivative is identically zero, take
$p>\deg H$ so $H_i$ depends only on $\rho$, again leaving
boundedly many values. For each such ratio the nonzero
$H(\cdot,\rho)$ allows only boundedly many $A$. Each pair
allows at most $2^{16}$ root choices for each $c$.
This proves the lemma.

## 4. Counting ratios in an interval

For $m\ge2$ write $n_r$ for the number of ordered pairs
$y,z\in I$ coprime to $m$ in both coordinates, with
$z=ry\bmod m$, $r$ a unit. The same upper bounds below
hold on any subset of the pairs. We use
$$
 \begin{aligned}
 \sum_{r\bmod p} n_r^{4/3}
     &\ll P^2(1+P^2/p)^{1/3} &&(p\text{ prime}),\\
 \sum_{r\bmod m} n_r^2
     &\ll_\epsilon m^\epsilon P^2(1+P^2/m) &&(m\text{ arbitrary}).
 \end{aligned}                                                 \tag{11}
$$
In the second line $m=1$ is allowed with just one bin.

For the proof use the lattice of pairs $(h,k)$ satisfying
$k=rh\bmod m$. If $n_r\ge2$ its shortest nonzero vector in
the maximum norm has length $d<P$, by taking differences.
Fix such a vector. Its determinants with the counted pairs
are multiples of $m$ lying in an interval of length at most
$4Pd$, independently of the position of $I$. Each determinant
level lies on a line parallel to the vector, with at most
$1+P/d$ points by minimal spacing. Thus
$$
          n_r\le(1+4Pd/m)(1+P/d)\le 2P/d+8P^2/m .
$$
For $N\ge16(1+P^2/m)$, $n_r\ge N$ implies $d\le 4P/N<m$.
In particular the first component $h$ is nonzero. Put
$H=4P/N$. For each $0<|h|\le H$, $|k|\le H$ there are at
most $(h,m)$ possible $r$. For $H\ge1$,
$\sum_{1\le h\le H}(h,m)\le H\tau(m)$ by counting divisors.
This gives at most $O(\tau(m)P^2/N^2)$ ratios, with an absolute
constant in place of $\tau(m)$ for prime $m$. For $H<1$ there
are none. Sum dyadically above the threshold, using
$\sum n_r\le P^2$ below it. The power $4/3$ gives a convergent
geometric series. For the second moment the number of large
levels is $O(\log(2m))$ by the same restriction on $H$.
This proves (11).

### 4.1 Applying the count to the prime square

Put $\Delta=1/P+1/p$. The proportion with $p\mid yz(y-z)$
is $O(\Delta)$. Among eight independent row coordinates the
event of no singleton has probability $O(\Delta^4)$, since
there are at most four distinct residues. Record the partition
into equal residues and reveal the coordinates in order, paying
at most $\Delta$ at each repeat.

Take $\mathcal R_p(\mathbf x)$ empty on tuples without a
singleton and put $b_r=\Pr_{\mathbf x}(r\in\mathcal R_p(\mathbf x))$. By (8) we have $\sum_r b_r\ll1$. Thus (6) gives
$$
 \begin{aligned}
 \bar E^{1/4}
 &\ll p^{1/4}\Delta+
              P^{-2}\sum_r n_r b_r^{1/4}\\
 &\ll p^{1/4}\Delta+
      P^{-2}\left(\sum_r n_r^{4/3}\right)^{3/4}
                 \left(\sum_r b_r\right)^{1/4}.
 \end{aligned}
$$
Here the first term covers both the exceptional columns and
the tuples with no singleton. Raising to the fourth power and
using (11) gives
$$
        \bar E\ll p\Delta^4+P^{-2}+p^{-1}
                  \ll p/P^4+1/p .
$$
The last inequality uses $2/P^2\le p/P^4+1/p$. This proves
(2) and (1) with absolute constants. The
[equal-column lower bound](PRIME_SQUARES.md#61-the-sharp-scale-for-short-intervals)
gives $M_4(p^2,I)\gg p^2$ for $P\asymp\sqrt p$ by Jensen,
since the mean of $f_{p^2}^2$ on units is one. Now
$\bar E\ge\bar L\ge 2M_4(p^2,I)/p^3$, proving (3).

In particular the [restricted lift count](PRIME_SQUARES.md#61-the-sharp-scale-for-short-intervals)
outside the repeated directions has the requested upper bound
even without the $p^\epsilon$ loss. Equation (3) makes no
lower-bound claim on that restricted part.

## 5. The local estimates for a common pair of columns

For (4) apply (5) directly with
$g_{u,v}(x,y)=f_q(ux+vy)$, summing over unit pairs with weight
$q^{-2}$. Put
$$
 C_q(\mathbf x;y,z)=\sum_{u,v\bmod q}^*
        \prod_{i=1}^8 f_q(ux_i+vy)f_q(ux_i+vz).
$$
This is the earlier complete correlation on the specified
arrangement of corners. The Chinese remainder theorem gives
$C_q=\prod_{p^\nu\parallel q} C_{p^\nu}$ because the inverse
square of each cofactor rescales both coefficients by a unit.
Expanding the eighth power and taking absolute values gives
$$
 \left(\frac{M_4(q,I)}{q^2}\right)^{1/4}
       \le\mathbb E_{y,z}\left(\mathbb E_{\mathbf x}
           \prod_{p^\nu\parallel q}\frac{|C_{p^\nu}(\mathbf x;y,z)|}
                                         {p^{2\nu}}\right)^{1/4}.
                                                                  \tag{12}
$$
We call a prime bad for the column pair when $p\mid yz(y-z)$.
At bad primes the trivial bound for the normalized local factor
is $O(1)$ by the Weil bound at primes and the root formula at
prime squares. At other primes use $\rho=z/y\bmod p$.

**Prime squares.** The signed identity and (8) give
$$
         \frac{|C_{p^2}|}{p^4}\ll
         \mathbf1_{\text{no singleton in }\mathbf x}
            +p^{-1}\mathbf1_{\rho\in\mathcal R_p(\mathbf x)} .  \tag{13}
$$
The absolute value is allowed here since $0\le L\le E$.
The first term forces four row coordinates and the second
restricts the ratio after all eight rows have been chosen.

**Primes.** Absorb $y$ into $v$ and consider
$$
 C_p(\mathbf x;1,\rho)=\sum_{u,v\bmod p}^*
        \prod_{i=1}^8 f_p(ux_i+v)f_p(ux_i+\rho v).
$$
There are algebraic sets $V_{2,p},V_{4,p}$ in the **nine**
variables $\mathbf x,\rho$, of uniformly bounded total degree
and codimension at least two and four respectively, with
$$
       \frac{|C_p|}{p^2}\ll p^{-1}
             +p^{-1/2}\mathbf1_{V_{2,p}}+\mathbf1_{V_{4,p}} .  \tag{14}
$$
We need the ratio as a variable so that a restriction on it
can be counted together with (13).

### 5.1 The nine-variable fourth moment

Work over each extension $F=\mathbb F_{p^n}$ with $Q=|F|$.
Use the trace lift of the additive character and normalization
$Q^{-1/2}$ in $f_F$. For fixed $\rho\ne0,1$, expanding gives
$$
 Q^{-8}\sum_{\mathbf x\in F^8}|C_F(\mathbf x;1,\rho)|^4
   =\sum_{(u_j,v_j)_{j=1}^4}
     \left(\mathbb E_{x\in F}
         \prod_{j=1}^4 f_F(u_jx+v_j)f_F(u_jx+\rho v_j)\right)^8,
$$
where all $u_j,v_j$ are nonzero. If some affine map occurs
an odd number of times, the [eight-map estimate (5)](KLOOSTERMAN_BOXES.md#31-an-estimate-over-every-finite-extension)
gives $O(Q^{-1/2})$ for the inner mean. This uses
[Fouvry, Kowalski and Michel, Theorem 1.5(1)](https://arxiv.org/pdf/1405.2293#page=5)
as in that argument. Thus these tuples cost $O(Q^4)$ together.

If every map occurs evenly, link each $j$ to an index carrying
another copy of $u_jx+v_j$. It must be another index since
$\rho\ne1$. An edge fixes the equality of the slopes and the
ratio of the intercepts, from a bounded list. Every component
contains at least two indices. There are at most two free pairs,
hence $O(Q^4)$ tuples, each with bounded contribution.
Including $\rho$ gives
$$
        \sum_{\rho\ne0,1}\sum_{\mathbf x\in F^8}
                      |C_F(\mathbf x;1,\rho)|^4\ll Q^{13}.      \tag{15}
$$

For the uniform degree assertion use the [same trace-complex construction](KLOOSTERMAN_BOXES.md#32-from-6-to-strata-of-codimension-two-and-four)
on $\mathbb A^8\times(\mathbb A^1\setminus\{0,1\})$. More
explicitly, project away $u,v$ and sixteen nonzero $t_{ij}$
with $u,v$ also nonzero. Use the compactly supported direct
image of the additive character sheaf for
$$
         \sum_{i=1}^8\sum_{j=1}^2
           \left(t_{ij}+(u x_i+v b_j)/t_{ij}\right),
                  \qquad (b_1,b_2)=(1,\rho),
$$
with Tate twist $(8)$. The trace is the required sum over
every extension. Mixedness with integral weights and uniform
complexity follow by the same direct image and bounded-degree
estimates cited there. Equivalently extend by zero at the
excluded ratio values. Apply [Fouvry, Kowalski, Michel and
Sawin, Theorem 2.4](https://arxiv.org/pdf/2511.09459v4#page=14)
with $m=2$, $A=13$. The dimensions for weights $3,4$ are at
most $13-6=7$ and $13-8=5$. Taking closures and using the
trivial bound at the last stratum gives (14).
This use of the preprint is confined to the primes of
exponent one in (4).

## 6. Combining the conditions over different primes

Assume $q>1$ and put $s=\min(1/4,\log P/\log q)$, so
$q^s\le P$. We show that the fourth power of the right side
of (12) is $O_\epsilon(q^{-4s+\epsilon})$.

### 6.1 Record the bad primes

Split column pairs according to the product $D$ of the bad
primes, and choose one vanishing factor of $yz(y-z)$ for
each such prime. Thus $D=D_1 D_2 D_3$ with coprime factors
requiring $D_1\mid y$, $D_2\mid z$, $D_3\mid y-z$.
The relative size $\lambda$ of this class satisfies
$$
     \lambda\le(1/D_1+1/P)(1/(D_2D_3)+1/P)\ll 1/D+1/P.
$$
This follows by counting $y$ first. If $D>P$, use the trivial
bound everywhere in (12). The fourth power of this class's
contribution is $\ll_\epsilon q^\epsilon P^{-4}$ as required.
Henceforth $D\le P$ and $\lambda\ll 1/D$.

### 6.2 Reveal the rows before the ratio

Choose one summand of each local bound (13), (14). At each
prime reveal the variables in the same order
$$
                   x_1,\ldots,x_8,\rho .
$$
For the algebraic sets of (14), use the [successive slicing argument](KLOOSTERMAN_BOXES.md#4-short-intervals-simultaneously-at-all-prime-divisors).
On each irreducible component a coordinate is constant, or
slicing at the specified value drops dimension by at least
one. The sum of degrees of the resulting components stays
bounded by the hyperplane case of Bézout. Recording the choices
of components and constant positions takes boundedly many
possibilities per prime. Thus at least the codimension many
positions are forced, each with boundedly many values given
the preceding variables. In (13) use the partition of the
eight rows or the bounded ratio list directly.

For each record, at the row stage all restrictions used for
counting depend only on current and previous rows. In particular
one can ignore any test on a free final ratio. If the primes
forcing $x_i$ have product $d_i$ and their full prime powers
have product $d_{i,*}$, the conditional proportion for given
residues is at most
$$
        1/d_i+1/P\le 2d_{i,*}^{-s},
$$
since $d_{i,*}\le d_i^2$ and $d_{i,*}\le q$. Thus each
forced row contributes $p^{-s}$ at a prime and $p^{-2s}$
at a prime square. Denote the probability of passing the
recorded row restrictions by $U$. It is bounded by the
product of these costs up to $O_\epsilon(q^\epsilon)$.

Let $a$ be the product of exponent-one primes forcing the
ratio and $b$ the product of primes doing so at exponent two.
Set $m=ab$. Then $a b^2\mid q$. For each row tuple surviving
the restrictions there are at most $O_\epsilon(q^\epsilon)$
possible ratios modulo $m$ by CRT. If $m=1$ the list has
one entry. Put $B_r$ equal to the probability of passing the
row requirements with $r$ in the resulting list. We have
$$
                        \sum_r B_r\ll_\epsilon q^\epsilon U .
$$
This construction keeps the dependence of the final ratio
on the row tuple. It makes no independence assumption between
exceptional sets at different primes.

### 6.3 Pay for the final ratio

For our column class let $n_r$ count the pairs of ratio $r$
modulo $m$. Both columns are units there. The contribution in
(12) of the row and ratio restrictions alone, to the fourth
power, is bounded by
$$
 \begin{aligned}
 \left(P^{-2}\sum_r n_r B_r^{1/4}\right)^4
  &\le P^{-8}\left(\sum_r n_r\right)^2
                  \left(\sum_r n_r^2\right)\left(\sum_r B_r\right)\\
  &\ll_\epsilon q^\epsilon D^{-2}(1/m+1/P^2)\,U .              \tag{16}
 \end{aligned}
$$
The first line uses Cauchy twice and the second uses (11)
and $\sum n_r=\lambda P^2$. Now
$$
       D^{-2}\le\prod_{p^\nu\parallel q,\ p\mid D}p^{-4\nu s},
       \qquad 1/m+1/P^2\le 2a^{-s} b^{-4s}.
$$
Indeed $4\nu s\le2$, and $a^s b^{4s}$ is at most both $ab$
and $(ab^2)^{2s}\le P^2$. Thus (16) gives the needed cost at
every bad prime and pays $p^{-s}$ per restricted prime ratio,
$p^{-4s}$ per restricted prime-square ratio.

Restoring the coefficients in (13) and (14), the remaining
costs in this fourth power are as follows.

| Local term | Bound after counting | Required bound |
| --- | ---: | ---: |
| Prime, generic | $p^{-1}$ | $p^{-4s}$ |
| Prime, codimension two | $p^{-1/2-2s}$ | $p^{-4s}$ |
| Prime, codimension four | $p^{-4s}$ | $p^{-4s}$ |
| Square, no singleton | $p^{-8s}$ | $p^{-8s}$ |
| Square, forced ratio | $p^{-1-4s}$ | $p^{-8s}$ |

Every bound suffices since $s\le1/4$. We may sum the fourth
roots of the bounds over records by subadditivity of the
fourth root. Bounded choices per prime and fixed powers of
divisor functions together cost $O_\epsilon(q^\epsilon)$
after decreasing the initial $\epsilon$. This proves (4)
since $q^{2-4s}=\max(q,q^2/P^4)$. Modulus one is immediate
with the convention $f_1=1$.

## 7. A uniform bound for each cubefree partner

Retain the [corrected inverse sum, weights and scales](PRIME_SQUARES.md#4-a-weighted-second-moment)
with $d\sim A$, $y\sim B$, $AB\asymp R$, and numerator
interval length $\asymp K$. For $J=BA^2/H$ set
$$
 \mathcal D=(1+B/A^2)(1/J+1/B)(1+B/K^4),\qquad
             y_3=\prod_{\substack{p^v\parallel y\\v\ge3}}p^v .
$$
For every fixed $y\sim B$ we now have
$$
 \boxed{\displaystyle
 \frac1{HA^2}\sum_{m\sim H}|F_{m,y}|^2
       \ll_\epsilon X^\epsilon
     \left(\frac KA+\frac{K^3}{R}
      +(\mathcal D y_3^5)^{1/16}\frac{K^2\sqrt{AR}}H\right).}    \tag{17}
$$
In particular $y_3=1$ for every cubefree $y$. This is uniform
in the coefficients, which may depend on $y,d,k$ and are
bounded by one and independent of $m$.

Here are the changes to [the proof of (9)](PRIME_SQUARES.md#41-a-matrix-inequality-for-residue-classes).
Keep its split $ydd'=VqDD'$ and write $j$ for the nonzero
completion frequency, $G=(j,ydd')$ and
$$
             R_*=\prod_{\substack{p^2\parallel y,\ p\nmid dd'\\
                                       p\parallel j}}p .
$$
First, (4) allows the weight in the [multiplicity argument](PRIME_SQUARES.md#43-sampling-with-varying-moduli)
to be simply $U_*=(d,d')(y/q)$. The factor $q_2^{1/2}$ there
was precisely the loss in the previous rectangle estimate.
The bound $\langle T_q^4/U_*\rangle\ll_\epsilon X^\epsilon\mathcal D$
therefore holds with this smaller weight.

Second, the projection in the residue-class inequality has
rank at most both $V$ and the number of columns. Keep this
second bound even when the period exceeds the interval length.
With the [support condition from (14)](PRIME_SQUARES.md#42-completion-and-the-local-factors)
we can use
$$
           W_*=\min(V,K)^{1/4}G^{1/2}(1/R_*+1/K)^{1/2}
$$
up to constants. Since $R_*^2\mid V$,
$$
    R_*^3\left(\frac{\min(V,K)}{V}\right)^4
                       (1/R_*+1/K)^8\ll 1 .                    \tag{18}
$$
For $R_*\le K$ this is $O(R_*^{-5})$. For $R_*>K$ it is
$O(R_*^{-5} K^{-4})$.

Consequently $W_*^{16}U_*\ll V^4 G^8 U_*/R_*^3$.
In the [local valuation count](PRIME_SQUARES.md#44-the-arithmetic-cost-in-the-first-factor)
the undisturbed exact square now has exponent zero. The only
other excess at exact squares is $3$ when $p\parallel j$ and
$p\nmid dd'$, absorbed in full by $R_*^3$. All other costs
are unchanged. Hence
$$
      \left\langle(W_*^{16}U_*)^{1/15}\right\rangle
                      \ll_\epsilon X^\epsilon y_3^{5/15}.
$$
Hölder as in that proof gives (17). At the opening scales
$\mathcal D\asymp K^{-2}$ and $K^2\sqrt{AR}/H=1$, proving
the claimed $K^{-1/8+\epsilon}$ bound for each cubefree $y$.
When $y=p^2$ only $q=1,p^2$ occur, so (1) suffices.

The previous joint estimate already had the factor
$\mathcal D^{1/16}$ without a loss from $y$. Thus (17)
does not enlarge the [step ranges](PRIME_SQUARES.md#1-consequences-for-the-step)
by itself. The unresolved signed contribution on longer
steps is still needed for the original prime problem.

## 8. The pairs actually selected by the arithmetic

A separate question concerns the loss in passing to **all**
coefficient pairs. Consider the [earlier numerical sample](KLOOSTERMAN_BOXES.md#7-checks-and-the-next-question)
at $q$ prime, $q\asymp K^4$, $I=[K,2K)$, with integer $K$
tending to infinity. Write $M=1080$ and $h=\pm2$. Take
$$
   d,d'\sim K^2,\quad (dd',Mq)=1,\quad(d,d')=1,\quad
          1\le j\le K^2,\quad(j,qdd')=1 .
$$
Let $\mathbb E_{\rm sel}$ be the uniform average over these
triples, including multiplicities in the resulting coefficients
$$
          (u,v)=s(d',-d),\qquad s=-hj\overline{M(dd')^2}\bmod q .
$$
There are $\asymp K^6$ triples. For a lower bound impose
pairwise coprimality at primes up to a fixed cutoff and the
conditions at primes of $M$. The densities outside $M$ are
$1-3/p^2+2/p^3$, with positive product. For fixed cutoff the
box has the resulting density up to $o(1)$ by CRT. Larger
common primes cost $O(K^6\sum_{p>\text{cutoff}}p^{-2})$ by
counting multiples, and $q>2K^2$ eventually. Each coefficient
pair has $O(1)$ preimages by the
[determinant argument](PRIME_SQUARES.md#43-sampling-with-varying-moduli)
since $d,d'$ are coprime, $K^4/q\asymp1$ and $K^2/q\ll1$.

The full moment gives
$\mathbb E_{\rm sel} T_q^4\ll K^{-2}$ and hence
$\mathbb E_{\rm sel} T_q\ll K^{-1/2}$. Here for a single prime
the constant is absolute up to the fixed comparison of scales.
Indeed the [prime rectangle bound](KLOOSTERMAN_BOXES.md#32-from-6-to-strata-of-codimension-two-and-four)
with its codimensions two and four gives
$O(q+q^{3/2}/K^2+q^2/K^4)=O(K^4)$ for the full moment.
There are no divisor losses in this case.

### 8.1 Repeated rows and columns

Denote by $T_{\rm rep}$ the contribution to $T_q$ of
$x_1=x_2$ or $y_1=y_2$, retaining the denominator $K^4$.
In this sample,
$$
            \boxed{\displaystyle
       \mathbb E_{\rm sel} T_{\rm rep}=2/K+O(K^{-5/4}).}         \tag{19}
$$
This uses the trace-function results in Section 5.
We give details because the selected sample has only a
proportion of order $K^{-2}$ of all coefficient pairs.

First center the squared trace. For a finite extension $F$
of $\mathbb F_q$ write $g_F(w)=f_F(w)^2-1$ on $F^\times$
and $g_F(0)=0$. Then
$$
     \sum_{a,b\bmod q}^*
        \left|\mathbb E_{\ell\in I} g_{\mathbb F_q}(a+b\ell)\right|^8
                     \ll q+q^{3/2}/K^2+q^2/K^4 .              \tag{20}
$$
To verify the input, for four nonconstant affine maps on $F$
the mean of the product of the four $g_F$ values is
$O(|F|^{-1/2})$ if a map occurs exactly once. On the common
open set the trace $g_F$ is that of the trace-zero endomorphisms
of the rank-two Kloosterman sheaf. Indeed purity identifies
the dual trace with the conjugate of the normalized trace,
and the scalar subspace contributes one. For **distinct** affine
maps the joint geometric monodromy is the product of the
$\mathrm{SL}_2$ groups, by [Fouvry, Kowalski and Michel,
Lemma 2.4](https://arxiv.org/pdf/1405.2293#page=9) and the
[strict generosity argument in their proof of Theorem 1.5](https://arxiv.org/pdf/1405.2293#page=26),
applied to the rank-two Kloosterman sheaf. These statements
are geometric and apply to the maps over the extension.
A singleton factor acts on its trace-zero endomorphisms with
no invariants, since the commuting endomorphisms are scalar.
Thus the tensor has no geometric coinvariants either, by
semisimplicity. The trace formula and weights give the stated
bound, with bounded dimensions for these four bounded-conductor
pullbacks. Excluding the zeros costs at most $O(1/|F|)$.

Now for $\boldsymbol\ell\in F^8$ use
$$
       C_F'(\boldsymbol\ell)=
          \sum_{a,b\in F^\times}\prod_{i=1}^8 g_F(a+b\ell_i).
$$
In its fourth moment over $\boldsymbol\ell$, the four affine
maps without a singleton have at most two free pairs of
coefficients. The rest contribute $O(|F|^{-4})$ per tuple
after averaging over the eight coordinates. Hence
$\sum_{\boldsymbol\ell}|C_F'|^4\ll |F|^{12}$ over every
extension. The relevant trace complex is the compactly
supported direct image along $a,b$ of the tensor of eight
pullbacks of the trace-zero endomorphism sheaf extended by
zero at zero. It has integral weights and uniformly bounded
complexity by the same operations as in Section 5.1, including
tensor, dual and the fixed open restriction. Equivalently one
can expand the centered product on the locus of nonzero
arguments and use the explicit character-sum complexes of
Section 5.1 for each term, using shifts for the minus signs.
The stratification theorem with $A=12,m=2$ gives dimensions
at most six and four in eight variables. Average the resulting
bound for $|C'|$ on $I^8$ as in Section 6.2, paying $O(1/K)$
per forced coordinate, to get (20).

For fixed $x\in I$ the map $(u,v)\mapsto(ux,v)$ is a
permutation of the unit pairs. Bounded multiplicity and (20)
give
$$
  \mathbb E_{\rm sel}
     \left|\mathbb E_{\ell\in I}g_{\mathbb F_q}(ux+v\ell)\right|^8
                            \ll K^{-2}.
$$
The possible zero argument changes the inner mean by
$O(1/K)$ on replacing $g_{\mathbb F_q}$ by $f_q^2-1$, since
$v$ is a unit. Put $B_x=\mathbb E_{\ell\in I}f_q(ux+v\ell)^2$.
We obtain $\mathbb E_{\rm sel}|B_x-1|\ll K^{-1/4}$, and the
same for $|B_x^2-1|$ since $0\le B_x\le4$.
The repeated-row contribution is $K^{-1}\mathbb E_x B_x^2$.
Interchanging the two coefficients gives the same estimate
for the repeated columns, and the intersection costs
$O(K^{-2})$. This proves (19).

### 8.2 A remaining signed average

Write $T_{\rm dist}=T_q-T_{\rm rep}$, so both row indices
differ and both column indices differ. Linear arguments of
$f_q$ may still coincide. The next target in this sample is
$$
          \left|\mathbb E_{\rm sel} T_{\rm dist}\right|
                         \ll K^{-1/2-\eta}
                 \qquad \text{for some }0<\eta<1/2 .           \tag{21}
$$
The negative side is already $O(1/K)$ by $T_q\ge0$ and the
trivial bound for $T_{\rm rep}$. A proof of (21) would give
$\mathbb E_{\rm sel} T_q^{1/4}\ll K^{-1/8-\eta/4}$ by Jensen.
The corresponding gain in the original step estimate would
still require the other moduli, weights and nearby ranges
of scales. The [distinct-rectangle estimate](DISTINCT_RECTANGLES.md)
proves (21) with a mean absolute bound $O_\epsilon(K^{-5/8+\epsilon})$
and treats the transfer to the step ranges.

## 9. Reproducible checks

The [counting code](checks/column_ratios.py) tabulates
$(S\bmod p^2,D_*\bmod p)$ for a single rectangle over all
coordinates and choices of roots at each $c,t$. It convolves
two copies by FFT, rounds to integer counts and uses the
symmetry under negating all roots to pair with the other two
rectangles. Reducing the first coordinate modulo $p$ gives
the critical count as well. With $P=\lceil\sqrt p\rceil$ and
$I=[P,2P)$ the [archive](checks/column_ratios.csv) includes

| $p$ | $P$ | $p\bar E$ | $p\bar L$ | $M_4/p^2$ |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 3 | 55.0118 | 44.9171 | 18.5292 |
| 17 | 5 | 67.3346 | 37.8281 | 16.9336 |
| 29 | 6 | 80.1697 | 50.0019 | 23.6187 |
| 37 | 7 | 82.3399 | 41.0737 | 19.4242 |
| 53 | 8 | 61.0871 | 40.7886 | 19.8180 |

The fourth moments agree to ten decimal places with all nine
overlapping rows of the [independent direct sums](checks/prime_squares.csv).
These computations are checks on the identities.

The [selected sample](checks/selected_rectangles.py) uses the
first prime $q>K^4$, $h=2$, and the restrictions in Section 8.
Here are some [sample means](checks/selected_rectangles.csv).

| $K$ | $q$ | Triples | $T_q$ | $T_{\rm rep}$ | $T_{\rm dist}$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 257 | 320 | 0.493144 | 0.497400 | -0.004256 |
| 6 | 1297 | 3150 | 0.331997 | 0.332640 | -0.000642 |
| 10 | 10007 | 69012 | 0.200115 | 0.200197 | -0.000082 |
| 14 | 38431 | 470878 | 0.142802 | 0.142819 | -0.000017 |

The small signed remainders motivate (21). The sample is too
short to estimate an exponent.

The [tests](checks/test_column_ratios.py) also check the
orthogonality calculation, a direct fourth convolution,
the two-variable reduction, ratio multiplicities, the common
column CRT factorization, even patterns of affine maps and the
repeated-coordinate subtraction.
[MixedColumnRatios.lean](BitstringSieve/MixedColumnRatios.lean)
checks the finite fourth-norm and multiplicity inequalities,
the determinant and critical-point algebra, and the dimension,
rank and exponent comparisons. The curve argument, interval
counts, trace-function estimates and analytic transfer are
outside Lean.

From the Lean directory run

```text
python -B checks/column_ratios.py
python -B checks/selected_rectangles.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```
