# The first harmonic with one trial prime fixed

The [Jacobi phase study](JACOBI_PHASES.md#63-the-surviving-direction)
left one exceptional power in the block $d=e=W/2,\ t=W/6$. Here we
keep that power, use the **prime** partner test $M$, and separate
the coefficients by the smaller prime $p$ of the trial $c=pq$.
The two tests left in a row are primality of $q$ and of $pq+h$,
where $h=2$ or $-2$.

**The same signed discrepancy occurs on two rough composites.**
Enlarge the row by letting the cofactor run over integers $n$.
Sieve $n$ and $pn+h$ separately, keeping all primes and some
composites. Compare the four counts with an explicit density model.
In prime-count units the four errors have the form
$$
 \begin{pmatrix} D_p & -D_p \\ -D_p & D_p \end{pmatrix}
       + \text{controlled errors}.
$$
The errors in this approximation can be summed **in absolute value
over $p$**. The quantity $D_p$ is the original first-harmonic
discrepancy on that row, divided by its matched weight. Thus even a
selection of rows made after seeing the signs obeys the transfer.
There is no assertion that $D_p$ itself is small.

For the whole sample the version using only rough composites applies
when $(1-\alpha)\log X/\log\log X\to\infty$. This includes every
fixed $0.9\le\alpha<1$. For thinner strips we exhibit a boundary
term involving primes in a single progression per row. We also give
a version at fixed $\alpha$ with a bounded number of factors for any
prescribed accuracy. The estimates are on paper.

## 1. Rows and the main statement

Use [the original trials](MIXED.md#2-counting-the-trials) in each
orientation separately. Set
$$
 P=p_N,\quad X=P^2,\quad L=\log X,\quad
 L^{-A}\le\delta=1-\alpha\le1/10,\quad
 \lambda=\log((2-\alpha)/\alpha),\qquad
 \mathfrak S=2\prod_{\ell>2}(1-(\ell-1)^{-2}).
$$
Here and below $\ell$ in prime products denotes a prime. Write
$h=2$ for CP and $h=-2$ for PC. If $p_j^2\le c+\max(h,0)<p_{j+1}^2$
with $3\le j<N$, the trial requires $c$ composite and
$P^-(c)>p_j^\alpha$. As before put
$$
 Z=\mathfrak S\sum_{c\ \mathrm{trial}}1/\log(c+h)
       \sim \mathfrak S\lambda X/L^2 .
$$
The target studied here is the mixed prime count divided by $Z$
tending to one. It is an intermediate problem for the sieve.

Fix a desired saving $J>A+5$ and ignore $c<X/L^F$ for a sufficiently
large fixed $F$ depending on $J$. Every remaining trial is $pq$
with primes $X^{0.43}<p\le q<X^{0.57}$, including squares. Define
$I_p$ to be the **integer interval** of $n\ge p$ with
$$
 c=pn\ge X/L^F,\qquad
 p_j^2\le pn+\max(h,0)<p_{j+1}^2,\quad 3\le j<N,\quad p>p_j^\alpha .
$$
Only primes $p$ with a nonempty interval are used. This is an
interval since the window index is nondecreasing. The last condition
tests $p$ even when $n$ has smaller prime factors. Primality of
$n$ restores the exact trial rule. Set $b=pn+h$ in a row.
All $p,n$ lie between $X^{0.43}$ and $X^{0.57}$ for large $X$,
by the same size argument. In particular $p\le P$.

### 1.1 The actual harmonic

In [the definition of the moment](JACOBI_PHASES.md#12-the-phase-and-the-twist)
take the partner indicator $G=\mathbf1_{\rm prime}$. Choose either
of the [earlier resolutions](EQUAL_CONDUCTOR.md#5-one-block-with-three-specified-conductors),
or either all-power resolution in the phase note. In each interval
$I$ replace the trial coefficient by
$$
 F_{I,p}(\chi)=\overline{\chi(p)}
   \sum_{\substack{q\in I_p\ \mathrm{prime}\\pq\in I}}\overline{\chi(q)}.
$$
This defines $M_{1,p}(u)$ by linearity, with the original phase and
the original twist $(\chi\psi)(u)$. Let $\mathcal P$ be the primes
in $(X^{1/3},2X^{1/3}]$. Write
$$
 w=\frac14\prod_{\ell\mid W/6}\left(1-\frac{\ell+1}{(\ell-1)^2}\right),
 \qquad D_p=\frac{M_{1,p}(1)-\mathbb E_{a\in\mathcal P}M_{1,p}(a)}{w}.
$$
Here $w\asymp1/\log L$. The sums are real by conjugate pairing.
The original discrepancy divided by $w$ is $\sum_p D_p$ up to
$O_J(XL^{-J})$ by the absolute kernel estimate recalled in Section 3.

### 1.2 Two cutoffs and four cells

Put $s=\lceil C_J\log L/\log\log L\rceil$, $k=4s+4$, and
$$
 v=X^{1/(6k)},\qquad
 u_p=
 \begin{cases}
 (P/p)^{1/(2k)},&p\le P/L^B,\\
 2,&p>P/L^B .
 \end{cases}                                                \tag{1}
$$
Choose $C_J,B$ sufficiently large. Call the second range the edge.
Off the edge $u_p$ tends uniformly to infinity. In all cases
$2\le u_p\le v<p$ for large $X$. Call an integer $z$-rough if
it has no prime divisor $\le z$. The two letters in a cell refer
in order to $n$ and $b$, independently of the orientation of the
original trial. P means prime, C means rough composite, R means
either. Use cutoff $u_p$ for $n$ and $v$ for $b$.

Write $N_{ij,p}$ for the counts on $I_p$. Define
$$
 V(z)=\prod_{\ell\le z}(1-1/\ell),\qquad
 U(z)=\prod_{2<\ell\le z}(1-1/(\ell-1)),\qquad
 S_v=U(v)/V(v)=2\prod_{2<\ell\le v}(1-(\ell-1)^{-2}).
$$
The model is a sum over **all integers** in the interval.
With $x_n=1/\log n$ and $y_b=p/((p-1)\log b)$ put
$$
 \begin{pmatrix} T_{PP,p}&T_{PC,p}\\ T_{CP,p}&T_{CC,p}\end{pmatrix}
  =\sum_{n\in I_p} S_v
   \begin{pmatrix}x_n\\ U(u_p)/S_v-x_n\end{pmatrix}
   \begin{pmatrix}y_b & V(v)-y_b\end{pmatrix}.              \tag{2}
$$
The factor $p/(p-1)$ accounts for $b$ automatically avoiding zero
modulo $p$. As $S_v=\mathfrak S+O(1/v)$, replacing $S_v$ by the
full series here costs less than any log power times $X$.
Summing gives $\sum_p T_{PP,p}=Z+O_J(XL^{-J})$ by the prime
number theorem in $n$ with partial summation, since
$\sum_p X/p\ll XL$. All such estimates allow increasing $F$ first.

Define $E_{ij,p}=N_{ij,p}-T_{ij,p}$, using addition for margins
such as PR. On the edge only, set
$$
 A_p=\#\{b\ \mathrm{prime}: b=pn+h,\ n\in I_p\}
                -\sum_{n\in I_p}y_b.                        \tag{3}
$$
Put $A_p=0$ elsewhere. On the edge this is exactly $E_{RP,p}$
since $b$ prime forces $n$ odd and $U(2)=1$. It is a prime
progression error at residue $h$ modulo $p$ without a primality
test on $n$.

**Row theorem.** With the choices above,
$$
 \boxed{\quad
 \sum_p\left\|
  \begin{pmatrix} E_{PP,p}&E_{PC,p}\\ E_{CP,p}&E_{CC,p}\end{pmatrix}
  -\begin{pmatrix}D_p&-D_p\\ A_p-D_p&D_p-A_p\end{pmatrix}
 \right\|_1 \ll_J XL^{-J}.
 \quad}                                                     \tag{4}
$$
The norm sums absolute values of all four entries. In particular
the first-harmonic problem on the full sample is equivalent to
$$
 \sum_p (N_{CC,p}-T_{CC,p}+A_p)=o(Z).                         \tag{5}
$$
If $\delta L/\log L\to\infty$, Section 4 removes the edge altogether
and (5) becomes
$$
 \boxed{\displaystyle
 \sum_{p\le P/L^B}(N_{CC,p}-T_{CC,p})=o(Z).}                  \tag{6}
$$
The sign is positive. Both $n$ and $pn+h$ in this count are
composite. The smaller prime $p$ need no longer be the least
factor of $pn$ in the new count. The required precision in (6)
is on the scale of the prime count, even if the rough composite
count is much larger. A relative asymptotic for that larger
quantity alone can be insufficient.

## 2. Three estimates at the actual gap

We prove
$$
 \sum_p\big(|E_{PR,p}|+|E_{RP,p}-A_p|+|E_{RR,p}|\big)
       \ll_J XL^{-J}.                                       \tag{7}
$$
This part does not change $h$ or use Jacobi sums. All three
estimates also hold if one chooses an arbitrary subinterval of
each $I_p$ before counting and forming the model.

### 2.1 A common truncation argument

Here is a short version of the fundamental lemma sufficient for
all three estimates. Suppose a finite sample with nonnegative
weights has a forbidden event at each prime $\ell\le z$. For
squarefree $d$ composed of these primes let the mass where all
events at $\ell\mid d$ occur be
$$
 M\prod_{\ell\mid d}g_\ell+r_d,
 \qquad 0\le g_\ell\le\min(2/\ell,2/3).
$$
Allow $d=1$, so $M$ can be an approximate total. For $s\ge2$ an
integer the mass avoiding every event is
$$
 M\prod_{\ell\le z}(1-g_\ell)
   \big(1+O(\exp(-2s\log s+O(s)))\big)
 +O\left((1+\log\log(3z))
       \sum_{d\le z^{4s+4}} |r_d|\right),                   \tag{8}
$$
with the same restriction on $d$ in the sum.

Indeed split at $z,z^{1/2},z^{1/4},\ldots$ down to a point below
two. In block $i$ starting at $i=0$ truncate inclusion-exclusion
after degree $2(s+i)$ for an upper bound $B_i$, and one degree
earlier for a lower bound $b_i$. These bounds follow from the
alternating partial binomial sum on the number of events present.
The $B_i$ are nonnegative. By telescoping, upper and lower bounds
for full survival are
$$
 \prod_i B_i,\qquad
 \prod_i B_i-\sum_i (B_i-b_i)\prod_{j\ne i}B_j .
$$
Each monomial has modulus at most
$z^{\sum_i2(s+i)2^{-i}}=z^{4s+4}$ and multiplicity at most one
plus the number of blocks. Under independent events of probabilities
$g_\ell$, each block has $\sum g_\ell\ll1$ by the prime harmonic
sum, and hence survival probability bounded below by an absolute
constant. The expected difference $B_i-b_i$ is at most
$C^{2(s+i)}/(2(s+i))!$ by expanding a power of $\sum g_\ell$.
Divide by block survival, sum these bounds, and use independence
between blocks. Both bounds have the stated relative error in
the model. The remainder terms give (8).

For (1) choose $C_J$ so this relative error is $O(L^{-J-5})$.
We use the [Bombieri–Vinogradov theorem, Kedlaya, Theorem 17.1](https://kskedlaya.org/ant/chap-bombieri.html)
in the form
$$
 \sum_{m\le T^{1/2}/(\log T)^C}\max_{(a,m)=1}\max_{t\le T}
 \left|\pi(t;m,a)-\frac{\operatorname{Li}(t)}{\varphi(m)}\right|
       \ll_D T(\log T)^{-D}.                                \tag{9}
$$
Here $C=C(D)$ and the integral starts at two. To pass from the
stated endpoint form for $\psi$ to (9), take a grid of spacing
$T/(\log T)^{D+5}$ and use monotonicity between grid points.
The sum of $1/\varphi(m)$ is $O(\log^2 T)$. Request a larger
saving at the grid points and increase $C$ first to allow the
smallest nonzero endpoint. Higher powers cost
$O(\sqrt T\log^2 T)$ per modulus and partial summation gives
(9). This also permits arbitrary pairs of endpoints. Errors of
size $O(1)$ per modulus when replacing logarithmic integrals by
unit-step sums will be negligible.

### 2.2 Prime cofactor and rough partner

For fixed $p$ take primes $n\in I_p$. At odd $\ell\le v$ the
condition $\ell\mid pn+h$ selects one **reduced** class of $n$.
At two there is no obstruction. The simultaneous density on odd
squarefree $d$ is $1/\varphi(d)$ by (9) with $T=2X/p$. Indeed
$v^k=X^{1/6}$ lies below the range in (9) since $p\le\sqrt X$.
With $M=\sum_{n\in I_p} x_n$, (8) gives the main term
$$
 U(v)\sum_{n\in I_p} x_n=T_{PR,p}.
$$
We can save arbitrary log powers in the sum of remainders for
each $p$, relative to $X/p$. Summation in $p$ proves the PR part
of (7).

### 2.3 Rough cofactor and prime partner

Now the variable being tested for primality is $b$. On primes
$b=pn+h$ in the corresponding interval, $d\mid n$ asks exactly
for
$$
 b\equiv h\pmod{pd}.
$$
Even $d$ are impossible. For odd $d$ composed of primes through
$u_p$ the residue is reduced and
$\varphi(pd)=(p-1)\varphi(d)$. The expected initial mass is
$\sum_{n\in I_p} y_b$ by the change of variable $b=pn+h$.
Indeed the logarithmic integral in $b$ divided by $p-1$ differs
from that sum by $O(1)$ by monotonicity. Applying (8) now gives
the main term
$$
 U(u_p)\sum_{n\in I_p} y_b=T_{RP,p}.
$$
For the remainders use (9) once at $T=2X$. Off the edge
$$
 pd\le p u_p^k=\sqrt{pP}\le P/L^{B/2}.
$$
Choose $B$ larger than twice the exponent needed in (9) with
room for the log losses. Each modulus identifies $p$ as its
largest prime factor, so the sum of **absolute** errors in (9)
pays for all rows at once. There are at most $P$ endpoint errors
of size $O(1)$. At the edge we keep (3) exactly. This is the one
place the proof needs a margin below the square root.

### 2.4 Both entries rough

For integer $n$ each odd $\ell\le u_p$ rules out two distinct
residues, namely $0$ and $-h/p$. At two there is one forbidden
residue. For $u_p<\ell\le v$ only $-h/p$ is forbidden. Thus the
survival product is exactly $U(u_p)V(v)$ by
$(1-1/\ell)(1-1/(\ell-1))=1-2/\ell$. For each $d$ the Chinese
remainder theorem costs $O(2^{\omega(d)})$ in endpoint error.
With $z=v$ in (8) the total error from these remainders is
$\ll P X^{1/6}L^{O(1)}$, using $2^{\omega(d)}\le\tau(d)$.
The main term is $|I_p|U(u_p)V(v)=T_{RR,p}$, proving (7).

It follows already that at gap two
$$
 E_{CC,p}=E_{PP,p}+E_{RR,p}-E_{PR,p}-E_{RP,p}.             \tag{10}
$$
In particular moving either roughness cutoff within the ranges
allowed by the proof has no leading effect on the CC error.
Precisely, one can decrease either cutoff so long as $2\le u_p\le v$,
$v$ still grows faster than all log powers for using the same PP
baseline, and $u_p=2$ on the edge. The change in CC errors then
sums in absolute value to $O_J(XL^{-J})$. The same statement
holds for the shell of composites removed in such a change, by
subtracting the counts and models. This evaluates contributions
with a visible small prime factor without knowing the PP count.

## 3. Identifying the PP error with the first harmonic

The comparison over prime shifts must be valid after taking
absolute values over rows. The earlier comparison averaged over
trial products first. To keep $p$ fixed we smooth the **partner**
prime indicator instead.

### 3.1 A mean square on the trial side

Write
$$
 K(c)=\mathbb E_{a\in\mathcal P}\mathbf1_{\rm prime}(c+ha),\qquad
 \sigma(c)=\mathbf1_{c\ \mathrm{odd}}\mathfrak S
      \prod_{\substack{\ell\mid c\\\ell>2}}\frac{\ell-1}{\ell-2}.
$$
For each fixed $D>0$,
$$
 \sum_{3\le c<X}\left|K(c)-\frac{\sigma(c)}{\log c}\right|^2
       \ll_D XL^{-D}.                                       \tag{11}
$$
This is an average over all integer locations. It uses no
assumption about the joint primality of the two entries of a row.

Here are details of the adaptation of
[the short-shift argument](SHORT_SHIFTS.md#3-why-the-short-scale-works).
Use $f(t)=\mathbf1_{3\le t\le2X}\mathbf1_{\rm prime}(t)$, with
density $m(t)=\mathbf1_{3\le t\le2X}/\log t$ on that interval
and zero outside. Omitting the prime 2 costs $O(X^{1/3})$ in
squared norm. Write $\widehat f(\theta)=\sum_t f(t)e^{2\pi i t\theta}$.

For fixed $E,D'$ and a reduced rational $a_0/k_0$, $k_0\le L^E$,
the following bound holds on a whole neighborhood.
$$
 \int_{|\beta|\le L^E/X^{1/3}}
 \left|\widehat f(a_0/k_0+\beta)
       -\frac{\mu(k_0)}{\varphi(k_0)}\widehat m(\beta)\right|^2
       d\beta\ll XL^{-D'}.                                  \tag{12}
$$
To prove it, put $H=\lfloor X^{1/4}\rfloor$. Apply
[Koukoulopoulos, Theorem 1.1 and the unconditional density bound (1.2)](https://arxiv.org/pdf/1405.6592#page=2)
on dyadic ranges $Y\le j<2Y$ with $X/L^G\ll Y\le 2X$,
for $G$ sufficiently large. The required condition
$L^{2E}\le H/Y^{1/6+\epsilon}$ holds with room for a fixed small
$\epsilon$. The theorem bounds the integrated maximum over reduced
classes of the error in the log-weighted prime count on $(j,j+H]$,
relative to $H/\varphi(k_0)$, by $O_D(YH L^{-D})$ for arbitrary
$D$. Integer $H$ makes the integrand constant between consecutive
integers.

Form the sequence
$$
 g(n)=f(n)e^{2\pi i a_0 n/k_0}
       -\frac{\mu(k_0)}{\varphi(k_0)}m(n).
$$
Sum the class estimates with their phases, using that the sum of
phases over the units is $\mu(k_0)$. Divide by $\log j$ to remove
the log weights, with error $O(H/Y)$ in a normalized interval
average since $\log(n/j)=O(H/Y)$. All primes here exceed $k_0$.
This gives
$$
 \sum_{j\in\mathbb Z}\left|\frac1H\sum_{j<n\le j+H}g(n)\right|^2
    \ll XL^{-D'}.
$$
Indeed the normalized averages are bounded, so the first absolute
moment suffices. Choose the saving to absorb the $O(L^E)$ classes.
The initial segment and intervals crossing the upper endpoint cost
$O(X/L^G+H)$. By Parseval the left side integrates $|\widehat g|^2$
times the squared normalized interval transform, which is bounded
below by $1/2$ throughout the arc since $HL^E/X^{1/3}=o(1)$.
This proves (12).

For completeness multiply $\widehat f$ by
$V_h(\theta)=\mathbb E_{a\in\mathcal P} e^{-2\pi i ha\theta}$.

1. Outside the arcs of (12), Vaughan's bound for exponential sums
   over primes gives $|V_h|\ll L^{-D-2}$ for sufficiently large
   $E$, exactly as in [the prime-shift estimate](SHORT_SHIFTS.md#41-the-prime-shifts).
   The [bound in Srivastav, Section 1](https://arxiv.org/pdf/2505.07803#page=2)
   applies to the two endpoints after approximating $h\theta$
   by Dirichlet's theorem. Parseval handles this complement.
2. On these disjoint arcs insert (12) with an arbitrarily large
   $D'$, since $|V_h|\le1$. Restrict the model to
   $|\beta|\le L^R/X$ for sufficiently large $R$ after $E$.
   The squared tail per arc is $\ll X/L^R$ by bounded variation
   of $m$. On this central part Siegel–Walfisz on the shifting
   primes gives $V_h=c_{k_0}(2)/\varphi(k_0)+O_D(L^{-D})$
   with arbitrary log saving, where $c_k$ denotes the Ramanujan
   sum. The perturbation of the phase is $O(L^R X^{-2/3})$.
3. Extend the model transforms back to the full circle. The same
   squared tail bound suffices even by the triangle inequality over
   the arcs. Fourier inversion gives
   $m(c)\sum_{k\le L^E}\mu(k)c_k(2)c_k(c)/\varphi(k)^2$.
   Its infinite series factor is $\sigma(c)$. The absolute tail
   is $\ll L^{-E/2}\prod_{\ell\mid c}(1+C/\sqrt\ell)$, by putting
   $\sqrt{k}$ into the Euler product. The product over divisors of
   $c$ has bounded mean square by expansion and frequency at most
   $1/d$ for $d\mid c$. Taking $E$ large enough proves (11).

### 3.2 Absolute error over rows

The actual $c=pq$ are distinct since $p\le q$ are primes. Thus
(11) with Cauchy–Schwarz bounds the sum over $p$ of the absolute
errors on these sets by $O_J(XL^{-J})$. In fact it permits a
different sign on every individual trial. On these products
$\sigma(c)=\mathfrak S(1+O(X^{-0.43}))$, including squares.
Replacing $\log c$ by $\log(c+h)$ costs a negligible amount.
The prime number theorem in $q$ then gives
$$
 \sum_p\left|\sum_{\substack{q\in I_p\\q\ \mathrm{prime}}}
             K(pq)-T_{PP,p}\right|\ll_J XL^{-J}.             \tag{13}
$$
This strengthens the signed mean needed for the prime partner
test. It does not impose any primality condition on $pq+h$
inside the average.

For each allowed shift the
[absolute bound on unmatched pairs](EQUAL_CONDUCTOR.md#5-one-block-with-three-specified-conductors)
is $\le4XH_0\,41^{\omega(W)}/W$ where $H_0$ is the maximum interval
length. This saves arbitrary log powers in all four conventions.
Summing row errors absolutely costs no more since rows are disjoint.
On a genuine match the coefficient is exactly $w$, as both trial
primes and the prime partner exceed the largest prime of $W$.
This observation removes the nonunit partner error present for the
other tests. Crossings of interval or sample boundaries cost at most
$O((1+X/H_0)X^{1/3})\le X^{5/6+o(1)}$. For the omitted initial
trials use the same unmatched bound and $O(X/L^F)$ genuine pairs
with bounded local entries. These savings absorb division by $w$.
Together with (13) this proves
$$
 \sum_p |D_p-E_{PP,p}|\ll_J XL^{-J}.                         \tag{14}
$$

Now $E_{PC}=E_{PR}-E_{PP}$ and $E_{CP}=E_{RP}-E_{PP}$ row by row.
Equations (7), (10) and (14) prove (4). In particular independent
margins cannot account for a leading discrepancy. No estimate here
bounds the last free entry of the table by $o(Z)$ after summation.

## 4. Where a leading discrepancy would have to occur

### 4.1 Size of a row and the edge

Put $W_p=T_{PP,p}\asymp |I_p|/L^2$. There is an absolute constant
$C$ such that
$$
 N_{PP,p}\le C W_p + O(X^{1/6}L^{O(1)}).                    \tag{15}
$$
Indeed use the upper bound in (8) on the integer row, with both
cutoffs $z=X^{1/(6k_0)}$ and a sufficiently large **fixed**
$k_0=4s_0+4$. The RR estimate in Section 2.4 applies with these
cutoffs. Mertens' product theorem gives $U(z)V(z)\ll1/L^2$.
All prime pairs survive, proving (15) even for a short final row.

On the edge,
$$
 \sum_{p>P/L^B} W_p\ll\frac X{L^2}\sum_{P/L^B<p\le P}\frac1p
       \ll_B X\frac{\log L}{L^3}.
$$
The second bound follows by dyadic subdivision and the prime
counting upper bound. Equations (14) and (15) give the same
bound for $\sum_{\rm edge}|D_p|$. Thus if $\delta L/\log L\to\infty$,
the edge costs $o(Z)$ **in the original discrepancy**. Remove
those rows before applying the CC transfer. This proves (6).
It does not estimate $A_p$ separately on the discarded rows.

### 4.2 Small sets of rows cannot carry the answer

For any selection $S$ of rows, (14) and (15) imply
$$
 \sum_{p\in S}|D_p|\le C'\sum_{p\in S}W_p+O_J(XL^{-J}).
                                                               \tag{16}
$$
In particular a set of $o(Z)$ model mass cannot carry a discrepancy
of order $Z$. There is a simultaneous version. Suppose the strip
allows (6) and along a subsequence
$|\sum_p D_p|\ge\eta Z$ for some fixed $\eta>0$. Let $\xi$ be
the sign of that sum. Then a collection of off-edge rows of total
model mass $\gg_\eta Z$ must satisfy **both**
$$
 \xi D_p\ge \tfrac14\eta W_p,\qquad
 \xi E_{CC,p}\ge \tfrac14\eta W_p.                           \tag{17}
$$
Indeed rows where $|D_p-E_{CC,p}|>\eta W_p/4$ off the edge have
$o(Z)$ model mass by (4), hence $o(Z)$ absolute contribution by
(16). Discard these and the edge. The rows with
$\xi D_p<\eta W_p/2$ can supply at most $(\eta/2+o(1))Z$ to the
signed sum. Apply (16) to the rest. This measures size using the
number of available cofactor positions, since the rows have very
different lengths.

### 4.3 A bounded number of factors at fixed strip width

Fix $\delta>0$ in the stated range and a sufficiently large integer
$s$ independent of $X$. Set $\kappa=\delta/(4s)$, $k=4s+4$, use
$v=X^{1/(6k)}$, and retain $p\le X^{1/2-\kappa}$ only. One may
take $u=X^{\kappa/(2k)}$ throughout the retained rows.
For these choices write $E_{CC,p}^{(s)}$ for the CC discrepancy
from (2). Then
$$
 \limsup_{X\to\infty}\frac1Z
 \left|\sum_p D_p-\sum_{p\le X^{1/2-\kappa}} E_{CC,p}^{(s)}\right|
 \ll \frac1s+\frac{s^3}{\delta}\exp(-2s\log s+O(s)).          \tag{18}
$$
The first sum includes all rows used in (4). The omitted rows
cost $O(\kappa X/L^2)$ by (16) and the prime harmonic sum.
On the others $pu^k\le P X^{-\kappa/2}$ so the progression errors
still save every log power. The relative error in (8) is now
fixed. By the product bounds $U(u)\ll k/(\kappa L)$ and
$V(v)\ll k/L$, the three model margins in any retained row are
bounded by $O(k^2 W_p/\kappa)$. Multiplying by the relative error,
summing, and using (10) gives (18).

The new count has at most $2k/\kappa$ prime factors of $n$ and
$6k$ of $b$, counted with multiplicity, since $n,b<X$ and all
their prime factors exceed their respective cutoffs. The original
endpoint ensures $b<X$ in both orientations. Hence for any desired
accuracy one can first choose a **finite** factor bound, take the
upper limit in $X$, and finally let $s$ grow. In particular the
mixed limit for fixed $\alpha$ is equivalent to
$$
 \lim_{s\to\infty}\limsup_{X\to\infty}
 \frac1Z\left|\sum_{p\le X^{1/2-\delta/(4s)}} E_{CC,p}^{(s)}\right|=0 .
$$
No individual finite factor count is asserted to have that limit.
The dependence on $\delta$ in (18) matters when approaching the
linear slope.

## 5. Numerical check

[The data](checks/alignment.csv) use the exact prime-square
windows, $\alpha=0.99$, and $p>43$ so each sieving prime is
below $p$. There is no lower product cutoff or edge deletion.
The fixed pairs $(u,v)$ are $(3,17),(7,17),(7,43),(13,43)$.
These are finite diagnostics of the identities and model,
outside the asymptotic cutoff prescription. The use of $S_v$
in (2) is material at these small endpoints.

Here is the CP orientation, $u=13$, $v=43$. Divide all error
columns by $\sum_p T_{PP,p}$. The first two errors are signed
sums. The last column takes the absolute value of the difference
**before** summing over rows.

| $P$ | $N_{PP}$ | $N_{CC}$ | $E_{PP}$ | $E_{CC}$ | signed CC minus PP error | sum of absolute differences |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1009 | 190 | 39 | 0.018729 | 0.014489 | -0.004240 | 0.706184 |
| 3163 | 1175 | 692 | -0.041316 | 0.037070 | 0.078386 | 0.503199 |
| 9973 | 8799 | 9033 | -0.012619 | 0.002650 | 0.015270 | 0.338514 |
| 31607 | 68322 | 113003 | -0.006346 | 0.001568 | 0.007914 | 0.224834 |
| 100003 | 547242 | 1332586 | -0.006158 | -0.000555 | 0.005603 | 0.139246 |

At $P=100003$ there are 9,578 rows in either orientation.
The PC orientation has 548,329 prime pairs and 1,333,703 pairs
of rough composites. Its signed difference of errors is $0.005657$
on the same normalized scale, with absolute row sum $0.137609$.
The small signed differences coexist with substantial variation
across rows. They neither prove (6) nor test the asymptotic
rate in (4). In particular $E_{CC}$ and $E_{PP}$ can still
have different signs at these sizes.

### Reproduction and verification

From the Lean directory with NumPy and Numba installed, run

```text
python -B checks/alignment.py
python -B -m unittest discover -s checks -p "test_*.py"
lake build
```

[The counter](checks/alignment.py) tests both integers by segmented
sieving. It computes the model on the full integer interval,
including even positions. [The tests](checks/test_alignment.py)
check individual rows by trial division with independent window
selection, compare (2) against direct outer products, enumerate
the local density over a period, and recover all ten applicable
[earlier prime counts](checks/mixed.csv) after restoring the
omitted small rows. The CSV column `side` is the orientation.
The columns PP, PC, CP and CC describe the cofactor and partner.

[MixedAlignment.lean](BitstringSieve/MixedAlignment.lean) checks
the character factorization, divisor progression, local density
identities, prime and rough composite partition, product model,
transfer to disjoint rows from a mean square, error bounds under
row signs, the mass and weighted Cauchy inequalities, the diagonal
split and bound, and a conditional limit equivalence.
The sieve and Fourier estimates and the resulting asymptotic
statements are outside Lean.

## 6. The remaining question

Equation (10) shows why improving a marginal estimate alone
cannot settle the problem. It fixes three linear combinations of
four counts. Moving the sieve cutoffs inside the proved range
only tests those same combinations. Equation (17) gives a more
selective target. A leading discrepancy would require many rows
by model mass on which the two diagonal cells deviate together.

Here is a stronger, second-moment target. Set $N_p=N_{PP,p}$,
$F_p=N_p-W_p$ and
$$
 \mathcal V=\sum_p\frac{F_p^2}{W_p},\qquad
 \mathcal D=\sum_p\frac{N_p}{W_p},\qquad
 \mathcal B=\sum_p\left(\frac{N_p(N_p-1)}{W_p}-2N_p+W_p\right).
$$
Allow every row, including the edge. Then
$$
 \mathcal V=\mathcal D+\mathcal B,\qquad
 0\le\mathcal D\ll P L^2=o(Z).
$$
Indeed $N_p\le |I_p|$ and $W_p\gg |I_p|/L^2$. The full
self-pair contribution is negligible even in the thinnest strips.
The distinct-pair term counts two ordered prime cofactors
$n_1\ne n_2$ in $I_p$ with $pn_1+h$ and $pn_2+h$ also prime.
Its subtraction uses the observed first moment.

In fact the following three stronger cancellation conditions are
equivalent throughout $L^{-A}\le\delta\le1/10$.
$$
 \sum_p |D_p|=o(Z)
 \quad\Longleftrightarrow\quad
 \mathcal V=o(Z)
 \quad\Longleftrightarrow\quad
 \limsup_{X\to\infty}\mathcal B/Z\le0.                       \tag{19}
$$
By (14) the first condition is equivalent to $\sum_p|F_p|=o(Z)$.
Weighted Cauchy gives $(\sum_p|F_p|)^2\le(\sum_p W_p)\mathcal V$.
Conversely (15) gives $|F_p|\le C'W_p+R$ with
$R\ll X^{1/6}L^{O(1)}$. If $|F_p|>2C'W_p$, then
$F_p^2/W_p\le 4R^2/W_p$. Otherwise $F_p^2/W_p\le 2C'|F_p|$.
The sum of the first bounds costs at most $X^{5/6}L^{O(1)}$
since each nonempty row has $W_p\gg L^{-2}$. This proves the
first equivalence. Nonnegativity of $\mathcal V$ and the diagonal
bound give the second.

Condition (19) implies the desired signed cancellation. The converse
for the signed sum alone is unknown. A one-sided upper bound for
the centered distinct-pair term would suffice. The marginal
estimates in Section 2 leave that correlation open.

For comparison, here are the CP values at $v=43$, divided by
$\sum W_p$ as in Section 5. The cofactor cutoff $u$ has no effect
on these three columns.

| $P$ | $\mathcal V$ | $\mathcal D$ | $\mathcal B$ |
| ---: | ---: | ---: | ---: |
| 1009 | 0.676214 | 0.810540 | -0.134326 |
| 3163 | 0.247419 | 0.341725 | -0.094306 |
| 9973 | 0.090802 | 0.133016 | -0.042214 |
| 31607 | 0.035343 | 0.048653 | -0.013310 |
| 100003 | 0.012368 | 0.017244 | -0.004877 |

The centered distinct-pair term was negative at all five endpoints
in both orientations for each of the two partner cutoffs. The runs
share trials and are not independent. In particular a negative
value of $\mathcal B$ at a finite endpoint can be as large in
magnitude as $\mathcal D$. The data give no uniform upper bound
for future endpoints.

The [shared-prime study](SHARED_PRIME.md) computes a negative
term in the local model by averaging the singular series for
$n,n+d,pn+h,p(n+d)+h$. It gives a per-row normalization and
a bound for the contribution of arbitrary sparse selections of
separations to the actual prime correlation.
