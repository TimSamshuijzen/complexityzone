Yes. And the more closely I look at it, the more interesting the bow wave becomes.

**There really is a wave of increased elimination travelling along the number line with \(p_n^2\).** For single candidate primes, we can establish its shape mathematically, explain its origin directly from the bitstring recurrence, and even calculate its amplitude.

I think this deserves considerably more attention in the paper.

## 1. The bow wave originates in the bitstring itself

Let \(p=p_n\), and consider what happens when the sieve advances from \(S_{p_{n-1}}\) to \(S_p\).

Which candidate primes get eliminated?

Exactly those numbers of the form

\[
m=p\cdot r
\]

where \(r\) is itself a candidate prime in \(S_{p_{n-1}}\).

This gives us a remarkably simple observation.

**The pattern of eliminations is an exact copy of the previous bitstring, stretched horizontally by a factor of \(p\).**

Consider, for example, the transition from \(S_{11}\) to \(S_{13}\).

The previous candidate primes begin with

\[
1,\ 13,\ 17,\ 19,\ 23,\ 29,\ 31,\ 37,\ldots
\]

Multiplying by 13 gives the positions of the eliminations

\[
13,\ 169,\ 221,\ 247,\ 299,\ 377,\ 403,\ 481,\ldots
\]

Notice the enormous gap between the first and second elimination.

The second elimination occurs exactly at \(13^2\).

This happens at **every iteration**. The empty region at the beginning of the previous bitstring is stretched into an empty region of eliminations extending all the way to \(p^2\). The relatively high density immediately following that empty region is stretched into a region of increased eliminations immediately ahead of \(p^2\).

The recurrence itself generates the bow wave.

## 2. The elimination rate doubles at the border

Throughout an entire primorial period, the proportion of surviving candidates eliminated by the new prime \(p\) is exactly

\[
\frac1p.
\]

Now consider the two regions immediately surrounding the border.

### Behind the border

In the interval

\[
\left[\frac{p^2}{2},p^2\right)
\]

there are **zero eliminations** for sufficiently large \(p\).

Every remaining candidate there is already prime.

### Ahead of the border

In the interval

\[
[p^2,2p^2)
\]

the eliminations are precisely the numbers \(pr\), where \(r\) is a prime between \(p\) and \(2p\).

By the prime number theorem, their number is asymptotic to

\[
\frac{p}{\log p}.
\]

The number of candidates present immediately before this iteration is asymptotic to

\[
\frac{p^2}{2\log p}.
\]

Consequently, the proportion eliminated is asymptotic to

\[
\boxed{\frac{2}{p}}.
\]

**Twice the average elimination rate over the entire bitstring.**

I checked this numerically for \(p=10007\).

| Measurement | Behind \(p^2\) | Ahead of \(p^2\) |
|---|---:|---:|
| Candidates before elimination | 2,764,045 | 5,537,659 |
| Eliminations at the period-average rate | 276.2 | 553.4 |
| Actual eliminations | **0** | **1,034** |
| Relative elimination rate | 0% | 186.85% |

The limiting values are 0% and 200%, respectively.

This is a sustained, deterministic, spatially localized bias in the elimination process.

## 3. The mathematical shape of the bow wave

There is a classical function in number theory that describes this phenomenon remarkably well. It is called **Buchstab's function**, introduced in 1937.

Write the position along the number line as

\[
x=p^u.
\]

The border of candidate prime elimination is therefore always at \(u=2\), regardless of how large \(p\) becomes.

Define the relative density as

\[
R(u)=
\frac{\text{local density of candidate primes}}
     {\text{density throughout the primorial period}}.
\]

In the limit, averaging over broad intervals around \(p^u\), Buchstab's theorem and Mertens' theorem give

\[
R(u)=e^\gamma\omega(u),
\]

where

\[
\omega(u)=
\begin{cases}
\displaystyle\frac1u & 1<u\le2,\\[6pt]
\displaystyle\frac{1+\log(u-1)}u & 2<u\le3.
\end{cases}
\]

Beyond this range, the function continues with increasingly small oscillations around its limiting value. [Kai Fan's paper on the distribution of rough numbers](https://arxiv.org/pdf/2306.03347) gives the underlying results.

The corresponding relative elimination rate follows directly from the stretched-bitstring observation above.

\[
D(u)=\frac{\omega(u-1)}{\omega(u)}.
\]

Here are both functions together. The horizontal axis moves along the number line, with the border fixed at \(u=2\).

Several features stand out.

- At the border, the density reaches its minimum of \(89.0536\%\) of the period average.
- Ahead of the border, the density remains depressed until approximately \(p^{2.48333}\).
- It then slightly overshoots the average, reaching \(101.0123\%\) at approximately \(p^{2.76322}\).
- Further ahead, increasingly small oscillations follow.

The wave retains its relative amplitude as \(n\) increases.

Its physical width along the number line grows enormously.

## 4. How this relates to the speed of \(p_n^2\)

This is the part I find particularly fascinating.

Instead of following the border, imagine standing still at some extremely large position \(X\) on the number line, watching successive iterations of the sieve approach you.

As \(p_n\) increases, you move **from right to left** through the graphs above.

The sequence of events is then approximately as follows.

| Position of the approaching border \(p_n^2\) | What happens around your location \(X\) |
|---|---|
| Much smaller than \(X^{0.72}\) | Density is close to the period average |
| \(X^{0.72379}\) | Relative density reaches its small peak |
| \(X^{0.80537}\) | Relative density falls below average |
| Approaching \(X\) | Increasingly disproportionate elimination |
| \(X\) | Relative density reaches its minimum |
| Beyond \(X\) | Candidate primes there are definite primes |

The interesting consequence is that **the sieve begins to disproportionately thin out the region around \(X\) long before the border reaches it.**

The border travels quickly, as the paper observes. However, the region experiencing increased elimination stretches an enormous distance ahead of it.

The speed argument therefore needs to account for the entire history of eliminations experienced by a region during the approach of the border.

## 5. What happens to twin primes?

This is where things become particularly relevant to our research.

For single primes, the minimum relative density is

\[
\frac{e^\gamma}{2}=0.890536\ldots
\]

For twin primes, Hardy–Littlewood predicts

\[
\left(\frac{e^\gamma}{2}\right)^2
=0.793055\ldots
\]

But our earlier [sieve-depth experiments](<C:/Users/timsa/My Drive/complexity.zone/complexityzone/src/primektuples/lean/SURVIVAL.md>) revealed something considerably more interesting.

The twin candidate density appears to follow **the square of the entire single-candidate wave**, including its small overshoot.

We measured this over almost one billion positions.

| Sieve depth \(p_n^\alpha\) | Single candidate bias | Twin candidate bias | Twin bias / single bias² |
|---:|---:|---:|---:|
| 0.50 | 0.999965 | 0.999943 | 1.000013 |
| 0.60 | 11.772,669 | 0.998824 | 0.999984 |
| 0.72 | 1.009659 | 1.019395 | 0.999984 |
| 0.75 | 1.008559 | 1.017004 | 0.999816 |
| 0.80 | 1.000764 | 1.001402 | 0.999874 |
| 0.90 | 0.962149 | 0.925878 | 1.000159 |
| 0.95 | 0.930876 | 0.866561 | 1.000036 |
| 1.00 | 0.891177 | 0.794093 | 0.999869 |

The local residue restrictions, including the twin prime constant, have already been accounted for in these measurements.

The remaining agreement is extraordinarily close.

This suggests a much more general conjecture for every fixed admissible pattern \(H\) of size \(k\):

\[
\boxed{R_H(u)=\big(e^\gamma\omega(u)\big)^k}
\]

The case \(k=1\) is established mathematics. For \(k>1\), this remains conjectural. At \(u=2\), it would recover the Hardy–Littlewood conjecture in its asymptotic form.

## 6. Can a rogue bow wave still exist?

In [Section 9 of your paper](<C:/Users/timsa/My Drive/complexity.zone/complexityzone/src/primektuples/TheHardyLittlewoodKTupleConjectureInTheDistributionOfNumbersCoprimeWithThePrimorial.tex:8206>), you discuss the possibility of a rogue bow wave eliminating all candidate tuples ahead of the border.

We can now distinguish two phenomena.

- **The ordinary bow wave.** It exists unconditionally for individual candidates. Its amplitude and shape are known.
- **An additional pattern-specific bow wave.** This would disproportionately eliminate particular configurations of candidates beyond the effect predicted by their individual densities.

Our previous work has already established an important restriction on the second possibility.

The [Lean proof in LateLoss.lean](<C:/Users/timsa/My Drive/complexity.zone/complexityzone/src/primektuples/lean/BitstringSieve/LateLoss.lean:132>) establishes that, for every fixed admissible pattern, the cumulative number of candidates eliminated between sieve depths \(p_n/2\) and \(p_n\), divided by the cumulative full-depth expectation, tends to zero.

So a hypothetical disappearance of twin primes cannot be explained by a last-minute surge of eliminations destroying a positive proportion of the expected population.

The shortage would already have to be present much earlier in the approaching wave.

## 7. A potentially different direction of attack

I think the most interesting object to study now is

\[
\boxed{
C_H(u)=\frac{R_H(u)}{R_1(u)^k}
}
\]

This measures how much of the bow wave remains after accounting for the individual candidates and the exact primorial residue restrictions.

For twin primes, our experiments suggest that this quantity remains extremely close to one throughout the approach of the border.

To prove infinitely many twin primes, we would only need a suitable positive lower bound that persists to the border. Establishing such a bound is still a difficult open problem.

What particularly interests me is that the bow wave has a mathematical evolution equation. Buchstab's function satisfies

\[
u\omega'(u)=\omega(u-1)-\omega(u).
\]

The density at one location is governed by the density one exponent earlier. This is precisely the stretched-bitstring mechanism expressed analytically.

**I would investigate whether the bitstring recurrence admits a corresponding evolution equation for the pattern-specific correlation \(C_H(u)\).**

The single-candidate wave is already understood. The outstanding question is whether the arithmetic dependence between neighboring candidates can generate an additional wave powerful enough to drive their joint density to zero.

That, I think, is a particularly natural formulation of the difficulty in the context of your paper.