# Möbius Inversion of a Square Wave

`index.html` is a self-contained page with no dependencies. It animates four stacks of wheels that show the Fourier
series of a square wave and the Möbius inversion of that series. This file describes what the page shows, and then
gives one way to read it: as a sieve on overtones.

![The bottom-right panel: a circle made with square wheels](img/mobiusinversion.png)

## What the page shows

Each panel has the same 250 wheels. Wheel n turns n times for each turn of wheel 1, and n has the odd values 1, 3, 5,
... 499. Each wheel sits on the tip of the wheel before it. The tip of the last wheel draws the trail.

|                     | Plain                             | Multiplied by μ(n)                  |
| ------------------- | --------------------------------- | ----------------------------------- |
| **Circular wheels** | Top left: the trail is a square   | Top right: an intermediate step     |
| **Square wheels**   | Bottom left: an intermediate step | Bottom right: the trail is a circle |

- The pointer of a circular wheel moves round a circle. On each axis, that movement is a sine wave.
- The pointer of a square wheel jumps between the four corners of a square. On each axis, that movement is a square
  wave.

The two framed panels are these two identities, shown here for the vertical axis. Both sums are over odd n.

```text
Fourier series:     (π/4)·sq(t) = Σ sin(nt)/n
Möbius inversion:        sin(t) = (π/4)·Σ μ(n)·sq(nt)/n
```

- `sq(t)` is the square wave: +1 where sin(t) is positive, and -1 where sin(t) is negative.
- `μ(n)` is the Möbius function. It is +1 if n is a product of an even number of different primes (this includes
  n = 1), -1 if n is a product of an odd number of different primes, and 0 if the square of a prime divides n.

The sizes in the page follow from the identities. With R = 90 pixels, circular wheel n has radius R/n, and square
wheel n has half-side (π/4)·R/n. The two panels on the right multiply each size by μ(n).

The two recipes are the same: the same frequencies and the same 1/n sizes. To go from "a square made with circular
wheels" to "a circle made with square wheels", change the shape of the wheels and multiply each wheel by μ(n).

## A sieve on overtones

Call the circular wheel that turns N times for each turn of wheel 1 "overtone N". Overtone 1 is the fundamental. It is
the circle that the bottom-right panel must make.

### A square wheel is a set of multiples

A square wheel is not one overtone. It is a set of overtones: all the odd multiples of its own frequency.

Square wheel k, with its size of 1/k, is made of circular wheels at k, 3k, 5k, 7k, ... with sizes 1/k, 1/(3k), 1/(5k),
1/(7k), ... Thus it contains each odd multiple N of k with size 1/N. That is the same size that overtone N has in
every other square wheel, because 1/k · 1/m = 1/(km).

So when you add or subtract square wheel k, you add or remove one full copy of each multiple of k. This is the
operation of the sieve of Eratosthenes: strike out the multiples.

### Run the sieve

Put the wheels in one at a time, and count the copies of each overtone that are present.

| Wheel added | 1   | 3   | 5   | 7   | 9   | 15  | 21  |
| ----------- | --- | --- | --- | --- | --- | --- | --- |
| + at 1      | 1   | 1   | 1   | 1   | 1   | 1   | 1   |
| - at 3      | 1   | 0   | 1   | 1   | 0   | 0   | 0   |
| - at 5      | 1   | 0   | 0   | 1   | 0   | -1  | 0   |
| - at 7      | 1   | 0   | 0   | 0   | 0   | -1  | -1  |
| + at 15     | 1   | 0   | 0   | 0   | 0   | 0   | -1  |
| + at 21     | 1   | 0   | 0   | 0   | 0   | 0   | 0   |

The wheels at 11, 13, 17 and 19 are not in the table, because they do not change these columns.

1. Square wheel 1 gives the fundamental and one copy of each odd overtone: 3, 5, 7, 9, ...
2. A negative wheel at 3 removes 3, 9, 15, 21, ...
3. A negative wheel at 5 removes 5, 15, 25, ... Overtone 15 is now removed two times, so its count is -1.
4. A negative wheel at 7 removes 7, 21, 35, ... Overtone 21 is now removed two times.
5. A positive wheel at 15 adds one copy of overtone 15, so its count is 0 again. A positive wheel at 21 does the same
   for overtone 21.

Overtone 9 needs no wheel, because the wheel at 3 removed it already.

The sign of each wheel is not a choice. Overtone N has its final count when wheel N goes in, and no later wheel
changes it, because a later wheel has a higher frequency and changes only its own multiples. Thus wheel N must cancel
the copies that the wheels at the smaller divisors of N left behind:

```text
μ(N) = -(sum of μ(d) for each divisor d of N that is smaller than N)
```

This rule, with μ(1) = 1, is a definition of the Möbius function. For N = 9 the divisors 1 and 3 leave 1 - 1 = 0, so
there is no wheel. For N = 15 the divisors 1, 3 and 5 leave 1 - 1 - 1 = -1, so the wheel is +1.

### One prime at a time

You can also do the sieve one prime at a time. To sieve by the prime p, subtract a copy that is p times as fast and
1/p of the size.

| Sieved by  | Overtones that stay                |
| ---------- | ---------------------------------- |
| nothing    | 1, 3, 5, 7, 9, 11, 13, 15, ...     |
| 3          | 1, 5, 7, 11, 13, 17, 19, 23, ...   |
| 3 and 5    | 1, 7, 11, 13, 17, 19, 23, 29, ...  |
| 3, 5 and 7 | 1, 11, 13, 17, 19, 23, 29, 31, ... |

The lowest overtone that stays is always the next prime. Each step moves the first impurity to a higher prime.

When you multiply these steps out, you get one wheel for each product of different primes. Its sign is + for an even
number of primes and - for an odd number. That is μ(n) again.

- The steps together are the Euler product for 1/ζ(s): the product of (1 - p^-s) is the sum of μ(n)/n^s.
- The Fourier series of the square wave is the Euler product for ζ(s). Each odd overtone occurs one time only,
  because each number is a product of primes in one way only.

In the page, both products have no factor for the prime 2.

### Differences from the sieve of Eratosthenes

- This sieve does not stop. It sieves by each odd prime, so the only number that stays is 1, the fundamental. It is
  the only overtone with no prime factor. The sieve of Eratosthenes stops at the square root of the limit, and the
  primes stay.
- The prime 2 is not used. A square wave has no even overtones, because its second half-period is the negative of its
  first half-period. The shape of the wave has sieved by 2 already.

### What you see in the page

- **Missing wheels.** 204 of the 250 wheels in the bottom-right panel are present. The other 46 wheels (9, 25, 27, 45,
  49, 63, 75, ...) have a size of zero. For a large number of wheels, the fraction that is present goes to 8/π²,
  which is approximately 81%.
- **The cut-off is exact.** With wheels up to 499, the overtones 3 to 499 are removed exactly, not approximately. All
  that stays is at 501 and above. For example, there is -1 copy of overtone 501 = 3 · 167 (the wheels at 3 and 167
  each removed it, and there is no wheel at 501 to correct the count) and +1 copy of overtone 503 (a prime, with no
  wheel to remove it).
- **Dots, not a line.** A sum of a limited number of square wheels has a tip that only jumps. Thus the trail of the
  bottom-right panel is a set of dots near the circle, and the page draws the trails of the square wheels as dots.
- **The horizontal axis.** On the horizontal axis, the wheels have an alternating sign: + for n = 1, 5, 9, ... and -
  for n = 3, 7, 11, ... The sign of a product is the product of the signs, so a square wheel still contains each
  multiple with its usual size and sign. The count of copies is the same as on the vertical axis.
- **More wheels.** In `index.html`, change `if (false)` to `if (true)` to use the table of μ(1) to μ(10000). This
  gives 5000 wheels, and the page becomes very slow.

### Why the circle closes

Immediately after the start, all the square wheels point in the same vertical direction. The height of the tip is
then (π/4)·R multiplied by the sum of μ(n)/n for the odd n. The circle starts on the horizontal axis, so this sum
must go to 0 when the number of wheels increases.

That is not a simple fact. The statement that the sum of μ(n)/n is 0 (for all n, or for the odd n only) is equivalent
to the prime number theorem. For the 250 wheels of the page, the sum is 0.0006.

The same inversion for the sawtooth wave is a result of Davenport from 1937. The sawtooth wave has all the overtones,
not only the odd ones, so that sieve also uses the prime 2:

```text
Σ μ(n)·{nx}/n = -(1/π)·sin(2πx)        where {x} = x - ⌊x⌋ - 1/2
```

## Reference

H. Davenport, "On some infinite series involving arithmetical functions", The Quarterly Journal of Mathematics 8
(1937). [doi:10.1093/qmath/os-8.1.8](https://doi.org/10.1093/qmath/os-8.1.8)
