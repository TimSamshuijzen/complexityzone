# Möbius Inversion of a Square Wave

`index.html` is a self-contained page with no dependencies. It animates four stacks of wheels that show the Fourier
series of a square wave and the Möbius inversion of that series. This file describes what the page shows, and then
gives one way to read it: as a sieve on overtones.

`sieve-overtones.html` is a second self-contained page. It shows that sieve one step at a time, for the wheels up to
105. `sieve-overtones-sawtooth.html` does the same for the sawtooth wave, for the wheels up to 50.
`index-sawtooth.html` is the page with the wheels for the sawtooth wave.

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

`sieve-overtones.html` shows the steps below as a table, with a column for each overtone and a row for each wheel. It
has two orders for the wheels: "wheel by wheel" is the section "Run the sieve", and "prime by prime" is the section
"One prime at a time". It also shows the height and the path of the tip after each step.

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

`sieve-overtones-sawtooth.html` shows this sieve with sawtooth wheels. It uses the same series in another scale:
sin(t) = (π/2)·Σ μ(n)·saw(nt)/n, where saw(t) goes down from +1 to -1 in each turn. Two things are different from the
square wheels:

- **The prime 2 is the first step.** The wheels at 1 and 2 together contain only the odd overtones, so their sum is a
  square wave. The sieve with the square wheels continues from there.
- **The tip slides between its jumps.** Each sawtooth wheel has the same slope between its jumps: down for a + wheel
  and up for a - wheel. Thus the slope of the sum is proportional to the sum of the signs of the wheels. For the
  wheels 1 to n, that sum is the Mertens function M(n). When it is 0, the tip only jumps, as with the square wheels.

## The wheels for the sawtooth wave

`index-sawtooth.html` is the sawtooth version of `index.html`: "construct a sawtooth with circular wheels" and
"construct a circle with sawtooth wheels". It uses the harmonics 1 to 500.

- **The horizontal position is the vertical position of a quarter of a turn later.** A cosine is a sine of a quarter of
  a turn later, so this rule gives a circle for one harmonic. `index.html` obeys the same rule: it is the cause of the
  alternating directions of its wheels.
- **An odd harmonic is one circular wheel, and an even harmonic is two.** With that rule, an even harmonic moves along
  a diagonal line. That movement is the sum of two wheels of the same size that turn in opposite directions.
- **A sawtooth wheel is the outline of two triangles.** The tip slides along the sloped sides and jumps along the
  other sides. The shape depends on the harmonic modulo 4. For the harmonics 4, 8, 12, ... it is one diagonal line.
- **The bottom-left stack is large.** Without μ, the sawtooth wheels can all point in the same direction. The tip then
  goes to approximately 10 times the radius of the first circular wheel, and that distance increases with the
  logarithm of the number of harmonics. Thus the page draws each stack only in its own quarter of the canvas.

### The top-right stack passes the origin

In `index-sawtooth.html`, the tip of the top-right stack (the circular wheels multiplied by μ) passes the origin one
time in each turn, at seven eighths of the turn (the angle 7π/4). With all the harmonics, the tip is then exactly on
the origin. With the 500 harmonics of the page, its distance to the origin is 0.0002 times the radius of the first
wheel.

The tip is at (Y(θ + π/2), Y(θ)), where Y is the height of the tip:

```text
Y(θ) = Σ μ(n)·sin(nθ)/n
```

At θ = 7π/4 the two coordinates are Y(π/4) and -Y(π/4). Thus the tip passes the origin because Y(π/4) = 0. These are
the steps to that result:

1. Each even wheel is an odd wheel with two times the speed, half of the size and the opposite sign, because
   μ(2m) = -μ(m) for an odd m. Thus Y(θ) = Y_odd(θ) - ½·Y_odd(2θ), where Y_odd is the same sum for the odd n only.
   Y_odd is the height of the tip of the top-right stack of `index.html`.
2. For the odd n = 1, 3, 5, 7, ... the values of sin(nπ/2) are the signs +, -, +, -, ... and the values of sin(nπ/4)
   are √½ multiplied by the signs +, +, -, -, ...
3. Without μ, the two sums are the square wave on its flat part, so they are equal:
   Σ sin(nπ/2)/n = Σ sin(nπ/4)/n = π/4, for the odd n.
4. The two patterns of signs are completely multiplicative: the sign of a product is the product of the signs. For
   such a pattern, the sum with μ is 1 divided by the sum without μ. This is the same inversion that the pages show.
5. For the first pattern, the sum without μ is π/4. Thus Y_odd(π/2) = 1/(π/4) = 4/π.
6. For the second pattern, the sum without μ is (π/4)/√½, and the sum with μ is √½/(π/4). Thus
   Y_odd(π/4) = √½·√½/(π/4) = 2/π. The factor √½ occurs two times and gives ½, which is also the size of the wheel
   at 2.
7. Then Y(π/4) = Y_odd(π/4) - ½·Y_odd(π/2) = 2/π - ½·4/π = 0.

The cause is the prime 2. `index.html` has no wheel at 2 that can cancel the odd wheels. With 500 harmonics, the tip of
its top-right stack stays at a distance of 0.63 times the radius of the first wheel, or more, from the origin.

At each eighth of a turn, the tip is on a grid with a spacing of 4/π times the radius of the first wheel (89 pixels in
the page). This table gives the positions as multiples of that spacing, with x to the right and y up. With 500
harmonics, the positions are within approximately 1.5% of these values.

| Angle | 0      | π/4    | π/2    | 3π/4    | π       | 5π/4    | 3π/2    | 7π/4   |
| ----- | ------ | ------ | ------ | ------- | ------- | ------- | ------- | ------ |
| Tip   | (1, 0) | (1, 0) | (0, 1) | (-1, 1) | (-1, 0) | (0, -1) | (0, -1) | (0, 0) |

### Other variations that pass the origin

The sawtooth wave is one case of a rule. In a variation, each wheel n has a sign c(n): +, - or 0 (no wheel). The sign
of a product must be the product of the signs. The tip of the top-right stack is then at (Y(θ + π/2), Y(θ)), with

```text
Y(θ) = Σ μ(n)·c(n)·sin(nθ)/n
```

The tip passes the origin when Y has two zeros that are a quarter of a turn apart. Y(-θ) = -Y(θ), so that occurs when
Y is 0 at 45°, at 135° or at 90°.

| Y is 0 at | The tip passes the origin at  |
| --------- | ----------------------------- |
| 45°       | 7/8 of a turn                 |
| 135°      | 3/8 of a turn                 |
| 90°       | 0, 1/4, 1/2 and 3/4 of a turn |

Let W be the plain wave of the odd wheels only, W(θ) = Σ c(n)·sin(nθ)/n for the odd n. Let s be the sign of the wheel
at 2, with s = 0 if there are no even wheels. The steps of the section before this one then give:

```text
Y(45°)  = ½·[1/W(45°) - s/W(90°)]
Y(135°) = ½·[1/W(45°) + s/W(90°)]
Y(90°)  = 1/W(90°)
```

Thus there are three ways to pass the origin:

- **W has the same height at 45° and at 90°, and there is a wheel at 2.** The tip passes one time in each turn: at 7/8
  of a turn if the wheel at 2 has the sign +, and at 3/8 of a turn if it has the sign -. For the sawtooth wave, W is
  the square wave. The square wave is flat, so the two heights are equal.
- **W is infinite at 90°.** The tip passes four times in each turn, at 0, 1/4, 1/2 and 3/4 of a turn.
- **W is infinite at 45°, and there are no even wheels.** The tip passes four times in each turn, at 1/8, 3/8, 5/8 and
  7/8 of a turn.

This table gives the result for some variations.

| Variation                                                                    | Does the tip pass the origin?   |
| ---------------------------------------------------------------------------- | ------------------------------- |
| All the wheels (the sawtooth wave)                                           | Yes, at 7/8 of a turn           |
| No multiples of primes that are 1 or 7 modulo 8 (7, 17, 23, 31, 41, 47, ...) | Yes, at 7/8 of a turn           |
| No multiples of a prime that is 3 or 5 modulo 8 (3, 5, 11, 13, 19, 29, ...)  | No                              |
| No even wheels (the square wave of `index.html`)                             | No                              |
| Odd wheels only, with the signs +, -, +, -, ...                              | Yes, at 0, 1/4, 1/2 and 3/4     |
| Odd wheels only, with the signs +, +, -, -, ...                              | Yes, at 1/8, 3/8, 5/8 and 7/8   |
| All the wheels, with the sizes 1/n^1.5, 1/n² or 1/n³                         | No                              |

- **Primes that are 1 or 7 modulo 8.** Without the multiples of p, the wave W is the square wave minus a square wave
  that is p times as fast and has 1/p of the size. Its height at 45° has the factor 1 - (the sign of sin(p·45°))/p,
  and its height at 90° has the factor 1 - (the sign of sin(p·90°))/p. The two signs are equal when p is 1 or 7
  modulo 8. Then the heights stay equal, for each set of such primes. A set that contains primes that are 3 or 5
  modulo 8 passes the origin only if their factors cancel exactly. No set of up to four such primes below 400 does.
- **The signs +, -, +, -, ...** W(90°) is the sum of 1/n for the odd n, which is infinite. Thus Y(90°), the sum of
  μ(n)/n for the odd n, is 0. That is the sum of the section "Why the circle closes".
- **The signs +, +, -, -, ...** The same sum occurs at 45°.
- **Not a closed shape.** For these two patterns of signs, the plain wave is not limited in size, so the top-left stack
  does not make a shape of a limited size.
- **Other sizes.** The flat top of the square wave is a property of the sizes 1/n. With all the wheels and the sizes
  1/n^1.5, 1/n² and 1/n³, the lowest distances of the tip to the origin are 0.34, 0.55 and 0.79 times the radius of
  the first wheel.
- **Some other patterns of signs.** The Kronecker symbol (D/n) gives a pattern of signs for each discriminant D. Some
  of these pass the origin one time in each turn: (33/n) and (57/n) at 7/8 of a turn, (17/n) without the multiples of
  3 at 7/8 of a turn, and (5/n) without the multiples of 3 and (13/n) without the multiples of 5 at 3/8 of a turn. For
  these, the equal heights are a relation between class numbers, for example h(-264) = 2·h(-132) for D = 33.

Some variations are not on the origin at 7/8 of a turn, but their tip comes near the origin at an angle close to it.
Without the multiples of 13, the tip comes to approximately 0.02 times the radius of the first wheel from the origin
(1.4 pixels in the page). Without the multiples of 29 that distance is 0.007, and without the multiples of 11 and 13
it is approximately 0.002.

The height of the tip of the top-right stack of `index.html` is 0 at 1/16, 7/16, 9/16 and 15/16 of a turn. These
zeros are an eighth or three eighths of a turn apart, not a quarter. Thus that tip passes the horizontal axis there,
at 2√2/π (0.90) times the radius of the first wheel from the origin, and it does not pass the origin.

These results are from two calculations. The first gives the exact value of Y at an angle that is a fraction of a
turn, from Dirichlet L-functions. The second is a numeric scan of a full turn with 32768 harmonics. The scan agrees
with the rule for the 232 sets of up to three primes below 32: 205 sets agree directly, and for the other 27 sets the
tip comes near the origin but the exact value at 7/8 of a turn is not 0. The patterns (D/n) were calculated exactly at
45°, 90° and 135° for each fundamental discriminant D up to 120 in absolute value. The scan cannot show the
difference between a tip that comes very near the origin and a tip that passes it at an angle that is not a simple
fraction of a turn. Thus such passes are possible, but none is known.

## Reference

H. Davenport, "On some infinite series involving arithmetical functions", The Quarterly Journal of Mathematics 8
(1937). [doi:10.1093/qmath/os-8.1.8](https://doi.org/10.1093/qmath/os-8.1.8)
