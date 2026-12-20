// The fronts of the theorem map: how the studies of ../lean group into lines of attack, what
// each front does, the landmark results and the open statements of BitstringSieve/Main.lean.
// tools/build-theorem-map.mjs imports this file.
//
// To regroup the studies, edit FRONTS: a front names its studies by note (`notes`) and may name
// modules directly (`modules`). A module that no front names joins the front of its study note;
// a study that no front names joins the front of the first grouped study it links to, else
// "New studies". A module without a study inherits the front of the module it builds on.
// Captions and blurbs must say no more than the Lean statements prove.

import { execFileSync } from "node:child_process";
import { readFileSync, readdirSync } from "node:fs";
import { dirname, join, posix } from "node:path";
import { fileURLToPath } from "node:url";

// ----------------------------------------------------------------------------------------------
// Curation
// ----------------------------------------------------------------------------------------------
export const REGIONS = [
  { id: "paper", name: "The paper" },
  { id: "depth", name: "Sieve depth" },
  { id: "descent", name: "The mixed-pair descent" },
  { id: "parity", name: "Parity and Möbius" },
  { id: "transfer", name: "The transfer" },
  { id: "chen", name: "Chen's theorem" },
  { id: "gaps", name: "Bounded gaps" },
  { id: "new", name: "Not yet grouped" },
];
export const FRONTS = [
  {
    id: "paper", region: "paper", name: "The paper, §2–§9", short: "The paper", color: "#f2c45a",
    blurb: "The bitstring sieve of the paper, implemented literally: the recurrence that generates the primes, candidate counts by the Chinese remainder theorem, densities and the singular series, the bitmatrix and its row balance, Legendre's sieve for tuples. The last step of the paper is stated as a hypothesis, not proved.",
    notes: [],
    modules: ["Basic", "Sieve", "Counting", "Density", "SieveBound", "Border", "Bitmatrix", "RowBalance", "Legendre", "Tests", "SingularSeries", "Main"].map((s) => "BitstringSieve." + s),
  },
  {
    id: "survival", region: "depth", name: "Survival through sieve depths", short: "Survival", color: "#f5a25d",
    blurb: "Replays the sieve on each window between prime squares. Stopping at p_n/d instead of p_n loses a vanishing share of the cumulative expectation, for every admissible pattern.",
    notes: ["SURVIVAL"],
  },
  {
    id: "quadratic", region: "depth", name: "Double composites", short: "Double composites", color: "#e9774f",
    blurb: "Sieves the two members of a twin candidate separately. The doubly composite count costs O((1−α+1/log p_N)²), given an estimate for integer points in residue classes.",
    notes: ["QUADRATIC"],
    modules: ["BitstringSieve.ProductSieve", "BitstringSieve.FactorBands", "BitstringSieve.Grid", "BitstringSieve.MovingPairs"],
  },
  {
    id: "mixed", region: "descent", name: "Mixed pairs and divisor sums", short: "Mixed pairs", color: "#5fd6c3",
    blurb: "Splits the loss into composite–prime and prime–composite starts. An unconditional linear bound holds; the slope at gap two becomes a signed divisor sum, and then the determinant equation rs − pq = ±h.",
    notes: ["MIXED", "CANCELLATION", "COMPLEMENT", "TWO_BLOCK", "DETERMINANT"],
    modules: ["BitstringSieve.Mixed", "BitstringSieve.MixedBands", "BitstringSieve.MixedLinear", "BitstringSieve.MixedDivisors", "BitstringSieve.MixedLoss", "BitstringSieve.MixedKernel"],
  },
  {
    id: "characters", region: "descent", name: "Shifts, conductors and characters", short: "Characters", color: "#4fc0e8",
    blurb: "Follows the covariance of residue classes as a primorial modulus grows: accumulated increments, equal conductors, Jacobi phases, shared primes and the 18 character twists modulo 1080.",
    notes: ["SHORT_SHIFTS", "ACCUMULATION", "EQUAL_CONDUCTOR", "JACOBI_PHASES", "ALIGNMENT", "SHARED_PRIME", "PRIME_STEPS", "FIXED_POWER", "BINARY_TERNARY", "SINGLE_TWIST"],
  },
  {
    id: "kloosterman", region: "descent", name: "Exponent ranges via Kloosterman sums", short: "Kloosterman", color: "#5c9df5",
    blurb: "Power savings for the signed divisor sums on short determinant lines: steps up to X^(1+θ) for θ < 1/38, then wider ranges from moments of Kloosterman sums. The analytic estimates are argued in the notes; Lean checks the divisor weights, finite algebra and exponents. Longer steps still need cancellation.",
    notes: ["SHORT_LINES", "DISTINGUISHED_PRIMES", "LIFT_VARIANCE", "LOCAL_DENSITIES", "SELECTED_FREQUENCIES", "KLOOSTERMAN_BOXES", "PRIME_SQUARES", "COLUMN_RATIOS", "DISTINCT_RECTANGLES", "RECIPROCAL_SECTIONS"],
  },
  {
    id: "geometry", region: "descent", name: "Finite-field geometry at gap two", short: "Finite-field geometry", color: "#8a86f6",
    blurb: "At the fixed gap two the signed mean is written through the cohomology of a quartic K3 surface. Monodromy, Kloosterman matrices and rectangle overlaps remove large parts of it; cancellation over all regular levels stays open. The geometric arguments are in the notes, Lean checks finite identities and inequalities.",
    notes: ["GAP_AVERAGES", "QUARTIC_FIBRES", "LEVEL_TRANSLATES", "QUARTIC_MONODROMY", "RECTANGLE_OVERLAPS", "PRODUCT_MATRICES", "SCALAR_RATIOS", "GAP_CHARACTER_MOMENT", "FIXED_TRIANGLES", "SHARED_CELLS", "LARGE_DETERMINANTS"],
  },
  {
    id: "directions", region: "descent", name: "Ratios, heights and directions", short: "Ratios and directions", color: "#b27cf0",
    blurb: "Even character ratios, two cubic lines, rational heights, Möbius-weighted squares, prime-order cosets and direction cycles in the finite-field sample.",
    notes: ["CONSTANT_DIRECTION", "EVEN_RATIOS", "DENOMINATOR_TWISTS", "CUBIC_LINES", "COMMON_HEIGHTS", "MOBIUS_SQUARES", "PHASE_ZERO", "PRIME_COSETS", "PARTIAL_TRIPLES", "DIRECTION_CYCLES", "DIRECTION_LAGS", "LARGE_HEIGHT"],
  },
  {
    id: "anchors", region: "descent", name: "Anchors, rows and orbits", short: "Anchors and orbits", color: "#de72d6",
    blurb: "Large anchors, private rows and high moments of Gram entries. The residual comparison lives on primitive points of the Eisenstein cubic lattice.",
    notes: ["ANCHOR_TAILS", "CROSSING_CELLS", "PRIVATE_ROW", "ROW_ENERGY_TAIL", "TWO_ROOT_TAIL", "ALIGNED_EDGES", "ANCHOR_PIN", "SLOPE_SQUARES", "CUBIC_ROTATIONS", "NUMERATOR_SUMS", "FOURFOLD_RELATIONS", "ORBIT_NORMS"],
  },
  {
    id: "parity", region: "parity", name: "Signed composite weights", short: "Signed composites", color: "#93d96b",
    blurb: "Back to the twin-prime asymptotic directly: replace the prime count by signed sums over composites. Lean proves the equivalence with Hardy–Littlewood given moment estimates. The signed asymptotic itself stays open: numbers with an even number of prime factors are the standard examples behind Selberg's parity problem.",
    notes: ["EVEN_PAIRS", "THREE_OR_MORE", "HYBRID_SIGNS", "COMPOSITE_TUPLES", "BAND_COUNTS", "PATTERN_MASKS", "ROUGH_BLOCKS"],
  },
  {
    id: "mobius", region: "parity", name: "Möbius divisors near √X", short: "Möbius divisors", color: "#4fc98d",
    blurb: "A cancellation problem with no prime indicator: four large factors with ce − ad = 2 and signs μ(d)μ(e). The notes give cancellation when the Möbius arguments stay below about X^0.53–X^0.655, using Deshouillers–Iwaniec and a November 2026 preprint by Pascadi; these analytic arguments are outside Lean, which checks the finite sieve bounds and exponents. Lean now states the remaining estimate as the project's single designated fixed-gap hypothesis, SignedDivisorEstimate, and proves that it implies infinitely many twins; the hypothesis also carries the error on the complementary divisor ranges, whose evaluation is argued on paper.",
    notes: ["PROPER_PRODUCTS", "CENTRAL_DIVISORS", "ROUGH_INVERSE", "SPLIT_DIVISORS", "CENTERED_DIVISORS", "QUARTER_FACTORS", "DOMINANT_DIVISOR", "TWO_COMPOSITE_DIVISORS", "INTEGER_MARKS"],
  },
  {
    id: "signs", region: "parity", name: "Factor counts and sign masses", short: "Sign masses", color: "#c6dc55",
    blurb: "The positive and negative masses of an integer comparison, sorted by the number of prime factors of each member. Each mass is large; the net count still needs prime-pair precision.",
    notes: ["THREE_PRIME_REGION", "FIVE_PRIMES", "ORDERED_CORRECTION", "GROUPED_FACTORS", "DIVISOR_OBSTRUCTION", "SHIFTED_OBSTRUCTION", "POSITIVE_PAIRS", "PROFILE_BIAS", "TWO_LARGE_COUNTS", "LOW_POSITIVE", "ROUGH_SIGNS"],
  },
  {
    id: "overtones", region: "parity", name: "Divisor overtones", short: "Overtones", color: "#b5f2c9",
    blurb: "A weight built from the divisor functions: on squarefree fifth-root survivors, 18 − 9τ + 2τ₃ is 6 on primes, 0 on products of two or three primes and 36 on four. Lean proves that if a divisor-weighted test holds at unbounded sieve depths, there are infinitely many prime pairs at the gap. On paper, with published distribution results, the studies bring the cost of the test at gap two down from 3.504 to 2.453 · 𝔖X/log²X (2.409 for the signed cost). A second route compares ordered trial primes on neighbouring members: Lean proves its finite lower bounds for prime pairs, which at 10⁹ certify up to 3,246,338 eligible pairs, and on paper two corrections get unconditional positive lower bounds at gap two, one of them only at the lower cutoff X^(3/20). On both routes the sign at unbounded cutoffs, which infinitely many twins would need, remains open.",
    notes: ["SWITCHED_SEMIPRIMES", "ABSENT_DIVISORS", "WIDE_DIVISORS", "HIT_SPLITS", "ORDERED_TRIALS", "COMPANION_COUNTS", "EMPTY_GROUPS", "ADJACENT_RECOVERY", "COFACTOR_SIEVE", "PARITY_SIEVE"],
  },
  {
    id: "shifttwo", region: "parity", name: "Band primes and the test at shift two", short: "Shift two", color: "#6ee0d0",
    blurb: "Takes the open estimate of the signed parity sieve into the band of primes between X^0.1929 and X^0.2. Bounds on the band primes bring the normalized bound from 2,410,000 down to 570, far above the 0.40 needed; no-hit and single-hit counts reduce the target to a signed bound of .094 at shift two. Gauss sums, Kloosterman indices and, in a note outside the Lean project, Dirichlet GRH each remove a part of that sum, but the .094 bound remains open. Factoring the two empty positions of simultaneous changes separates the primes from a comparison set that gets every neighboring pattern right: on average over shifts, a shortage of twins would force an excess of marked changes. Excluding that excess comes down to a signed Möbius tail on two composite neighbors, now bounded by 1.21851 against the 0.5705 needed. Tests on short factorizations would also suffice; their counts are positive in an exhaustive check through one billion, for a positive fraction of other even gaps and on scales tied to hypothetical exceptional zeros, but not proved positive at gap two, where phase estimates near the square root leave a signed sum open. The analytic estimates are argued in the notes; Lean checks the finite comparisons, identities and exponents.",
    notes: ["BAND_CORRELATION", "FACTOR_CONTRAST", "NO_BAND_HIT", "SINGLE_HIT", "FORCED_PRIME", "GAUSS_PAIR", "JOINT_SPECTRUM", "RELATIVE_PHASE", "CROSS_MODULI", "PRINCIPAL_MULTIPLES", "THREE_PAIRINGS", "ANCHORED_COMPLETIONS", "SHORT_DETERMINANTS", "CONGRUENCE_ERRORS", "THREE_PRIME_INDICES", "JOINT_FACTORS", "DUAL_WINDOWS", "CONDUCTOR_BANDS", "PHASE_PAIRING", "DIRICHLET_BOUNDS", "NEIGHBOR_CORRELATIONS", "ROUGH_CHANGES", "JOINT_COUNTS", "MOBIUS_TAIL", "ACTIVE_PAIRS", "ADAPTIVE_BUDGET", "OVERLAPPING_PRODUCTS", "SAME_PARITY", "ODD_NEIGHBORS", "ODD_PHASES"],
  },
  {
    id: "flow", region: "parity", name: "Correlation flow and least factors", short: "Correlation flow", color: "#3ff0b4",
    blurb: "Follows the twin correlation through the bitstring sieve prime by prime: the starts lost at each prime are shorter intervals of the old bitstring, translated and multiplied by the inverse of that prime. Averaging over all multipliers gives a reference term of about 0.965 on the Hardy–Littlewood scale. Keeping the actual inverses through the sixth root and summing at the largest preceding prime bound the limsup of the projected signed excess for twins by 0.355101. What is left moves to the least prime factors of both neighbors at distance two, then to semiprime and three-prime neighbors beyond the fifth root; each step narrows a signed remainder, but each sufficient test remains open. Comparing terms with three and four prime factors gives sharp slopes 2/3 and 3/4 for their two local weights and bounds the upper error of grouping the closest pair of factors by 0.003491 + o(1); the grouped sum and the terms with five or more factors still need a joint estimate. Keeping the common long divisor fixed and admitting specified composite quotients bounds the combined error of the two cofactors by 0.000000054 + o(1); splitting those quotients at their least prime factor bounds the signed excess of that comparison below by −0.63614 − o(1), and the stronger estimate needed remains open. Refinements that use only least-factor bands or member counts are now paused, pending information on the parity of the unmarked factors at the actual shift. The analytic estimates are argued in the notes; Lean checks the finite steps.",
    notes: ["CORRELATION_FLOW", "INVERSE_PROJECTION", "LARGEST_PRIME", "SIMULTANEOUS_FACTORS", "FIFTH_ROOT", "SEMIPRIME_PAIRING", "COFACTOR_OVERLAP", "PRIME_TRIPLE", "LARGE_DIVISOR", "BALANCED_TRANSFER", "SHORT_PAIRS", "LONG_COFACTOR", "LEAST_QUOTIENT"],
  },
  {
    id: "averages", region: "transfer", name: "Averages, windows and Mertens", short: "Averages and windows", color: "#ff6f8e",
    blurb: "From the multiset grid: Hardy–Littlewood for every singleton, the conjecture on average over primorial shifts, Mertens' product theorem, and the exact equivalence of Hardy–Littlewood with the paper's Hypothesis at c = (e^γ/2)^k. The shift average needs a cutoff d(x) that grows slowly enough; the transfer proves that such a cutoff exists without naming one. A second proof, compiled in the Chen package on Lean 4.32.2 from the same definitions, uses the Bombieri–Vinogradov theorem of the Chen formalization to show that d(x) = ⌊(log log x)^(1/3)⌋ is slow enough, for every fixed nonempty pattern and every anchor. The average keeps one offset fixed and moves each of the others by multiples of the primorial of d(x), so it does not control a fixed pattern such as gap two.",
    notes: ["transfer/README", "transfer/WINDOWS", "transfer/SLOW_CUTOFF"],
  },
  {
    id: "lower", region: "transfer", name: "Lower bounds and exceptional primes", short: "Lower bounds", color: "#ff9671",
    blurb: "Unconditional lower bounds at small cutoffs: every admissible pair keeps at least 12% of the prediction at the fifth root of x. Near √x the obstacle is primes that remove unusually many survivors.",
    notes: ["transfer/LOWER", "transfer/THRESHOLDS"],
  },
  {
    id: "weighted", region: "transfer", name: "Weighted transfer and models", short: "Weighted transfer", color: "#f59ad0",
    blurb: "A lower bound weighted by the surviving population, with an explicit tolerance for pairs, and a real-valued model on the same primes whose extinction is decided by a series test.",
    notes: ["transfer/WEIGHTED"],
  },
  {
    id: "partners", region: "transfer", name: "Deleted and surviving partners", short: "Partners", color: "#ff5a5f",
    blurb: "Counts the partners of a deleted start that share the deleting prime or survive it, bounds the exceptional residue classes, and extends the positive survivor fraction for pairs through x^(41/200).",
    notes: ["transfer/COLLISIONS", "transfer/PARTNERS"],
  },
  {
    id: "intersections", region: "transfer", name: "Intersections and gains", short: "Intersections", color: "#ffc48a",
    blurb: "Residue concentration, single, double and triple intersections, conditional bounds per pair of primes, and adaptive gains from prime products: at the cutoff x^(2/25) the gain is at least R/1400 for every admissible pair.",
    notes: ["transfer/CONCENTRATION", "transfer/CONDITIONING", "transfer/GAINS"],
  },
  {
    id: "signedtail", region: "transfer", name: "Signed tail, reflection and sharing", short: "Tail and reflection", color: "#ffe680",
    blurb: "The signed test at the fifth root. Products pq > x^(9/10) cost at most 0.0264R; for twins, reflecting the mixed intersections lowers that ceiling to 0.0264R − M/12, and the six-hit analysis to 0.0264R − (2M − N₆)/12. A weighted least-factor recurrence bounds N₆ and the shared credit for every x ≥ 243. The signed estimate for the short sum is still open.",
    notes: ["transfer/SIGNED", "transfer/REFLECTION", "transfer/SHARING", "transfer/MARGINALS"],
  },
  {
    id: "pairs", region: "transfer", name: "Almost-prime pairs, tuples and short averages", short: "Almost primes", color: "#ff4fa3",
    blurb: "Unconditional theorems in Lean for every admissible pair and every fixed admissible pattern. For pairs, the fifth-root lower bound gives arbitrarily large starts at which both members have at most four prime factors, counting multiplicity. Richert weights at the eighth root improve this to squarefree products of at most three primes, for at least 1% of the expected number of survivors. For a pattern of k offsets, the same weights give arbitrarily large starts at which the product of all members is squarefree, no member has a prime factor below a prescribed bound, and each member has at most ⌊(9k + 7)/4⌋ prime factors; the direct sieve alone gives 6k + 1. The shifted form of Chen's theorem gives stronger factor counts for pairs and has its own region; neither note claims a new record. For actual primes, a triangular mean of prime-pair counts over positive even gaps below H = o(x) has lower limit at least 1 − a, in units of x/log²x, when log x/H → a. For all large x and every positive even gap h at once, at most 17·𝔖({0, h})·x/log²x starts p ≤ x have p and p + h prime. With H = ⌈2 log x⌉ and K = (17·𝔖({0, 2}))²e², so 256K ≈ 953,000, it follows for all large x that at least H/(256K) distinct even gaps below H each have at least x/(2 log²x) such starts, and that at least H/(256K) of them each occur at least x/(4 log²x) times as the difference of two consecutive primes up to x. These gaps may change with x; no fixed gap is shown to recur.",
    // transfer/ALMOST_TUPLES joins through its link to PAIR_RESULTS. Listing it here would make it
    // the primary note of ChenPairs.Anchored and FactorMoment, which it links to, and move them here.
    notes: ["transfer/PAIR_RESULTS", "transfer/GAPS"],
  },
  {
    id: "meansquare", region: "transfer", name: "Hardy–Littlewood for almost all gaps", short: "Almost all gaps", color: "#ffc9d6",
    blurb: "Unconditional theorems for actual prime pairs, in a library of the Chen package on Lean 4.32.2. Write P(h) for the number of primes p ≤ x with p + h prime. For every fixed A and every length H with x/(log x)^A ≤ H ≤ x, the mean over the gaps 1 ≤ h ≤ H of (P(h)·log²x/x − 𝔖({0, h}))² tends to 0. On the even gaps up to H the mean square of the relative error is at most C·(log log x/log x)², with one constant C for every A and H, and a bound of the same form holds over any selection of at least x/(log x)^A even gaps up to x. For every fixed B, all but a share (log x)^(−B) of the even gaps up to H have relative error below (96 + 7/𝔖({0, 2}))·log log x/log x. The proof combines the Bombieri–Vinogradov theorem of the Chen formalization with a ported Vaughan estimate for the exponential sum over primes, and it relies on averaging over h. A single gap may be exceptional at every x, so no fixed gap gets an asymptotic, gap two included. The next front takes the range of H lower.",
    notes: ["chen/MEAN_SQUARE", "chen/SHORT_WINDOWS"],
  },
  {
    id: "shortgaps", region: "transfer", name: "Shorter gap averages and frequency bands", short: "Shorter gap averages", color: "#d6336c",
    blurb: "Takes the averages of the previous front to shorter ranges of gaps, in the same library. A band is a sum of J neighbouring Fourier coefficients of the centered prime error, with J = 1 + ⌊(2x + 1)/(16H)⌋ for the gaps up to H. For all large x and every width J ≥ 1, the total power of the bands is at most an absolute constant times M²x²J with M = 2x + 1, and the imaginary parts save a further power of log x. So one estimate on the real parts, RealBandBound, gives the mean-square bound at every length H ≤ x. It is proved for every H ≥ H₀(x), an endpoint defined by a finite Fourier test of the prime weight alone, and H₀(x)·(log x)^A/x → 0 for every fixed A. Hence for all H₀(x) ≤ H ≤ x the mean over the gaps h ≤ H of (P(h)·log²x/x − 𝔖({0, h}))² tends to 0, and on the even gaps the relative mean square is at most C·(log log x/log x)². A second unconditional cutoff is the larger of 16·log³²(2x)·(2x)^(2/3) and a log-power multiple of the root-mean-square error of prime sums in progressions with moduli up to log³²(2x). No power saving is proved in this library: nothing here puts H₀(x) below x^(1−δ). One conditional theorem names what is missing. A variance estimate for primes in progressions over intervals of length ⌊(2x)^(2/3)⌋, with moduli up to log³²(2x), would give the band estimate for every H ≥ 16·log³²(2x)·(2x)^(2/3), which includes every H ≥ x^(3/4) for large x. That estimate stays a hypothesis here. A second conditional theorem reduces it to a bound of square-root size: if the von Mangoldt sum up to t over each reduced residue class mod q is within C·√t·log²(2qt) of t/φ(q), then the variance estimate holds at the length ⌊N^(2/3)⌋ for all large N. The next front takes that bound from the Riemann hypothesis for Dirichlet L-functions. All of this averages over the gap, so no fixed gap is settled.",
    notes: ["chen/PRIME_BANDS", "chen/ADAPTIVE_WINDOWS", "chen/POWER_WINDOWS"],
    // The summary table of MEAN_SQUARE links these too, and that note ranks first.
    // POWER_WINDOWS no longer links PowerWindows, so the module named after it is listed as well.
    modules: ["Adaptive", "SignedBands", "RealBands", "RmsRange", "RmsComparison", "Selberg", "PowerWindows"].map((s) => "MeanSquare." + s),
  },
  {
    id: "powerrange", region: "transfer", name: "A square-root range, from the zeros of Dirichlet L-functions", short: "Square-root range", color: "#e8590c",
    blurb: "A separate package on Lean 4.33.1 that takes the gap averages of the two previous fronts down to about the square root of x. It rests on the Riemann hypothesis for Dirichlet L-functions, stated here as OnLine: for every Dirichlet character χ, every zero of L(s, χ) with 0 < Re s < 1 has Re s = 1/2. This project proves implications from OnLine, and it does not prove OnLine. Given OnLine, a ported estimate bounds the error of the von Mangoldt sum over each reduced residue class by C·√t·log²(2qt). The package calls this bound RootBound, and the two transfer theorems take it as their only hypothesis. The first transfer uses the variance estimate that the previous front derives from RootBound. It gives the band estimate for every H ≥ 16·log³²(2x)·(2x)^(2/3), which includes every H ≥ x^(3/4). The second transfer goes further, by a large sieve over each band of frequencies inside Vaughan's identity. Four of its steps are finite statements that need no hypothesis. The first is a direct count of the multipliers close to a point of the circle. The second is a bound for Vaughan's Type II coefficient: its squares up to K sum to at most 16·K·(1 + log K) for every cutoff. The third is an exact identity for the cutoff on the von Mangoldt factor in Vaughan's identity. When that cutoff moves from W up to U, the initial segment and the linear Type I sum change by exactly a Type II sum whose multiplier runs only over W < m ≤ U. The fourth is a large sieve bound that keeps together the phases of all the frequencies that belong to one multiplier. For one multiplier the bound does not grow with the number of frequencies. For a block of multipliers it holds with the exact cutoff k ≤ N/m of Vaughan's identity and with arbitrary complex weights. From RootBound, there is a constant c ≥ 64 such that for all large x the band estimate holds for every H ≥ √(2x)·(c·log(2x))^18. The statement gives no value for c. A second statement has no unknown constant: for all large x the band estimate holds for every H ≥ √(2x)·log¹⁸(2x)·log log(2x). Each fixed ε > 0 is covered too: for all large x the band estimate holds for every H ≥ x^(1/2+ε). For every H from either threshold up to x, the mean over the gaps 1 ≤ h ≤ H of (P(h)·log²x/x − 𝔖({0, h}))² tends to 0, where P(h) counts the primes p ≤ x with p + h prime. In the same range, the mean square of the relative error over the even gaps up to H is at most C·(log log x/log x)². The root file then supplies the hypothesis. It applies the implication from OnLine to LFunction_eq_zero_re, a theorem of the outside package luizfneves404/grh-port that states OnLine. That package is a port to Lean 4.33.1 of the Lean proof of the Riemann hypothesis and of its form for Dirichlet L-functions that Levent Alpöge released with Claude in November 2026. So the final theorems power_range, block_range and iterated_range have no hypothesis in Lean, and their proofs depend on that outside proof, which is not part of this project and is not drawn on this map. The progression estimate is a port of one file of CGandGameEngineLearner/goldbach-proofs and is not drawn either. All of this averages over the gap, so no fixed gap is settled: the exceptional gaps can include 2.",
    // ROOT_BANDS comes first, so the modules of the second transfer take it as their study.
    notes: ["power/ROOT_BANDS", "power/README", "power/SOURCES"],
    // POWER_WINDOWS links the root file too, and that note ranks first.
    modules: ["PowerRange"],
  },
  {
    id: "chen", region: "chen", name: "Shifted Chen for every admissible pair", short: "Shifted Chen", color: "#c9a7ff",
    blurb: "A separate package on Lean 4.32.2 imports a formalization of Chen's theorem and translates it to every admissible pair H = {a, b}. Such a pair is admissible exactly when b − a is even, and the project's singular series equals Chen's constant: 𝔖(H) = 2C_(b−a). For each c < 0.335 there are eventually at least c·𝔖(H)·x/log²x starts at which the smaller member is prime and the larger is prime or a product of two distinct primes, so such starts occur infinitely often. Inside a longer pattern the same conditions can hold at a prescribed admissible pair while each further offset h gives n + h with at most 16 log log n prime factors at start n; a bound that depends only on the number of offsets, together with a prescribed prime, remains open. The count splits exactly into prime pairs and prime–semiprime pairs. All of its guaranteed mass may lie in the second part, so it does not prove infinitely many twins.",
    notes: ["chen/README"],
  },
  {
    id: "chensieve", region: "chen", name: "Marks and switches in Chen's sieve", short: "Chen's sieve", color: "#d9c2ff",
    blurb: "Unconditional results inside Chen's sieve, for pairs {0, h}. The regular survivors are split exactly by their marks, the prime divisors of the upper member between x^(1/10) and x^(1/3), and by a test for a larger prime factor q with q² ≤ p + h. Two identities hold at every scale; with the proved estimates they raise the coefficient of the shifted count to 0.3353, plus half the semiprimes with one mark and half a nonnegative correction. Prime pairs and semiprimes with both factors above x^(1/3) still get the same full weight: together they are exactly the unmarked survivors with no switched witness. If prime pairs were finite, progressions to the larger moduli would eventually cover the unmarked survivors exactly. A positive lower bound for the prime pairs remains open.",
    notes: ["chen/MARKS"],
  },
  {
    id: "chencover", region: "chen", name: "Coverage by the larger prime divisors at gap two", short: "Coverage", color: "#e8b8ff",
    blurb: "Unconditional results at gap two. Among the unmarked survivors, those with a composite neighbour fall into disjoint progressions, one for each prime x^(1/3) < q ≤ √x, and then p + 2 = qr with a prime r > q. Sieving the prime quotient r instead of p bounds every progression with one uniform estimate, so the moduli q above x^a(x) contribute o(x/log²x) whenever a(x) → 1/2. For all large x, at least 0.003·C₂x/log²x primes p with n = p + 2 ≤ x have n prime or n = qr with primes q < r and n^(1/10) < q ≤ n^(49/100), so such p occur beyond every bound. These bounds still allow every such n to be composite. Lean proves that the progressions eventually cover all unmarked survivors exactly if and only if there are finitely many twin primes; proving strict inequality for arbitrarily large cutoffs remains open.",
    notes: ["chen/COVERAGE"],
  },
  {
    id: "gaps", region: "gaps", name: "Two primes in every admissible 50-tuple", short: "50-tuples", color: "#a8e6ff",
    blurb: "A separate package on Lean 4.33.1 imports PrimeGapsLib, a Lean proof of the 50-tuple theorem of Polymath8b that uses a Bombieri–Vinogradov theorem also proved in Lean, and applies it to the project's own definitions. Every admissible pattern with at least 50 offsets has arbitrarily large translates in which at least two members are prime. One fixed pair {a, b} of the pattern is then prime together infinitely often, and it satisfies the paper's WindowSupply. Applied to the multiples of a reference 50-tuple of diameter 246, this gives for every D ≥ 1 a difference among 2D, 4D, …, 246D that occurs between primes infinitely often, with other primes possibly in between. So some difference d ≤ 246 recurs, and the recurring differences have lower density at least 1/30258. The theorem does not say which pair, so twins and every fixed pattern remain open.",
    notes: ["gaps/README"],
  },
  {
    // A study that none of the fronts above names, and that links to none of their studies.
    id: "new", region: "new", name: "New studies", short: "New studies", color: "#e9eef7",
    blurb: "Studies written after the fronts of this page were grouped, which do not link to a grouped study. They are placed by their imports.",
    notes: [],
  },
];
// Results worth a name on the map. Each one is a theorem of the snapshot.
export const LANDMARKS = [
  ["BitstringSieve.Sieve", "sieve_correct", "The recurrence of eq. (1) generates the primes"],
  ["BitstringSieve.Counting", "candidateCount_primorial", "∏(p − ν_p(H)) candidate tuples per period (eq. (4), corrected)"],
  ["BitstringSieve.SingularSeries", "singularSeries_pos", "The singular series exists and is positive"],
  ["BitstringSieve.Legendre", "longWindow_ratio_tendsto", "Long windows are statistically representative"],
  ["BitstringSieve.Tests", "intervalCount_before_next_prime", "The stretch before p_{n+1} is always empty"],
  ["BitstringSieve.Main", "windowSupply_iff", "Window supply ⇔ infinitely many prime tuples"],
  ["BitstringSieve.LateLoss", "lateRatio_tendsto_zero", "The last primes of the sieve lose a vanishing share"],
  ["BitstringSieve.EvenPairs", "twin_iff", "Twin asymptotic ⇔ a signed even-factor sum, given moments"],
  ["TupleTransfer.Reduction", "hardyLittlewood_singleton", "Hardy–Littlewood for every singleton {a}"],
  ["TupleTransfer.ShiftLimits", "averaged_hardyLittlewood", "Hardy–Littlewood on average over primorial shifts"],
  ["ExplicitCutoff.Calibration", "averaged", "The same average at the explicit cutoff d(x) = ⌊(log log x)^(1/3)⌋"],
  ["TupleTransfer.Product", "product_limit", "Mertens' product theorem"],
  ["TupleTransfer.WindowLaw", "hardyLittlewood_iff_averageWindowRatio", "Hardy–Littlewood ⇔ the Hypothesis at c = (e^γ/2)^k"],
  ["TupleTransfer.Grid", "twins_iff_grid", "Twin asymptotic ⇔ the grid's diagonal zero fraction"],
  ["BitstringSieve.OvertoneLedger", "supply", "A divisor-weighted test at unbounded depths ⇒ infinitely many prime pairs"],
  ["TupleTransfer.PairLower", "pair_fifth", "≥ 12% of the prediction survives at x^(1/5)"],
  ["TupleTransfer.PowerGain", "power_gain", "Conditioning on two primes gains ≥ R/1400 for pairs"],
  ["TupleTransfer.SignedTail", "tail_90", "Signed tail above x^(9/10): at most 2.64% of the survivors"],
  ["ChenPairs.Results", "infinitelyMany", "Every admissible pair: a prime beside a prime or a product of two distinct primes, infinitely often"],
  ["ChenPairs.Anchored", "with_pair", "A Chen pair inside any longer pattern, the other members with ≤ 16 log log n prime factors"],
  ["ChenPairs.Weighted", "starts_lower", "Pairs {0, h}: at least 0.3353·𝔖·x/log²x starts with a prime beside a prime or two distinct primes"],
  ["ChenPairs.Coverage", "eventual_cover_iff", "Gap two: the progressions eventually cover the unmarked survivors ⇔ finitely many twins"],
  ["TupleGaps.Results", "some_pair", "Every admissible pattern of ≥ 50 offsets: some fixed pair is prime together infinitely often"],
  ["TupleGaps.Results", "some_gap", "Some difference d ≤ 246 occurs between primes infinitely often"],
  ["TupleTransfer.RichertPairs", "infinitelyMany_three_factors", "Every admissible pair: infinitely often two squarefree products of ≤ 3 primes"],
  ["TupleTransfer.RichertTuples", "infinitelyMany", "Every admissible k-tuple: infinitely often all members squarefree with ≤ ⌊(9k + 7)/4⌋ prime factors"],
  ["TupleTransfer.ShortGaps", "lower", "Prime pairs averaged over short even gaps: lower limit ≥ 1 − a"],
  ["TupleTransfer.GapUpper", "uniform_upper", "Every positive even gap h at once: at most 17·𝔖({0, h})·x/log²x prime pairs, for all large x"],
  ["TupleTransfer.ManyGaps", "many_two_log", "A positive proportion of the even gaps below ⌈2 log x⌉ each have ≥ x/(2 log²x) prime pairs"],
  ["TupleTransfer.ConsecutiveGaps", "many_next_two_log", "A positive proportion of the even gaps below ⌈2 log x⌉ each occur ≥ x/(4 log²x) times between consecutive primes"],
  ["MeanSquare.Lengths", "mean_square_power", "Prime pairs: Hardy–Littlewood in mean square over the gaps h ≤ H, for x/(log x)^A ≤ H ≤ x"],
  ["MeanSquare.Exceptions", "window_exceptions", "All but a (log x)^(−B) share of the even gaps h ≤ H: relative error O(log log x/log x)"],
  ["MeanSquare.Adaptive", "mean_square_adaptive", "Hardy–Littlewood in mean square over the gaps h ≤ H, for every H from the endpoint H₀(x) to x"],
  ["MeanSquare.Adaptive", "shortStart_limit", "The endpoint falls below x/(log x)^A for every fixed A: H₀(x)·(log x)^A/x → 0"],
  ["MeanSquare.Selberg", "real_band_of_selberg", "A variance estimate for primes in short intervals ⇒ the band estimate for every H ≥ 16·log³²(2x)·(2x)^(2/3)"],
  ["MeanSquare.EndpointCancellation", "selberg_of_root", "A square-root error bound for primes in progressions ⇒ the variance estimate at the length ⌊N^(2/3)⌋"],
  ["PowerRange.Transfer", "conclusions_of_online", "The Riemann hypothesis for Dirichlet L-functions ⇒ Hardy–Littlewood in mean square for 16·log³²(2x)·(2x)^(2/3) ≤ H ≤ x"],
  ["PowerRange", "power_range", "The same with no hypothesis in Lean: the statement on the zeros is a theorem of the imported grh-port"],
  ["PowerRange.Complement", "moment", "Vaughan's Type II coefficient: its squares up to K sum to at most 16·K·(1 + log K), for every cutoff V ≥ 1"],
  ["PowerRange.BandSwitch", "transfer", "Moving the cutoff on Λ in Vaughan's identity from W to U changes the initial segment and the linear Type I sum by exactly a Type II sum over W < m ≤ U"],
  ["PowerRange.PhaseEndpoints", "sharp", "Phases kept together: over a block of multipliers m with the exact cutoff k ≤ N/m and any complex weights w, the dual sum is at most 10⁶·(N/Z)·Σ|w|²"],
  ["PowerRange.RootTransfer", "block_conclusions", "A square-root error bound for primes in progressions ⇒ Hardy–Littlewood in mean square for √(2x)·(c·log(2x))^18 ≤ H ≤ x, for some constant c ≥ 64"],
  ["PowerRange", "iterated_range", "The square-root range with no hypothesis in Lean, for √(2x)·log¹⁸(2x)·log log(2x) ≤ H ≤ x: the error bound comes from power_range, so from the imported grh-port"],
  ["TupleTransfer.SignedDivisors", "twins", "The designated fixed-gap hypothesis ⇒ infinitely many twins"],
];
// The open statements of BitstringSieve/Main.lean, from strong to weak (README, "The hypothesis").
export const LADDER = [
  ["StatisticallyRepresentative", "In each window [p_n², p_{n+1}²): actual / expected → 1", "false", "false on average", "For k = 1 the limit is e^γ/2. This is what the paper said until December 2026."],
  ["WindowRatio", "In each window: actual / expected → c", "open", "⇒ Brocard", "For k = 1 it implies Brocard's conjecture for all large n, an open problem."],
  ["AverageWindowRatio", "Summed over the first N windows: actual / expected → c", "equiv", "⇔ Hardy–Littlewood", "The Hypothesis of the paper, eq. (16). Proved for singletons at e^γ/2; equivalent to Hardy–Littlewood at (e^γ/2)^k."],
  ["WindowLowerBound", "Infinitely many windows hold ≥ c · A_{k,p_n} candidate tuples", "open", "open", "Open for k ≥ 2."],
  ["WindowSupply", "Infinitely many windows hold a candidate tuple", "equiv", "⇔ next line", "Equivalent to infinitely many prime tuples (windowSupply_iff)."],
  ["InfinitelyManyPrimeTuples", "Infinitely many prime tuples with pattern H", "open", "open", "For {0, 2} this is the twin prime conjecture. Most sufficient criteria in the transfer conclude this. The 50-tuple package proves it for some pair inside every admissible pattern with at least 50 offsets, without naming the pair."],
  ["HardyLittlewood", "π_H(x) ~ 𝔖(H) · x / (log x)^k", "proved", "k = 1 proved", "Proved for singletons in the transfer. Open for every fixed admissible pattern with k ≥ 2. For pairs {0, h} it is proved in mean square over the gaps h, which leaves every fixed gap open."],
];

// ----------------------------------------------------------------------------------------------
// Facts: the modules (imports, header comment, the notes it cites, git dates) and the notes.
// ----------------------------------------------------------------------------------------------
const here = dirname(fileURLToPath(import.meta.url));
const ROOT = join(here, "..", "lean");
const read = (p) => readFileSync(p, "utf8").replace(/\r\n/g, "\n");
const git = (...args) => {
  try {
    return execFileSync("git", args, { cwd: ROOT, encoding: "utf8", maxBuffer: 64 << 20 });
  } catch {
    return "";
  }
};
const NOTE_REF = /([A-Z][A-Z0-9_]+)\.md/g;

export function snapshot() {
  // ------------------------------------------------------------------ git dates
  // Paths are relative to ROOT (forward slashes).
  const added = {};
  {
    let date = null;
    const log = git("log", "--reverse", "--name-status", "--relative", "--format=@@%aI", "--", ".");
    for (const line of log.split("\n")) {
      if (line.startsWith("@@")) {
        date = line.slice(2);
        continue;
      }
      if (!line.trim()) continue;
      const parts = line.split("\t");
      const path = parts[parts.length - 1];
      if (/^[ARC]/.test(parts[0]) && !(path in added)) added[path] = date;
    }
  }
  // --short (unlike --porcelain) gives paths relative to the current folder.
  const status = git("-c", "status.relativePaths=true", "-c", "core.quotePath=false", "status", "--short", "--untracked-files=all", "--", ".")
    .split("\n")
    .filter(Boolean)
    .map((l) => [l.slice(0, 2), l.slice(3).replace(/^"|"$/g, "")]);
  const untracked = new Set(status.filter(([s]) => s === "??").map(([, p]) => p));
  const dirty = new Set(status.filter(([s]) => s !== "??").map(([, p]) => p));
  const head = git("log", "-1", "--format=%h %aI", "--", ".").trim().split(" ");

  const modules = [];
  // The third entry marks a library whose root file is a module of the map too (id = the library).
  for (const [pkg, base, root] of [
    ["BitstringSieve", ""],
    ["TupleTransfer", "transfer"],
    ["ChenPairs", "chen"],
    ["ExplicitCutoff", "chen"],
    ["MeanSquare", "chen"],
    ["TupleGaps", "gaps"],
    ["PowerRange", "power", true],
    ["AP", "power"],
  ]) {
    const files = readdirSync(join(ROOT, base, pkg))
      .filter((f) => f.endsWith(".lean"))
      .sort()
      .map((f) => [pkg + "." + f.slice(0, -5), posix.join(base, pkg, f)]);
    if (root) files.push([pkg, posix.join(base, pkg + ".lean")]);
    for (const [id, rel] of files) {
      // A port of one file of goldbach-proofs; the map does not draw it.
      if (id === "AP.Progression") continue;
      const src = read(join(ROOT, rel));
      const header = (src.match(/\/-!([\s\S]*?)-\//) || [, ""])[1].trim();
      modules.push({
        id,
        pkg,
        imports: [...src.matchAll(/^import\s+(\S+)/gm)].map((m) => m[1]),
        header,
        notes: [...new Set([...header.matchAll(NOTE_REF)].map((m) => posix.join(base, m[1])))],
        added: added[rel] || null,
        state: untracked.has(rel) ? "new" : dirty.has(rel) ? "changed" : "",
      });
    }
  }

  const notes = [];
  for (const base of ["", "transfer", "chen", "gaps", "power"]) {
    for (const f of readdirSync(join(ROOT, base))
      .filter((f) => f.endsWith(".md"))
      .sort()) {
      const rel = posix.join(base, f);
      const src = read(join(ROOT, rel));
      const title = src.match(/^#\s+(.*)$/m);
      const links = new Set();
      for (const m of src.matchAll(/\]\(([^)#\s]*\.md)(?:#[^)\s]*)?\)/g)) {
        const t = posix.normalize(posix.join(base, m[1]));
        if (!t.startsWith("..")) links.add(t.slice(0, -3));
      }
      const lean = new Set();
      for (const m of src.matchAll(/(BitstringSieve|TupleTransfer|ChenPairs|ExplicitCutoff|MeanSquare|TupleGaps|PowerRange|AP)\/([A-Za-z0-9]+)\.lean/g)) lean.add(m[1] + "." + m[2]);
      // A link to the root file of the power-range library.
      if (/[(/]PowerRange\.lean/.test(src)) lean.add("PowerRange");
      notes.push({ id: rel.slice(0, -3), title: title ? title[1].trim() : f, links: [...links], lean: [...lean] });
    }
  }

  return { commit: head[0] || null, commitDate: head[1] || null, modules, notes };
}

// ----------------------------------------------------------------------------------------------
// The front of every module, from the facts of snapshot() and the curation above.
// ----------------------------------------------------------------------------------------------
export function assignFronts(D) {
  const frontById = new Map(FRONTS.map((f) => [f.id, f]));
  const noteById = new Map((D.notes || []).map((n) => [n.id, n]));
  const NOTE_ORDER = FRONTS.flatMap((f) => f.notes);
  const noteRank = (id) => {
    const i = NOTE_ORDER.indexOf(id);
    return i < 0 ? 1e6 : i;
  };
  const frontOfNote = new Map();
  FRONTS.forEach((f) => f.notes.forEach((n) => frontOfNote.set(n, f)));
  const frontOfModule = new Map();
  FRONTS.forEach((f) => (f.modules || []).forEach((m) => frontOfModule.set(m, f)));

  const snake = (s) => s.replace(/([a-z0-9])([A-Z])/g, "$1_$2").toUpperCase();
  const shortOf = (id) => id.slice(id.indexOf(".") + 1);
  const time = (iso) => (iso ? Date.parse(iso) : Infinity);

  // Modules. The audit file imports everything and proves nothing new; it is left out.
  const nodes = [];
  const byId = new Map();
  (D.modules || [])
    .filter((m) => m.id !== "BitstringSieve.Audit")
    .forEach((m) => {
      const n = { kind: "module", id: m.id, m, short: shortOf(m.id), pkg: m.pkg };
      nodes.push(n);
      byId.set(n.id, n);
    });
  nodes.forEach((n) => {
    n.imports = n.m.imports.filter((i) => byId.has(i)).map((i) => byId.get(i));
    n.ext = n.m.imports.filter((i) => i.startsWith("Multisets."));
    n.importers = [];
  });
  nodes.forEach((n) => n.imports.forEach((p) => p.importers.push(n)));

  // Longest import path from a module without imports.
  const order = [];
  {
    const seen = new Set();
    const visit = (n) => {
      if (seen.has(n)) return;
      seen.add(n);
      n.imports.forEach(visit);
      n.depth = n.imports.length ? 1 + Math.max(...n.imports.map((p) => p.depth)) : 0;
      order.push(n);
    };
    nodes.forEach(visit);
  }
  // The step a module builds on most directly: its deepest import.
  nodes.forEach((n) => {
    n.pred = n.imports.slice().sort((a, b) => b.depth - a.depth || time(b.m.added) - time(a.m.added))[0] || null;
  });

  // Notes that link to each module.
  const linkers = new Map();
  (D.notes || []).forEach((note) => {
    if (note.id === "README") return;
    note.lean.forEach((id) => {
      if (!linkers.has(id)) linkers.set(id, []);
      linkers.get(id).push(note.id);
    });
  });
  // Primary note of each module: the note named like it, else the note its header cites,
  // else the earliest study that links to it.
  nodes.forEach((n) => {
    const base = n.pkg === "TupleTransfer" ? "transfer/" : ["ChenPairs", "ExplicitCutoff", "MeanSquare"].includes(n.pkg) ? "chen/" : n.pkg === "TupleGaps" ? "gaps/" : ["PowerRange", "AP"].includes(n.pkg) ? "power/" : "";
    const header = n.m.notes.filter((x) => noteById.has(x));
    const cands = [...new Set([...header, ...(linkers.get(n.id) || [])])];
    const named = base + snake(n.short.replace(/^Mixed(?=[A-Z])/, ""));
    const sorted = cands.slice().sort((a, b) => noteRank(a) - noteRank(b));
    const id = cands.includes(named) ? named : header[0] || sorted[0] || null;
    // A front can claim a study before its note is written: by the module named after it,
    // or by a header that already cites it.
    n.claim = frontOfNote.get(named) || n.m.notes.map((x) => frontOfNote.get(x)).find(Boolean) || null;
    // A module that a front names in `modules` keeps a study only from that front's own notes:
    // one that links to it, or the note named like it.
    const pin = frontOfModule.get(n.id);
    const own = pin ? [id, ...header, ...sorted, named].find((c) => c && noteById.has(c) && frontOfNote.get(c) === pin) || null : id;
    n.note = own ? noteById.get(own) : null;
  });
  // A study that no front names joins the front of the first grouped study it links to.
  const frontOfAnyNote = (id) => {
    if (frontOfNote.has(id)) return frontOfNote.get(id);
    const note = noteById.get(id);
    const via = note && note.links.find((l) => frontOfNote.has(l));
    return via ? frontOfNote.get(via) : frontById.get("new");
  };
  // Front: named explicitly, else by note, else inherited along the import chain of the same package.
  // `guessed` marks a front that comes only from the package default.
  const localImport = (n) => n.imports.filter((p) => p.pkg === n.pkg).sort((a, b) => b.depth - a.depth)[0];
  order.forEach((n) => {
    const local = localImport(n);
    const known = frontOfModule.get(n.id) || (n.note && frontOfAnyNote(n.note.id)) || n.claim;
    n.front = known || (local && local.front) || frontById.get(n.pkg === "TupleTransfer" ? "averages" : "paper");
    n.guessed = !known && (local ? local.guessed : true);
  });
  // A helper without a study (often written just before the study's note) joins the front of
  // the modules that use it, when they all agree; then its own guessed imports follow it.
  order.slice().reverse().forEach((n) => {
    if (!n.guessed) return;
    const users = [...new Set(n.importers.filter((c) => c.pkg === n.pkg && !c.guessed).map((c) => c.front))];
    if (users.length === 1) {
      n.front = users[0];
      n.guessed = false;
    }
  });
  order.forEach((n) => {
    const local = localImport(n);
    if (n.guessed && local && !local.guessed) {
      n.front = local.front;
      n.guessed = false;
    }
  });
  return nodes;
}
