// Check every integer cutoff by sweeping the exact eligibility intervals.
// g++ -O3 -std=c++17 odd_neighbors.cpp -o odd_neighbors && ./odd_neighbors
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using Wide = __uint128_t;
constexpr U cap = 1000000000;
constexpr U first = 10000;
static_assert(cap < (U(1) << 30));
static_assert(cap < 64ULL*64*64*64*64);

// Odd numbers only. A zero entry above 1 denotes a prime.
struct Factors {
    std::vector<std::uint16_t> least;
    explicit Factors(U limit) : least(limit/2 + 1) {
        for (U p = 3; p*p <= limit; p += 2)
            if (!least[p/2])
                for (U j = p*p; j <= limit; j += 2*p)
                    if (!least[j/2]) least[j/2] = p;
    }
    U operator()(U n) const {
        return least[n/2] ? least[n/2] : n;
    }
};

// First X for which p^20 <= X^3. Here p < 64 and p^20 fits in 120 bits.
U end_of_mark(U p) {
    Wide power = 1;
    for (int i = 0; i < 20; ++i) power *= p;
    U lo = 1, hi = cap+1;
    while (lo < hi) {
        U x = (lo+hi)/2;
        if (Wide(x)*x*x < power) lo = x+1;
        else hi = x;
    }
    return lo;
}

struct Event {
    U x;
    int change;
    int odd;
};

int main() {
    U ends[64]{};
    for (U i = 3; i < 64; ++i) ends[i] = end_of_mark(i);
    std::vector<Event> ev;
    {
        Factors factor(cap);
        for (U m = 5; m <= cap; m += 2) {
            U u = factor(m);
            if (u == m || u*u*u > m) continue;
            // u <= 1000. Require exactly three increasing prime factors.
            U sixth = u*u*u*u*u*u;
            if (sixth <= m) continue;
            U v = factor(m/u), w = m/u/v;
            if (u >= v || v >= w || factor(w) != w) continue;

            U n = m-2, p = factor(n);
            if (p >= 64 || ends[p] <= m) continue;
            U R = n/p, q = factor(R);
            if (q <= p) continue;
            // p*q^4 for q > 200 already exceeds cap.
            U stop = std::min({cap+1, ends[p], sixth, m*m+1,
                               q > 200 ? cap+1 : p*q*q*q*q});
            U start = std::max({first, m, p*p*p*p*p+1});
            if (start >= stop) continue;

            U previous = p;
            int k = 1;
            while (R > 1) {
                U r = factor(R);
                if (r <= previous) break;
                previous = r;
                ++k;
                R /= r;
            }
            if (R != 1) continue;  // repeated prime
            if (k < 2 || k > 4) throw std::logic_error("length");
            ev.push_back({start, 1, k%2});
            ev.push_back({stop, -1, -(k%2)});
        }
    }
    auto intervals = ev.size()/2;
    for (U x : {first, U(100000), U(115453), U(250000), U(1000000),
                U(10000000), U(100000000), cap}) ev.push_back({x, 0, 0});
    std::sort(ev.begin(), ev.end(), [](const Event& a, const Event& b) {
        return a.x < b.x;
    });
    I total = 0, odd = 0;
    I best_num = 2, best_den = 1;
    U at = 0;
    for (std::size_t i = 0; i < ev.size();) {
        U x = ev[i].x;
        bool report = false;
        while (i < ev.size() && ev[i].x == x) {
            report |= (ev[i].change == 0);
            total += ev[i].change;
            odd += ev[i].odd;
            ++i;
        }
        if (x > cap) break;
        if (odd <= 0 || total < odd) throw std::logic_error("no odd neighbor");
        if (odd*best_den < best_num*total) {
            best_num = odd;
            best_den = total;
            at = x;
        }
        if (report) std::cout << x << "  " << odd << "/" << total
                             << "  running minimum " << best_num << "/" << best_den
                             << " at " << at << '\n';
    }
    if (total || odd) throw std::logic_error("unbalanced events");
    if (best_num != 39 || best_den != 109 || at != 115453)
        throw std::logic_error("unexpected minimum");
    std::cout << intervals << " nonempty intervals\n";
}
