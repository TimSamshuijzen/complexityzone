// Exhaustive finite check of p D_p(x) / (2 R(p,x)) for {0,2}.
// Usage: g++ -O3 -std=c++17 exceptional_twins.cpp -o exceptional
//        ./exceptional 9     (10^4 <= x < 10^9, 5 <= p <= sqrt(x))
// All comparisons, including the optional fifth-root restriction, are exact.
#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;

struct Peak {
    U x = 0, p = 0, lost = 0, left = 1;

    void observe(U at, U q, U d, U r) {
        if (r == 0) throw std::logic_error("zero survivor count");
        if (Wide(q) * d * left > Wide(p) * lost * r) {
            x = at;
            p = q;
            lost = d;
            left = r;
        }
    }

    void report(U start, const char* band) const {
        std::cout << start << ',' << band << ',' << x << ',' << p << ','
                  << lost << ',' << left << ',' << std::fixed << std::setprecision(9)
                  << (static_cast<long double>(p) * lost / (2 * left)) << '\n';
    }
};

// Fenwick tree indexed by prime. A prefix counts all starts lost through p.
struct Counts {
    std::vector<U> tree, hits;
    explicit Counts(unsigned n) : tree(n + 1), hits(n + 1) {}

    void insert(unsigned p) {
        ++hits[p];
        for (unsigned i = p; i < tree.size(); i += i & -i) ++tree[i];
    }

    U through(unsigned p) const {
        U sum = 0;
        for (unsigned i = p; i; i -= i & -i) sum += tree[i];
        return sum;
    }
};

int main(int argc, char** argv) {
    const int digits = argc > 1 ? std::stoi(argv[1]) : 9;
    if (digits < 5 || digits > 10) return 2;
    U limit = 1;
    for (int i = 0; i < digits; ++i) limit *= 10;
    std::vector<unsigned> primes;
    for (unsigned p = 5; U(p) * p < limit; p += 2) {
        if (p % 3 == 0) continue;
        bool prime = true;
        for (auto q : primes) {
            if (q * q > p) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }

    Counts counts(primes.back());
    U starts = 0, next = 10000, start = 0;
    std::size_t active = 0;
    Peak all, fifth;
    std::cout << "start,band,x,p,deletions,survivors,max_ratio\n";

    auto sample = [&](U at, unsigned p) {
        const U r = starts - counts.through(p);
        all.observe(at, p, counts.hits[p], r);
        if (Wide(p) * p * p * p * p > at)
            fifth.observe(at, p, counts.hits[p], r);
    };
    auto report = [&]() {
        all.report(start, "all");
        fifth.report(start, "fifth");
    };
    // Between insertions p can enter at p^2, or a new decade can begin.
    // These events cannot coincide with a start 6m-1.
    auto advance = [&](U until) {
        while (true) {
            const U square = active < primes.size()
                ? U(primes[active]) * primes[active] : limit;
            if (std::min(next, square) >= until) return;
            if (next < square) {
                if (start) report();
                start = next;
                next *= 10;
                all = fifth = Peak{};
                for (std::size_t i = 0; i < active; ++i) sample(start, primes[i]);
            } else {
                if (start) sample(square, primes[active]);
                ++active;
            }
        }
    };

    // The survivors through 3 are exactly n=6m-1 for m>=1. Mark the
    // smallest p>=5 dividing (6m-1)(6m+1), including p equal to a member.
    const U block = 1 << 17;
    std::vector<unsigned> first(block);
    for (U lo = 1; lo <= limit/6; lo += block) {
        const U end = std::min(lo + block, limit/6 + 1);
        std::fill(first.begin(), first.end(), 0);
        for (auto it = primes.rbegin(); it != primes.rend(); ++it) {
            const unsigned p = *it;
            const unsigned inv = ((p % 6 == 1 ? 5 : 1) * p + 1) / 6;
            for (auto residue : {inv, p-inv}) {
                for (U i = (residue + p - lo % p) % p; i < end-lo; i += p)
                    first[i] = p;
            }
        }
        for (U m = lo; m < end; ++m) {
            const U x = 6*m-1;
            advance(x);
            ++starts;
            const unsigned p = first[m-lo];
            if (p) {
                counts.insert(p);
                // Only this p can have an increased numerator. At every
                // other prime the denominator stays the same or grows.
                if (start && U(p)*p <= x) sample(x, p);
            }
        }
    }
    advance(limit);
    report();
}
