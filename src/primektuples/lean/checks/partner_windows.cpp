// Finite certificate for twins. One start witnesses an entire interval
// of x and every buffer with floor(B) <= floor((x+1)/42).
// Build with g++ -O3 -std=c++17 partner_windows.cpp -o partner_windows
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::int64_t;
using Starts = std::vector<std::uint32_t>;

constexpr Integer first = 100000;
constexpr Integer last = 1000000000;

bool prime(Integer n) {
    if (n < 2) return false;
    for (Integer d = 2; d * d <= n; ++d)
        if (n % d == 0) return false;
    return true;
}

Integer through(const Starts& starts, Integer bound) {
    if (bound < 0) return 0;
    return std::upper_bound(starts.begin(), starts.end(), bound) - starts.begin();
}

struct Check {
    Integer rows = 0, top = 0, bottom = 1;
    Integer p = 0, h = 0, lo = 0, hi = 0, n = 0;
};

bool check_row(const Starts& hits, const Starts& survivors, Integer p, Integer h,
               Integer lo, Integer hi, Check& result) {
    const Integer b = (hi + 1) / 42;
    const Integer d = through(hits, hi);
    const Integer total = through(survivors, lo);
    for (Integer index = through(hits, lo); index > 0; --index) {
        const Integer n = hits[index - 1];
        if (n <= b) break;
        // The hit member is p*q. The other member is r.
        const Integer q = (n + h) / p;
        const Integer r = n + 2 - h;
        if (!prime(q) || !prime(r)) continue;
        // m > b and |m-n| > b. Neither m nor m+2 has a factor p.
        const Integer left = through(survivors, n - b - 1) - through(survivors, b);
        const Integer right = total - through(survivors, std::min(lo, n + b));
        // Exclude positive multiples of q or r in either member.
        const Integer j = std::max<Integer>(0, left) + right
                          - 2 * ((lo + 2) / q + (lo + 2) / r);
        const Integer numerator = p * (d - 1);
        if (j <= 0 || 5 * numerator > 7 * j) continue;
        ++result.rows;
        if (numerator * result.bottom > j * result.top) {
            result.top = numerator;
            result.bottom = j;
            result.p = p;
            result.h = h;
            result.lo = lo;
            result.hi = hi;
            result.n = n;
        }
        return true;
    }
    return false;
}

int main() {
    Starts alive;
    alive.reserve(last / 6 + 1);
    // Survival through 3 for the two offsets is exactly n = 5 mod 6.
    for (Integer n = 5; n <= last; n += 6) alive.push_back(n);
    Check result;
    for (Integer p = 5; 256 * p * p <= last; ++p) {
        if (!prime(p)) continue;
        const Integer end = std::min(last, p * p * p * p * p - 1);
        std::array<Starts, 2> hits;
        std::size_t keep = 0;
        for (auto n : alive) {
            const Integer residue = n % p;
            if (residue == 0 || residue == p - 2) {
                if (n <= end) hits[residue == 0 ? 0 : 1].push_back(n);
            } else {
                alive[keep++] = n;
            }
        }
        alive.resize(keep);
        // p > floor(x^(1/5)) iff x < p^5. Test up to sqrt(x)/16.
        for (Integer lo = std::max(first, 256 * p * p); lo <= end;) {
            const Integer hi = std::min(end, lo + lo / 20);
            for (int k = 0; k < 2; ++k) {
                if (!check_row(hits[k], alive, p, 2 * k, lo, hi, result)) {
                    std::cerr << "No witness " << p << " " << 2*k << " " << lo << " " << hi << "\n";
                    return 1;
                }
            }
            lo = hi + 1;
        }
    }
    std::cout << "Checked rows " << result.rows << "\n"
              << "Largest certified ratio " << result.top << "/" << result.bottom << "\n"
              << "p h lo hi n " << result.p << " " << result.h << " " << result.lo
              << " " << result.hi << " " << result.n << "\n";
}
