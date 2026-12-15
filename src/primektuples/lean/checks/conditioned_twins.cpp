// Counts at 1, 2 and 5 times powers of ten, from 10^4 through 10^digits.
// g++ -O3 -std=c++17 conditioned_twins.cpp -o conditioned && ./conditioned 10
// Integer columns are exact. The two absolute error diagnostics are rounded.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using Wide = __int128;
using Real = long double;
constexpr I unit = 2520; // divisible by k(k+1) for 1 <= k <= 8

struct Cell {
    std::uint32_t count = 0, total = 0;
    void add(I t) {
        if (t <= 0 || t > 8 || total > std::numeric_limits<std::uint32_t>::max() - t)
            throw std::logic_error("invalid cell");
        ++count;
        total += static_cast<std::uint32_t>(t);
    }
    I score() const {
        if (!count) return 0;
        const I k = total/count;
        return ((2*k+1)*count - total) * (unit/(k*(k+1)));
    }
};

// For j >= early, retain only the first early entries of column j.
I index_of(I i, I j, I early) {
    return (j < early ? j*(j-1)/2 : early*(early-1)/2 + (j-early)*early) + i;
}

void sample(I x) {
    std::vector<I> primes, active;
    I early = 0;
    for (I p = 5; p*p <= x; p += 2) {
        if (p%3 == 0) continue;
        bool prime = true;
        for (I q : primes) {
            if (q*q > p) break;
            if (p%q == 0) { prime = false; break; }
        }
        if (!prime) continue;
        primes.push_back(p);
        if (Wide(p)*p*p*p*p <= x) continue;
        active.push_back(p);
        if (Wide(p)*p*p*p*p <= Wide(x)*x) ++early;
    }
    const I m = I(active.size()), prior = I(primes.size()) - m;
    I root = prior ? primes[prior-1] : 3;
    while (Wide(root+1)*(root+1)*(root+1)*(root+1)*(root+1) <= x) ++root;
    std::vector<Cell> all(m*(m-1)/2);
    std::vector<std::array<Cell,4>> split(index_of(0,m,early));
    struct Start {
        std::uint16_t hits[8];
        int t;
    };
    constexpr I block = 1<<15;
    std::vector<Start> starts(block);
    I R = 0, F1 = 0, F2 = 0, F3 = 0, left = 0, fixed12 = 0;
    // The primes 2 and 3 leave precisely n = 6j+5.
    for (I lo = 0; lo < (x+1)/6; lo += block) {
        const I len = std::min(block,(x+1)/6-lo);
        for (I j = 0; j < len; ++j) starts[j].t = 0;
        for (I a = -prior; a < m; ++a) {
            const I p = primes[prior+a];
            for (I h : {0,2}) {
                I n = p-h;
                while (n%6 != 5) n += p;
                for (I j = (n/6 + p - lo%p)%p; j < len; j += p) {
                    auto& s = starts[j];
                    if (a < 0) s.t = -1;
                    else if (s.t >= 0) {
                        if (s.t == 8) throw std::logic_error("too many hits");
                        s.hits[s.t++] = static_cast<std::uint16_t>(2*a+h/2);
                    }
                }
            }
        }
        for (I z = 0; z < len; ++z) {
            const auto& s = starts[z];
            I t = s.t;
            if (t < 0) continue;
            I a = 0;
            while (a < t && s.hits[a]/2 < early) ++a;
            ++R;
            F1 += t;
            F2 += t*(t-1);
            F3 += t*(t-1)*(t-2);
            left += t == 0;
            // Direct sum of the two fixed lines, including 1-t.
            fixed12 += 12*(1-t) + a*(a-1)*(7-a) + 2*a*(t-a)*(5-a);
            for (I b = 1; b < t; ++b) {
                const I j = s.hits[b]/2;
                for (I l = 0; l < b; ++l) {
                    const I i = s.hits[l]/2;
                    all[j*(j-1)/2+i].add(t);
                    if (l >= a) continue;
                    const I code = 2*(s.hits[l]%2) + s.hits[b]%2;
                    split[index_of(i,j,early)][code].add(a);
                }
            }
        }
    }
    const I cubic12 = 12*(R-F1) + 5*F2 - F3;
    I adaptive = unit*(R-F1), pooled = adaptive, offsets = adaptive, retained = adaptive;
    I removed = 0, pairs = 0, triples = 0;
    Real L = 0, before = 0, after = 0;
    for (I p : active) L += 2.L/p;
    for (I j = 1; j < m; ++j) {
        for (I i = 0; i < j; ++i) {
            const auto& c = all[j*(j-1)/2+i];
            const I p = active[i], q = active[j];
            pairs += 2*I(c.count);
            triples += 2*(I(c.total)-2*I(c.count));
            adaptive += 2*c.score();
            const Real mu = 2+L-2.L/p-2.L/q;
            const Real third = c.total - mu*c.count;
            const Real correction = (7-mu)*(c.count-4.L*R/(p*q));
            before += std::abs(third)+std::abs(correction);
            after += std::abs(third-correction);
            if (i >= early) continue;
            const auto& parts = split[index_of(i,j,early)];
            const I copies = j < early ? 2 : 1;
            Cell whole;
            for (I h = 0; h < 4; ++h) {
                const auto& piece = parts[h];
                whole.count += piece.count;
                whole.total += piece.total;
                offsets += copies*piece.score();
                if ((h == 0 || h == 3) && p*q*(root+1) > x+2) {
                    if (piece.count > 1) throw std::logic_error("forced product");
                    removed += copies*piece.count;
                } else retained += copies*piece.score();
            }
            if (whole.count != c.count || whole.total > c.total)
                throw std::logic_error("inconsistent partition");
            pooled += copies*whole.score();
        }
    }
    if (pairs != F2 || triples != F3 || adaptive < cubic12*(unit/12) ||
        pooled < fixed12*(unit/12) || offsets < pooled || offsets < retained ||
        offsets-retained > unit*removed || std::max(offsets,adaptive) > unit*left)
        throw std::logic_error("failed credit inequality");
    std::cout << x << ',' << root << ',' << early << ',' << m-early << ',' << R << ','
              << F1 << ',' << F2 << ',' << F3 << ',' << left << ',' << cubic12 << ','
              << adaptive << ',' << fixed12 << ',' << pooled << ',' << offsets << ','
              << retained << ',' << removed << ',' << std::fixed << std::setprecision(10)
              << before/(6*R) << ',' << after/(6*R) << std::endl;
}

int main(int argc, char** argv) {
    const int digits = argc > 1 ? std::stoi(argv[1]) : 10;
    if (digits < 4 || digits > 10) return 2;
    std::cout << "x,u,early,late,R,F1,F2,F3,survivors,cubic12,adaptive2520,split12,"
                 "pooled2520,offsets2520,retained2520,removed,absolute_before,absolute_after\n";
    I x = 10000;
    for (int d = 4; d <= digits; ++d, x *= 10) {
        sample(x);
        if (d < digits) {
            sample(2*x);
            sample(5*x);
        }
    }
}
