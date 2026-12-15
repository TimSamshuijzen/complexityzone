// Stream the signed-test endpoints without allocating a table of prime pairs.
// Input lines are x and floor(x^(9/10)). Each selected start is 6*j+5.
// The output counts ordered occurrences, including the star-size columns.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;

struct Prime {
    int p;
    int residue[2];
    explicit Prime(int p) : p(p) {
        for (int h : {0, 1}) {
            int n = p - 2*h;
            while (n%6 != 5) n += p;
            residue[h] = n/6;
        }
    }
};

struct Counts {
    I rough = 0;
    I t[7] = {};
    I star[4] = {};
    I four = 0;
};

void check(bool ok) {
    if (!ok) throw std::logic_error("failed shared credit check");
}

Counts sample(I x, I cutoff) {
    check(10000 <= x && x <= 10000000000LL && 0 < cutoff && cutoff < x);
    I u = 0;
    while ((u+1)*(u+1)*(u+1)*(u+1)*(u+1) <= x) ++u;
    check((u+1)*(u+1)*(u+1)*(u+1)*(u+1) > x+2 && (cutoff+1)*(u+1) > x+2);

    std::vector<Prime> primes;
    for (int p = 5; I(p)*p <= x; p += 2) {
        if (p%3 == 0) continue;
        bool prime = true;
        for (auto q : primes) {
            if (q.p*q.p > p) break;
            if (p%q.p == 0) { prime = false; break; }
        }
        if (prime) primes.emplace_back(p);
    }
    check(2*primes.size() < 65536);
    Counts out;
    constexpr int block = 1<<16;
    std::vector<std::int8_t> size(block);
    std::vector<std::array<std::uint16_t,8>> hits(block);
    const I length = (x+1)/6;
    for (I lo = 0; lo < length; lo += block) {
        const int len = int(std::min<I>(block, length-lo));
        std::fill_n(size.begin(), len, 0);
        for (int a = 0; a < int(primes.size()); ++a) {
            const int p = primes[a].p, offset = int(lo%p);
            for (int h : {0, 1}) {
                int j = primes[a].residue[h] - offset;
                if (j < 0) j += p;
                if (p <= u) {
                    for (; j < len; j += p) size[j] = -1;
                } else {
                    for (; j < len; j += p) {
                        auto& t = size[j];
                        if (t < 0) continue;
                        check(t < 8);
                        hits[j][t++] = std::uint16_t(2*a+h);
                    }
                }
            }
        }
        for (int j = 0; j < len; ++j) {
            const int t = size[j];
            if (t < 0) continue;
            ++out.rough;
            if (t < 2) continue;
            const auto& row = hits[j];
            const auto prime = [&](int a) -> I { return primes[row[a]/2].p; };
            if (prime(t-1)*prime(t-2) <= cutoff) continue;

            int mixed = 0, large = 0;
            unsigned common = (1u<<t)-1;
            for (int a = 0; a < t; ++a) {
                for (int b = 0; b < a; ++b) {
                    const I d = prime(a)*prime(b);
                    if (d*(u+1) > x+2) {
                        ++large;
                        common &= (1u<<a) | (1u<<b);
                    }
                    if (d > cutoff && (row[a]^row[b])%2) mixed += 2;
                }
            }
            if (!mixed) continue;
            check(t <= 6);
            out.t[t] += mixed;
            const int fixed = t*(t-1)-2*large;
            if (t == 5) {
                check(mixed <= 4 && fixed >= 6);
                if (mixed == 4) out.four += mixed;
            }
            if (t == 6) {
                check(mixed == 2 && common && 1 <= large && large <= 3);
                out.star[large] += mixed;
                const I n = 6*(lo+j)+5;
                I m[2] = {n,n+2};
                int count[2] = {};
                for (int a = 0; a < t; ++a) {
                    const int h = row[a]%2;
                    check(m[h]%prime(a) == 0);
                    m[h] /= prime(a);
                    ++count[h];
                }
                check(count[0] == 3 && count[1] == 3 && m[0] == 1 && m[1] == 1);
            }
            // Multiply the whole payment inequality by 12*t.
            const int rate12 = t == 6 ? 14 : t <= 3 ? 12/t : 3;
            check(mixed*(t*rate12-12) <= fixed*(12-t*(7-t)));
        }
    }
    return out;
}

int main() {
    std::cout << "x,R,t2,t3,t4,t5,t6,t5_four,star1,star2,star3\n";
    I x, cutoff;
    while (std::cin >> x >> cutoff) {
        const auto row = sample(x, cutoff);
        std::cout << x << ',' << row.rough;
        for (int t = 2; t <= 6; ++t) std::cout << ',' << row.t[t];
        std::cout << ',' << row.four;
        for (int k = 1; k <= 3; ++k) std::cout << ',' << row.star[k];
        std::cout << '\n' << std::flush;
    }
}
