// Compare the cofactor certificate with the full adaptive gain for {0,2}.
// The segmented enumeration follows conditioned_twins.cpp. All gains are
// for ordered pairs. Counts and scores use exact integer arithmetic.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using Wide = __int128;
constexpr I unit = 2520;

struct Cell {
    std::uint32_t count = 0, total = 0, found = 0, capacity = 0;
    bool shortOnly = true;
    std::uint8_t forcedHits = 0;
    void add(I t, I l, I b, bool shortStart) {
        shortOnly &= shortStart;
        if (shortStart && b) throw std::logic_error("failed cubic threshold");
        const auto limit = std::numeric_limits<std::uint32_t>::max();
        if (l < 2 || l > t || l+b < t || t > 8 || total > limit-t || capacity > limit-b)
            throw std::logic_error("invalid interval");
        ++count;
        total += t;
        found += l;
        capacity += b;
    }
    I gain(I hits) const {
        const I k = hits/count;
        return ((2*k+1)*count-hits)*(unit/(k*(k+1))) - (7LL*count-hits)*(unit/12);
    }
};

// For the tabulated endpoints (u+1)^5 and (y+1)^2 both exceed x+2.
// A surviving member therefore has at most four factors with multiplicity.
// Its entire list is used for validation and to simulate the partial test.
struct Member {
    I primes[4];
    int size = 0, trials = 0;
    void push(I p) {
        if (size == 4) throw std::logic_error("too many factors");
        primes[size++] = p;
    }
    void bounds(I p, I q, int selected, I u, I& found, I& capacity) const {
        if (size-selected <= 2) {
            found += trials;
            return;
        }
        // Remove one copy of each selected prime and the next least factor.
        // The remaining quotient is composite. Repeated primes count once.
        I first = 0, tail = 1;
        bool keepP = true, keepQ = true;
        for (int l = 0; l < size; ++l) {
            const I r = primes[l];
            if (r == p && keepP) keepP = false;
            else if (r == q && keepQ) keepQ = false;
            else if (!first) first = r;
            else tail *= r;
        }
        found += selected + (first != p && first != q);
        while (tail > u) {
            tail /= u+1;
            ++capacity;
        }
    }
};

// At the fifth-root cutoffs the two large same-member orientations cannot
// both survive. Their union would make pq-2, pq and pq+2 all coprime to 3.
// The original capacity flag stays fixed when the credit is recomputed.
I credit(I a, I m, bool optimize) {
    if (!a) return 0;
    const I k = optimize ? m/a : 3;
    return ((2*k+1)*a-m)*(unit/(k*(k+1)));
}

void sample(I x, bool tails) {
    I cut88 = 0, cut90 = 0;
    if (tails) {
        I endpoint;
        if (!(std::cin >> endpoint >> cut88 >> cut90) || endpoint != x ||
            cut88 < 1 || cut88 > cut90 || cut90 > x)
            throw std::invalid_argument("expected x and the two integer cutoffs");
    }
    std::vector<I> primes, active;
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
    }
    const I m = I(active.size()), prior = I(primes.size()) - m;
    I root = prior ? primes[prior-1] : 3;
    while (Wide(root+1)*(root+1)*(root+1)*(root+1)*(root+1) <= x) ++root;
    std::vector<Cell> all(m*(m-1)/2);
    I y = primes.back();
    while ((y+1)*(y+1) <= x) ++y;
    if ((y+1)*(y+1) <= x+2 || Wide(root+1)*(root+1)*(root+1)*(root+1)*(root+1) <= x+2)
        throw std::logic_error("endpoint too close to a perfect power");
    struct Start {
        std::uint16_t hits[8];
        int t;
    };
    constexpr I block = 1<<15;
    std::vector<Start> starts(block);
    const I cube = (root+1)*(root+1)*(root+1);
    I R = 0;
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
            ++R;
            if (t < 2) continue;
            const I n = 6*(lo+z)+5;
            I rest[2] = {n,n+2};
            Member parts[2];
            for (int l = 0; l < t; ++l) {
                const int h = s.hits[l]%2;
                const I p = active[s.hits[l]/2];
                ++parts[h].trials;
                do {
                    parts[h].push(p);
                    rest[h] /= p;
                } while (rest[h]%p == 0);
            }
            for (int h : {0,1}) if (rest[h] > 1) parts[h].push(rest[h]);
            for (int b = 1; b < t; ++b) {
                const I j = s.hits[b]/2;
                for (int l = 0; l < b; ++l) {
                    const I i = s.hits[l]/2;
                    const I p = active[i], q = active[j];
                    const int top = s.hits[l]%2 + s.hits[b]%2;
                    I found = 0, cap = 0;
                    parts[0].bounds(p,q,2-top,root,found,cap);
                    parts[1].bounds(p,q,top,root,found,cap);
                    const I b0 = (s.hits[l]%2 ? 1 : p)*(s.hits[b]%2 ? 1 : q);
                    const I b2 = (s.hits[l]%2 ? p : 1)*(s.hits[b]%2 ? q : 1);
                    Cell& cell = all[j*(j-1)/2+i];
                    cell.add(t,found,cap,n < b0*cube && n+2 < b2*cube);
                    if (tails && p*q*(root+1) > x+2) {
                        if (t > 7) throw std::logic_error("failed seven-hit bound");
                        if (top != 1) {
                            if (cell.forcedHits || n+top != p*q)
                                throw std::logic_error("failed forced product");
                            cell.forcedHits = t;
                        }
                    }
                }
            }
        }
    }
    I forced = 0, total = 0, tail88 = 0, tail90 = 0, change = 0, shortChange = 0;
    I cells = 0, unresolved = 0, capacity = 0, three = 0;
    I shortLarge = 0, exactLarge = 0, large = 0, exact = 0, certified = 0, adaptive = 0;
    for (I j = 1; j < m; ++j) {
        for (I i = 0; i < j; ++i) {
            const Cell& c = all[j*(j-1)/2+i];
            const I A = c.count, M = c.total, L = c.found, B = c.capacity;
            if (!A) continue;
            const I V = std::max(L,std::min(3*A,L+B));
            const I lower = c.gain(V), full = c.gain(M);
            const I simple = std::max({I(0),(3*A-M)*(unit/12),(M-4*A)*(unit/30)});
            if (lower < 0 || lower > full || full-lower > B*(unit/12) || simple > full)
                throw std::logic_error("failed gain bound");
            cells += 2;
            if (B) unresolved += 2;
            capacity += 2*B;
            three += 2*simple;
            const I pq = active[i]*active[j];
            const bool big = pq*(root+1) > x+2;
            if (tails) {
                const I score = 2*credit(A,M,big && !B);
                total += score;
                if (pq > cut88) tail88 += score;
                if (pq > cut90) tail90 += score;
                if (c.forcedHits) {
                    const I diff = score-2*credit(A-1,M-c.forcedHits,!B);
                    forced += 2;
                    change += diff;
                    if (pq <= cut90) shortChange += diff;
                }
            }
            if (big) {
                large += 2*lower;
                if (!B) exactLarge += 2*lower;
                if (c.shortOnly) shortLarge += 2*lower;
            }
            if (!B) exact += 2*lower;
            certified += 2*lower;
            adaptive += 2*full;
        }
    }
    if (tails) {
        std::cout << x << ',' << cut88 << ',' << cut90 << ',' << R << ',' << forced
                  << ',' << total << ',' << tail88 << ',' << tail90 << ',' << change
                  << ',' << shortChange << std::endl;
        return;
    }
    std::cout << x << ',' << root << ',' << R << ',' << cells << ',' << unresolved
              << ',' << capacity << ',' << three << ',' << shortLarge
              << ',' << exactLarge << ',' << large << ',' << exact
              << ',' << certified << ',' << adaptive << std::endl;
}

int main(int argc, char** argv) {
    const int digits = argc > 1 ? std::stoi(argv[1]) : 10;
    if (digits < 4 || digits > 10) return 2;
    const bool tails = argc > 2 && std::string(argv[2]) == "--tails";
    if (tails)
        std::cout << "x,cut88,cut90,R,forced,total2520,tail88_2520,tail90_2520,"
                     "change2520,shortChange2520\n";
    else
        std::cout << "x,u,R,cells,unresolved,capacity,three2520,shortLarge2520,"
                     "exactLarge2520,large2520,exact2520,"
                     "certified2520,adaptiveGain2520\n";
    I x = 10000;
    for (int d = 4; d <= digits; ++d, x *= 10) {
        sample(x,tails);
        if (d < digits) {
            sample(2*x,tails);
            sample(5*x,tails);
        }
    }
}
