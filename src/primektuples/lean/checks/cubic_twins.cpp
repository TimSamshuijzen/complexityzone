// Sweep all 10000 <= x <= 10^digits for H = {0,2}.
// g++ -O3 -std=c++17 cubic_twins.cpp -o cubic && ./cubic 10
// Counts and comparisons are exact. Reference bounds use directed rounding.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using Wide = __int128;
constexpr I unit = 1000000000000LL;
constexpr unsigned char dead = 255;

struct Counts {
    I r = 0, f1 = 0, f2 = 0, f3 = 0, survivors = 0;
    void change(I t, I sign) {
        if (t == dead) return;
        r += sign;
        f1 += sign * t;
        f2 += sign * t * (t - 1);
        f3 += sign * t * (t - 1) * (t - 2);
        survivors += sign * (t == 0);
    }
    I cubic() const { return 12*r - 12*f1 + 5*f2 - f3; }
    I ordinary() const { return 6*r - 6*f1 + 3*f2 - f3; }
    bool separated() const {
        return f1 <= 2*r && 2*(f1-r) <= f2 && f2 <= 5*(f1-r) &&
               4*f2 <= 6*f1+f3 && f2 <= f3 && f3 <= 2*f2 && cubic() > 0;
    }
};

// Adding p changes the ordered r-fold product sum by r*(2/p)*D_(r-1).
// Work downwards so each new prime occurs at most once.
struct Reference {
    std::array<I,4> lo{unit}, hi{unit};
    void add(I p) {
        for (I r = 3; r >= 1; --r) {
            lo[r] += 2*r*lo[r-1]/p;
            hi[r] += (2*r*hi[r-1]+p-1)/p;
        }
    }
    I upper() const { return 12*unit - 12*lo[1] + 5*hi[2] - lo[3]; }
    I gap_ceiling(const Counts& c) const {
        const Wide num = Wide(upper())*c.r - Wide(unit)*c.cubic();
        const I den = 12*c.r;
        return I(num/den + (num%den > 0));
    }
};

struct Minimum {
    I x = 0;
    Counts at;
    void see(I n, const Counts& c) {
        if (c.r <= 0 || c.cubic() > 12*c.survivors)
            throw std::logic_error("inconsistent sifted counts");
        if (!x || Wide(c.cubic())*at.r < Wide(at.cubic())*c.r) {
            x = n;
            at = c;
        }
    }
};

struct Report {
    Minimum low, peak;
    I ceiling = 0, last_ordinary = 0, last_unseparated = 0;
    void observe(I n, const Counts& c) {
        if (c.ordinary() >= 0) last_ordinary = n;
        if (!c.separated()) last_unseparated = n;
    }
    void interval(const Minimum& m, const Reference& ref) {
        low.see(m.x, m.at);
        I bound = ref.gap_ceiling(m.at);
        if (!peak.x || bound > ceiling) {
            ceiling = bound;
            peak = m;
        }
    }
    void print(I first, I last) const {
        for (const Minimum* m : {&low, &peak}) {
            const auto& c = m->at;
            std::cout << first << ',' << last << ',' << (m == &low ? "minimum" : "gap_bound")
                      << ',' << m->x << ',' << c.r << ',' << c.f1 << ',' << c.f2 << ','
                      << c.f3 << ',' << c.survivors << ',' << c.cubic() << ',' << c.ordinary()
                      << ',' << ceiling << ',' << last_ordinary << ',' << last_unseparated << '\n';
        }
    }
};

struct Event { I x, enter, leave; };

int main(int argc, char** argv) {
    const int digits = argc > 1 ? std::stoi(argv[1]) : 10;
    if (digits < 5 || digits > 10) return 2;
    I limit = 1;
    for (int i = 0; i < digits; ++i) limit *= 10;
    std::vector<I> primes;
    std::vector<Event> events{{limit+1, 0, 0}};
    for (I edge = 10000; edge < limit; edge *= 10) events.push_back({edge,0,0});
    for (I p = 5; p*p <= limit; p += 2) {
        if (p%3 == 0) continue;
        bool prime = true;
        for (I q : primes) {
            if (q*q > p) break;
            if (p%q == 0) { prime = false; break; }
        }
        if (!prime) continue;
        primes.push_back(p);
        events.push_back({p*p,p,0});
        if (Wide(p)*p*p*p*p <= limit) events.push_back({p*p*p*p*p,0,p});
    }
    std::sort(events.begin(), events.end(), [](Event a, Event b){ return a.x < b.x; });

    // After 2 and 3 precisely n=6j+5 remain. Update even future indices.
    // Counts includes exactly those indices already visited.
    const I size = (limit+1)/6;
    std::vector<unsigned char> hits(size);
    Counts c;
    I visited = 0;
    auto update = [&](I p, bool remove) {
        for (I h : {0,2}) {
            I n = p-h;
            while (n%6 != 5) n += p;
            for (I j = n/6; j < size; j += p) {
                if (hits[j] == dead) continue;
                if (j < visited) c.change(hits[j],-1);
                hits[j] = remove ? dead : hits[j]+1;
                if (j < visited) c.change(hits[j],1);
            }
        }
    };

    std::cout << "first,last,kind,x,R,F1,F2,F3,survivors,cubic12,ordinary6,"
                 "gap_upper_trillionths,last_ordinary_nonnegative,last_outside_region\n";
    I start = 0;
    Report report;
    Reference ref;
    for (std::size_t k = 0; k+1 < events.size(); ++k) {
        auto [x,enter,leave] = events[k];
        if (enter) { update(enter,false); ref.add(enter); }
        if (leave) {
            update(leave,true);
            ref = {};
            for (I p : primes) {
                if (p*p > x) break;
                if (p > leave) ref.add(p);
            }
        }
        if (!enter && !leave) {
            if (start) report.print(start,x-1);
            report = {};
            start = x;
        }
        if (!start) continue;
        const I stop = events[k+1].x;
        // The reference is constant up to stop. Between insertions the
        // actual moments are constant too. Inspect both ends of each run.
        Minimum m;
        while (6*visited+5 <= x) c.change(hits[visited++],1);
        m.see(x,c);
        while (6*visited+5 < stop) {
            const I n = 6*visited+5;
            if (hits[visited] != dead) {
                report.observe(n-1,c);
                c.change(hits[visited],1);
                m.see(n,c);
            }
            ++visited;
        }
        report.observe(stop-1,c);
        report.interval(m,ref);
    }
    report.print(start,limit);
}
