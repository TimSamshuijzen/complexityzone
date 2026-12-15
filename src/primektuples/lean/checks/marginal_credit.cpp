// Input x, floor(x^(9/10)) for the rows in signed_tail.csv.
// Only sieve the first factors through the largest mark depth and the
// primes that could enter a tail pair. No list of intermediate hits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;

void check(bool ok) {
    if (!ok) throw std::logic_error("failed marginal credit check");
}

struct Prime {
    int p, residue[2];
    explicit Prime(int p) : p(p) {
        for (int h : {0, 1}) {
            int n = p - 2*h;
            while (n%6 != 5) n += p;
            residue[h] = n/6;
        }
    }
};

struct Member {
    int first, count;
    int index[2];
    void record(int i) {
        check(count < 2);
        index[count++] = i;
    }
};

int label(I m, I p, I y, I r) {
    if (p*r*r < m) return 3;
    if (p*r*r > m && (m == p || m == p*p || p*y < m)) return 1;
    return 2;
}

void sample(I x, I cut) {
    check(10000 <= x && x <= 10000000000LL && 0 < cut && cut < x);
    I u = 0, y = 0, z = 0;
    while ((u+1)*(u+1)*(u+1)*(u+1)*(u+1) <= x) ++u;
    while ((y+1)*(y+1) <= x) ++y;
    const I late = cut/y+1;
    while ((z+1)*(z+1)*late <= x+2) ++z;
    // At most two late factors per member and two starts per orientation.
    check(u <= z && z < late && late <= y && late*late*late > x+2 && 12*(cut+1) > x);
    std::vector<Prime> primes, tail;
    for (int p = 5; p <= y; p += 2) {
        if (p%3 == 0) continue;
        bool prime = true;
        for (auto q : primes) {
            if (q.p*q.p > p) break;
            if (p%q.p == 0) { prime = false; break; }
        }
        if (prime) {
            primes.emplace_back(p);
            if (p >= late) tail.emplace_back(p);
        }
    }
    const int width = int(tail.size());
    // Each byte holds the first pair of labels, or 10 after a second
    // occurrence. An isolated start contributes its exact rate. Replace
    // both exact rates by the sorted / reversed sums on the second visit.
    std::vector<std::uint8_t> cells(width*width);
    constexpr int block = 1<<15;
    std::vector<std::array<Member,2>> members(block);
    I hits[7] = {}, twice = 0, low = 0, high = 0, sixLow = 0, sixHigh = 0;
    I extraSix = 0, extraOnes = 0;
    constexpr int pay[] = {0, 0, 6, 4, 3, 3, 14};
    const I length = (x+1)/6;
    for (I lo = 0; lo < length; lo += block) {
        const int len = int(std::min<I>(block, length-lo));
        for (int j = 0; j < len; ++j)
            for (auto &m : members[j]) { m.first = int(z+1); m.count = 0; }
        for (auto q : primes) {
            if (q.p > z) break;
            int rem = int(lo%q.p);
            for (int h : {0, 1}) {
                int j = q.residue[h]-rem;
                if (j < 0) j += q.p;
                for (; j < len; j += q.p)
                    if (members[j][h].first > z) members[j][h].first = q.p;
            }
        }
        for (int i = 0; i < width; ++i) {
            const Prime q = tail[i];
            int rem = int(lo%q.p);
            for (int h : {0, 1}) {
                int j = q.residue[h]-rem;
                if (j < 0) j += q.p;
                for (; j < len; j += q.p)
                    if (members[j][0].first > u && members[j][1].first > u)
                        members[j][h].record(i);
            }
        }
        for (int j = 0; j < len; ++j) {
            const auto &[l,r] = members[j];
            if (!l.count || !r.count) continue;
            const I n = 6*(lo+j)+5;
            for (int s = 0; s < l.count; ++s) for (int t = 0; t < r.count; ++t) {
                int i = l.index[s], k = r.index[t];
                I p = tail[i].p, q = tail[k].p;
                if (p*q <= cut) continue;
                check(i != k);
                int a = label(n, p, y, l.first), b = label(n+2, q, y, r.first);
                auto &state = cells[i*width+k];
                hits[a+b] += 2;
                low += 2*pay[a+b]; high += 2*pay[a+b];
                sixLow += 2*(a+b == 6); sixHigh += 2*(a+b == 6);
                if (!state) {
                    state = 1+3*(a-1)+(b-1);
                } else {
                    check(state <= 9);
                    twice += 2;
                    int c = 1+(state-1)/3, d = 1+(state-1)%3;
                    int delta = pay[a+d]+pay[c+b]-pay[a+b]-pay[c+d];
                    int diff = (a+d == 6)+(c+b == 6)-(a+b == 6)-(c+d == 6);
                    low += 2*std::min(0,delta); high += 2*std::max(0,delta);
                    sixLow += 2*std::min(0,diff); sixHigh += 2*std::max(0,diff);
                    // Both starts are known from the larger n and their spacing.
                    // A size-two intersection bound improves only if each side
                    // has one mark and just one start could hold either mark.
                    const I first = n-6*p*q;
                    check(first > 0 && first <= x);
                    auto single = [=](int t) {
                        return (a == t)+(c == t) == 1 && (b == t)+(d == t) == 1;
                    };
                    auto possibleOne = [=](I v) {
                        auto window = [=](I m, I r) { return m == r || m == r*r || m > r*y; };
                        return window(v,p) || window(v+2,q);
                    };
                    if (single(1) && !(possibleOne(first) && possibleOne(n))) extraOnes += 2;
                    if (single(3) && first <= p*(u+1)*(u+1) && first+2 <= q*(u+1)*(u+1))
                        extraSix += 2;
                    state = 10;
                }
            }
        }
    }
    std::cout << x << ',' << z << ',' << twice;
    for (int t = 2; t <= 6; ++t) std::cout << ',' << hits[t];
    std::cout << ',' << sixLow << ',' << sixHigh << ',' << low << ',' << high
              << ',' << extraSix << ',' << extraOnes << std::endl;
}

int main() {
    I x, cut;
    std::cout << "x,z,double_cells,t2,t3,t4,t5,t6,six_low,six_high,low12,high12,extra_six,extra_ones\n";
    while (std::cin >> x >> cut) sample(x,cut);
}
