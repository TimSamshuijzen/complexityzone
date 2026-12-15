#pragma once
#include <cassert>
#include <cstdint>
#include <vector>

// Shared base sample for the cofactor group checks. Only odd candidates
// are needed since both members have all prime factors above u >= 2.
using I = std::int64_t;

struct Member {
    I n, p[4]{};
    int r=0, i=0;
    int binary() const { return (1<<(r-1))-1; }
};

struct Eligible {
    I u=1;
    std::vector<std::uint16_t> least;

    explicit Eligible(I X) : least(X/2+1) {
        while ((u+1)*(u+1)*(u+1)*(u+1)*(u+1)<=X) ++u;
        for (I p=3; p*p<=X; p+=2)
            if (!least[p/2])
                for (I n=p*p; n<=X; n+=2*p)
                    if (!least[n/2]) least[n/2]=p;
    }

    bool excluded(I n) const {
        return least[n/2] && least[n/2]<=u;
    }

    Member factor(I n) const {
        Member z{n};
        for (I w=n; w>1;) {
            I p=least[w/2] ? least[w/2] : w;
            if (p<=u || (z.r && z.p[z.r-1]==p)) return Member{0};
            assert(z.r<4);
            z.p[z.r++]=p;
            z.i+=p*p<=n;
            w/=p;
        }
        return z;
    }
};
