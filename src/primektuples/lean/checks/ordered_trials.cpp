// Recompute ordered_trials.csv. The optional argument is an endpoint.
// Trial primes and smaller binary divisors are counted independently.
#include <algorithm>
#include <string>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using I = std::int64_t;
struct Member {
    I n;
    int r = 0, i = 0;
    I p[4]{};
    int binary() const { return (1 << (r-1)) - 1; }
    int balanced() const { return r == 3 && i == 3; }
};

struct Counts {
    I rows=0, primes=0, K=0, U=0, marks=0, recovery=0, composite=0;
    I balanced=0, four=0, live=0, spurious=0;
    void print(I x, I end) const {
        I H = marks + recovery + composite;
        std::cout << x << ',' << end << ',' << rows << ',' << primes << ','
                  << K << ',' << U << ',' << marks << ',' << recovery << ','
                  << composite << ',' << H << ',' << K+U-H << ',' << balanced
                  << ',' << four << ',' << live << ',' << spurious << '\n';
    }
};

// One orientation. The first count uses direct prime pairs. The switched
// count checks the order test on the leftover factor independently.
void add(Counts& z, const Member& m, const Member& t, I X) {
    z.balanced += t.balanced();
    z.four += t.r==4;
    for (int l=0; l<m.i; ++l) {
        I a = m.p[l];
        auto hit = [&](I f) { return f*X < a*t.n; };
        auto marked = [&](I f) { return hit(f) && X < a*f*f; };
        I direct=0, reflected=0, w=0, j=0, c=0;
        for (int k=0; k<t.i; ++k) {
            I q=t.p[k];
            assert(a*q<=X);
            w += 3*marked(q);
            if (t.balanced()) reflected += 2*hit(q);
            for (int h=0; h<k; ++h) {
                I p=t.p[h];
                if (a*p*q>X) {
                    direct += 2;
                    continue;
                }
                I e=t.n/(p*q);
                if (q<e && e*e<=t.n)
                    j += std::max(0, 2*hit(p)+2*hit(q)-3*marked(q));
            }
        }
        // Every smaller composite divisor has exactly two prime factors.
        for (int h=0; h<t.r; ++h) for (int k=0; k<h; ++k) {
            I f=t.p[h]*t.p[k];
            if (f*f<=t.n && hit(f)) {
                assert(a*f<=X);
                c+=2;
                if (t.r==4) reflected+=2;
            }
        }
        assert(direct==reflected && direct<=w+j+c);
        z.U += direct;
        z.marks += w;
        z.recovery += j;
        z.composite += c;
        if (t.r==2) z.spurious += w;
    }
    // Count each eligible split with a trial prime hit once.
    for (int k=0; k<t.r; ++k) for (int h=0; h<k; ++h) {
        I d=t.p[k], cd=t.p[h]*d, e=t.n/cd;
        if (d<e && e<cd && m.i && X<m.p[m.i-1]*cd) ++z.live;
    }
}

void scan(I x) {
    I X=x+2, u=1;
    while ((u+1)*(u+1)*(u+1)*(u+1)*(u+1)<=X) ++u;
    std::vector<std::uint16_t> least(X/2+1);
    for (I p=3; p*p<=X; p+=2)
        if (!least[p/2])
            for (I n=p*p; n<=X; n+=2*p)
                if (!least[n/2]) least[n/2]=p;
    auto factor = [&](I n) {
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
    };
    Counts total;
    bool half=false;
    for (I n=3; n<=x; n+=2) {
        if (!half && n>x/2) {
            total.print(x,x/2);
            half=true;
        }
        if ((least[n/2] && least[n/2]<=u) || (least[n/2+1] && least[n/2+1]<=u))
            continue;
        Member m=factor(n), t=factor(n+2);
        if (!m.r || !t.r) continue;
        I i=m.i, j=t.i, A=m.binary(), B=t.binary();
        I K=3-2*(i+j)+i*(i-1)+j*(j-1)-A-B-A*B+2*(A*j+B*i)-i*j*(i+j-2);
        I N=m.r==1 && t.r==1;
        I old=total.U, live=total.live;
        add(total,m,t,X);
        add(total,t,m,X);
        I U=total.U-old, P=total.live-live;
        I b=m.balanced()+t.balanced(), f=(m.r==4)+(t.r==4);
        assert(K<=3*N && U<=9*(b+f));
        assert(U-(3*N-K)<=4*b+2*P);
        ++total.rows;
        total.primes+=N;
        total.K+=K;
    }
    total.print(x,x);
}

int main(int argc, char **argv) {
    std::cout << "x,end,rows,N,K,U,marks,recovery,composite,H,short,B,F,Q,semi_marks\n";
    if (argc==2) {
        I x=std::stoll(argv[1]);
        if (x<100 || x>1000000000) return 1;
        scan(x);
    } else {
        for (I x : {10000,100000,1000000,10000000,100000000,
                    200000000,500000000,1000000000}) scan(x);
    }
}
