// Compare the fifth-root and three-twentieths cutoffs on the same interval.
// g++ -std=c++17 -O3 -Wall -Wextra cofactor_sieve.cpp -o cofactor_sieve
#include "eligible_pairs.hpp"
#include <algorithm>
#include <iostream>
#include <string>

struct Side {
    I n, p[6]{};
    int r=0, i=0;
    I binary() const { return (1<<(r-1))-1; }
};

Side factor(const Eligible& table, I n, I u) {
    Side s{n};
    for (I v=n; v>1;) {
        I p=table.least[v/2] ? table.least[v/2] : v;
        if (p<=u || (s.r && s.p[s.r-1]==p)) return Side{0};
        assert(s.r<6);
        s.p[s.r++]=p;
        s.i+=p*p<=n;
        v/=p;
    }
    return s;
}

struct Counts {
    I rows=0, N=0, K=0, old=0, wide=0, split=0, corrected=0;
    void print(I x, I u, int beta) const {
        std::cout << x << ',' << beta << ',' << u << ',' << rows << ',' << N
                  << ',' << K << ',' << old << ',' << wide << ',' << split
                  << ',' << 3*old+2*split << ',' << corrected << '\n';
    }
};

// Sum the costs H-U in the old short score. Smaller composite divisors
// may now contain more than two primes.
I cost(const Side& m, const Side& t, I X) {
    I sum=0;
    for (int l=0; l<m.i; ++l) {
        I a=m.p[l];
        auto hit=[&](I b) { return b*X < a*t.n; };
        for (int k=0; k<t.i; ++k) {
            I d=t.p[k];
            int mark=3*(hit(d) && X<a*d*d);
            sum+=mark;
            for (int j=0; j<k; ++j) {
                I c=t.p[j], e=t.n/(c*d);
                if (a*c*d>X) sum-=2;
                else if (d<e && e*e<t.n)
                    sum+=std::max(0,2*hit(c)+2*hit(d)-mark);
            }
        }
        for (int mask=3; mask<(1<<t.i); ++mask) {
            if (!(mask&(mask-1))) continue;
            I f=1;
            for (int k=0; k<t.i; ++k)
                if (mask&(1<<k)) f*=t.p[k];
            if (f*f<t.n && hit(f)) sum+=2;
        }
    }
    assert(sum>=0);
    return sum;
}

void count(const Side& m, const Side& t, I X, I& wide, I& split) {
    for (int l=1; l<m.i; ++l) for (int k=0; k<l; ++k) {
        I ab=m.p[k]*m.p[l];
        if (ab*ab>=m.n) continue;
        for (int j=1; j<t.i; ++j) for (int i=0; i<j; ++i) {
            I cd=t.p[i]*t.p[j];
            if (cd*cd<=t.n || ab*cd>X) continue;
            ++wide;
            split+=t.p[j]<t.n/cd;
        }
    }
}

void add(Counts& z, const Side& m, const Side& t, I X, bool fifth) {
    I i=m.i, j=t.i, A=m.binary(), B=t.binary();
    I K=3-2*(i+j)+i*(i-1)+j*(j-1)-A-B-A*B+2*(A*j+B*i)-i*j*(i+j-2);
    I N=m.r==1 && t.r==1;
    I old=K-cost(m,t,X)-cost(t,m,X);
    I wide=0, split=0;
    count(m,t,X,wide,split);
    count(t,m,X,wide,split);
    assert(split<=wide && 9*K+2*wide<=27*N && 3*K+2*split<=9*N);
    assert(!fifth || K+split<=3*N);
    ++z.rows;
    z.N+=N;
    z.K+=K;
    z.old+=old;
    z.wide+=wide;
    z.split+=split;
    z.corrected+=9*old+2*std::max(wide,3*split);
}

void scan(I x) {
    assert(10000<=x && x<=1000000000);
    I X=x+2, u=1;
    using Wide=unsigned __int128;
    auto power20=[](I a) {
        Wide w=1;
        for (int j=0; j<20; ++j) w*=a;
        return w;
    };
    while (power20(u+1)<=Wide(X)*X*X) ++u;
    Eligible table(X);
    Counts relaxed, original;
    for (I n=3; n<=x; n+=2) {
        if ((table.least[n/2] && table.least[n/2]<=u) ||
            (table.least[n/2+1] && table.least[n/2+1]<=u)) continue;
        Side m=factor(table,n,u), t=factor(table,n+2,u);
        if (!m.r || !t.r) continue;
        bool fifth=table.u<std::min(m.p[0],t.p[0]);
        add(relaxed,m,t,X,fifth);
        if (fifth) add(original,m,t,X,true);
    }
    original.print(x,table.u,20);
    relaxed.print(x,u,15);
}

int main(int argc, char** argv) {
    std::cout << "x,beta_pct,u,rows,N,K,old,I,J,linear,corrected\n";
    if (argc>1) scan(std::stoll(argv[1]));
    else for (I x=10000; x<=1000000000; x*=10) scan(x);
}
