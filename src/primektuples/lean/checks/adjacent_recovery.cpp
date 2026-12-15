// Finite check for ADJACENT_RECOVERY.md. The new trial-key estimates
// use the fused evaluation of the two short passes (cofactor_unique).
#include "eligible_pairs.hpp"
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <string>

struct Features {
    I degree=0, up=0, splits=0, charged=0, smallHits=0, forced=0, removed=0;
    bool D() const { return up==1 && degree==1; }
    bool B() const { return splits>0 && degree==0; }
    bool F() const { return up>=2 && degree==up; }
};

// The other member supplies a single trial a. All additional tests on t
// use products b*q <= X/a. The quotient e never gets a primality test.
Features column(const Member& t,int i,I a,I X) {
    I b=t.p[i];
    assert(a*b<=X);
    Features w;
    for (int j=0;j<t.i;++j) {
        I q=t.p[j], k=b*q;
        if (j==i || a*k>X) continue;
        I e=t.n/k;
        if (k<e) {
            ++w.degree;
            if (b<q) {
                ++w.up;
                w.smallHits+=2*(k*X<a*t.n);
            }
        }
        if (q<b) continue;
        w.removed+=2;
        if (q<e && e<k) {
            if (a*a*a<=X) ++w.splits;
            bool l=b*X<a*t.n, r=q*X<a*t.n;
            w.charged+=std::max(0,2*l+2*r-3*(r && a*q*q>X));
            w.forced+=l && a<=q;
        }
    }
    return w;
}

struct Group {
    I label=-1, size=0, gates=0, recovery=0, splits=0, first=0;
    I marks=0, no_partner=0, top=0, joined=0;
};

struct Scan {
    I X, width;
    std::vector<std::array<Group,2>> cells;
    I old=0, Dcredit=0, Bcredit=0, Fcredit=0, recovered=0, unmatched=0;
    I lowB=0, mixB=0, lowR=0, mixR=0, supply=0, gain=0, enhanced=0, N=0;

    Scan(I x,I span):X(x+2),width(span),cells(I(std::sqrt(double(X)))+1) {}

    void finish(const Group& g) {
        if (!g.size) return;
        lowR+=std::max<I>(0,g.recovery-48*(g.size-g.gates));
        mixR+=g.gates*(g.size-g.gates);
        lowB+=6*std::max<I>(0,g.splits-3*(g.size-g.first));
        mixB+=g.first*(g.size-g.first);
        I lower=std::max<I>(0,g.marks-2*g.top);
        gain+=3*lower;
        enhanced+=3*std::max(lower,g.no_partner);
        assert(std::max(lower,g.no_partner)<=g.marks-g.joined);
    }

    void orient(const Member& m,const Member& t,int side) {
        // The constant in the D credit is a one-member count.
        Dcredit+=2*(t.i==2);
        I directR=0, directJ=0, directB=0, directD=0, directF=0;
        for (int i=0;i<t.i;++i) {
            I b=t.p[i], label=t.n/b/width;
            Group& g=cells[b][side];
            if (label!=g.label) {
                assert(g.label<label);
                finish(g);
                g=Group{label};
            }
            ++g.size;
            g.gates+=t.i==4;
            g.first+=t.i==3 && !i;
            g.top+=t.i==3 && i>0;
            for (int j=0;j<m.i;++j) {
                I a=m.p[j];
                // Separate columns. Each key occurs at most once.
                auto l=column(m,j,b,X), r=column(t,i,a,X);
                I s=l.B()+3*l.F();
                directD+=2*r.D()*(-1+l.up+3*l.B()+3*l.F());
                directB+=6*s*r.B();
                directF+=18*l.F()*r.F();
                if (b*b*b<=X) g.splits+=l.splits;
                g.recovery+=r.charged;
                directR+=r.charged*(r.degree>0);
                directJ+=r.smallHits*r.D();
                supply+=r.forced*(r.degree>0);
                bool mark=b*X<a*t.n && a*b*b>X;
                g.marks+=mark;
                g.no_partner+=mark && r.degree>0;
                old-=r.removed+r.charged+r.smallHits+3*mark;
                // Diagnostics only
                g.joined+=mark && t.i==3 && i>0;
                assert(r.charged*(r.degree>0)==r.charged*(t.i==4));
                assert(r.smallHits*r.D()==r.smallHits*(t.i==2));
            }
        }
        I splits=(m.i==3)+3*(m.i==4);
        assert(directD+2*(t.i==2)==2*((m.i==0)+splits)*(t.i==2));
        assert(directB==6*splits*(t.i==3));
        assert(directF==18*(m.i==4)*(t.i==4));
        Dcredit+=directD;
        Bcredit+=directB;
        Fcredit+=directF;
        recovered+=directR;
        unmatched+=directJ;
    }

    void add(const Member& m,const Member& t) {
        I i=m.i, j=t.i, A=m.binary(), B=t.binary();
        old+=3-2*(i+j)+i*(i-1)+j*(j-1)-A-B-A*B+2*(A*j+B*i);
        orient(m,t,0);
        orient(t,m,1);
        N+=!i && !j;
    }

    void print(I end) {
        for (const auto& bin:cells) for (const auto& g:bin) finish(g);
        I result=old+enhanced+recovered+unmatched+Dcredit+Bcredit+Fcredit;
        assert(result<=3*N);
        assert(2*supply<=recovered && lowR<=recovered && recovered<=lowR+48*mixR);
        assert(lowB<=Bcredit && Bcredit<=lowB+18*mixB);
        std::cout << X-2 << ',' << end << ',' << width << ',' << old << ','
                  << lowR << ',' << mixR << ',' << supply << ',' << recovered << ','
                  << lowB << ',' << mixB << ',' << Bcredit << ',' << Dcredit << ','
                  << Fcredit << ',' << unmatched << ',' << gain << ',' << enhanced
                  << ',' << result << ',' << N << '\n';
    }
};

void scan(I x) {
    Eligible sieve(x+2);
    I width=I(std::ceil(std::log(double(x+2))));
    // For X>=10002 the extra spacing by 6 follows from 2,3-roughness.
    assert(sieve.u>=3 && width<=6*(sieve.u+1));
    Scan table(x,width);
    bool half=false;
    for (I n=3; n<=x; n+=2) {
        if (!half && n>x/2) {
            Scan(table).print(x/2);
            half=true;
        }
        if (sieve.excluded(n) || sieve.excluded(n+2)) continue;
        auto m=sieve.factor(n), t=sieve.factor(n+2);
        if (m.r && t.r) table.add(m,t);
    }
    table.print(x);
}

int main(int argc,char **argv) {
    std::cout << "x,end,width,old,Rlo,Rmix,witnesses,R,Blo,Bmix,B,D,F,J,gain,enhanced,score,N\n";
    if (argc==2) {
        I x=std::stoll(argv[1]);
        if (x<10000 || x>1000000000) return 1;
        scan(x);
    } else {
        for (I x : {10000,100000,1000000,10000000,100000000,
                    200000000,500000000,1000000000}) scan(x);
    }
}
