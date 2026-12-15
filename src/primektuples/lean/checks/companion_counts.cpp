// Compare separate short divisor sums on fixed intervals of the cofactor.
// Usage and column definitions are in COMPANION_COUNTS.md and EMPTY_GROUPS.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;

struct Member {
    I n, p[4]{};
    int r=0, i=0;
    int binary() const { return (1<<(r-1))-1; }
};


// Products on the left always include the key b. Right-hand gates
// use the trial list of t alone. Joined values are for assertions.
struct Margins {
    I left=0, right=0, exact=0;
    void add(I w, bool gate) {
        left+=w;
        right+=gate;
        exact+=w*gate;
    }
    I low(I n,I cap) const {
        I l=std::max(I(0), left-cap*(n-right));
        assert(l<=exact && exact<=high(cap));
        return l;
    }
    I high(I cap) const { return std::min(left,cap*right); }
};

struct ShortCounts {
    I splits=0, fourth=0, prime=0;
    ShortCounts(const Member& m,I b,I X) {
        if (b*b*b>X) return;
        I smaller_pairs=0;
        bool quarter=b*b*b*b<=X;
        for (int j=1;j<m.i;++j) for (int i=0;i<j;++i) {
            I p=m.p[i], q=m.p[j], k=p*q, e=m.n/k;
            if (q<e && e<k) {
                assert(k*b<=X);
                ++splits;
            }
            if (!quarter) continue;
            if (k<e) {
                assert(k*b<=X);
                ++smaller_pairs;
            }
            for (int l=j+1;l<m.i;++l) {
                I r=m.p[l];
                if (r<e/r) {
                    assert(k*r*b<=X);
                    ++fourth;
                }
            }
        }
        assert(splits==(m.i==3)+3*(m.i==4));
        if (quarter) {
            prime=1-m.i+smaller_pairs+2*splits-6*fourth;
            assert(fourth==(m.r==4) && prime==(m.r==1));
        }
    }
};

struct Totals {
    I unnecessary=0, unmatched=0, false_recovery=0, composite=0;
    I base=0, old=0, marks=0, semi=0, actual=0, pairs=0;
};

struct Cell {
    I block=-1, n=0, a=0, g=0, w=0, top=0, semi=0;
    Margins D{}, B{}, F{}, recovery{};
    bool prime=false;
    I exact=0, essential=0;  // audit only
};

struct Table {
    I width, lo=0, hi=0, kept=0, exposed=0, collisions=0, active=0, mixed=0;
    I recovery_lo=0, blocked_lo=0, prime_lo=0;
    I empty=0, mixed_pairs=0, blocked_cap=0, prime_hi=0, recovery_hi=0;
    I credit_lo=0, credit_hi=0, credit=0;
    std::vector<std::array<Cell,2>> cells;
    Table(I W, I max_b) : width(W), cells(max_b+1) {}

    void finish(const Cell& c) {
        if (!c.n) return;
        I lower=std::max(I(0), c.a-4*(c.n-c.g));
        I upper=std::min(c.a, 4*c.g);
        I cost=std::min(c.w, 4*c.top);
        assert(lower<=c.exact && c.exact<=upper && upper-lower<=4*c.g*(c.n-c.g));
        assert(c.essential<=cost && cost<=c.w);
        lo+=2*lower;
        hi+=2*upper;
        kept+=3*cost;
        if (c.top) {
            exposed+=3*c.semi;
            blocked_lo+=3*std::max(I(0), c.w-2*c.top);
            blocked_cap+=3*std::min(c.w,2*(c.n-c.top));
        } else empty+=3*c.w;
        mixed_pairs+=c.top*(c.n-c.top);
        if (c.prime) {
            prime_hi+=2*upper;
            prime_lo+=2*lower;
        }
        recovery_lo+=c.recovery.low(c.n,48);
        recovery_hi+=c.recovery.high(48);
        credit_lo+=2*c.D.low(c.n,3)+6*c.B.low(c.n,3)+18*c.F.low(c.n,1);
        credit_hi+=2*c.D.high(3)+6*c.B.high(3)+18*c.F.high(1);
        credit+=2*c.D.exact+6*c.B.exact+18*c.F.exact;
        collisions+=c.n*(c.n-1)/2;
        if (c.g) ++active;
        if (c.g && c.g<c.n) ++mixed;
    }

    void push(int side,I b,I k,I a,bool g,I w,bool top,I semi,
              bool prime,const ShortCounts& s,const Member& t,I recovery) {
        Cell& c=cells[b][side];
        I block=k/width;
        if (block!=c.block) {
            assert(block>c.block);
            finish(c);
            c=Cell{block};
        }
        ++c.n;
        c.a+=a;
        c.g+=g;
        c.w+=w;
        c.top+=top;
        c.semi+=semi;
        c.prime=prime;
        bool first=prime && b==t.p[0];
        c.D.add(s.prime+s.splits,first && t.i==2);
        c.B.add(s.splits,first && t.i==3);
        c.F.add(s.fourth,first && t.i==4);
        c.recovery.add(recovery,t.i==4);
        c.exact+=a*g;
        c.essential+=w*top;
    }

    void print(I x,I end,const Totals& z) {
        // Work on a copy at the halfway point so no open group is cut in two.
        for (const auto& bin:cells) for (const auto& c:bin) finish(c);
        I improved=z.old-z.marks+kept;
        assert(lo<=z.actual && z.actual<=hi && hi-lo<=8*collisions);
        assert(z.actual<=improved && improved<=z.old);
        I residual=z.unmatched+z.false_recovery;
        I gain_floor=z.old-z.composite-prime_hi-recovery_hi-blocked_cap;
        I unmatched_lo=z.composite-(hi-prime_hi);
        I restored=z.base-z.old+empty+blocked_lo+unmatched_lo+recovery_lo+credit_lo;
        assert(0<=unmatched_lo && unmatched_lo<=z.unmatched);
        assert(recovery_lo<=z.false_recovery && empty+blocked_lo<=z.unnecessary);
        assert(z.base-z.old+empty<=restored && restored<=3*z.pairs);
        assert(credit==3*z.pairs-z.base+z.actual);
        assert(credit_lo<=credit && credit<=credit_hi);
        assert(z.old==z.actual+z.unnecessary+residual);
        assert(empty<=z.unnecessary && z.unnecessary<=empty+blocked_cap);
        assert(blocked_cap<=6*mixed_pairs && mixed_pairs<=collisions);
        assert(z.false_recovery<=recovery_hi && gain_floor<=empty);
        assert(empty<=z.marks-kept);
        std::cout << x << ',' << end << ',' << width << ',' << z.pairs << ','
                  << z.base << ',' << z.actual << ',' << z.old << ',' << z.semi << ','
                  << exposed << ',' << kept << ',' << improved << ',' << lo << ',' << hi
                  << ',' << z.base-std::min(improved,hi) << ',' << collisions << ','
                  << active << ',' << mixed << ',' << empty << ',' << z.unnecessary
                  << ',' << z.unmatched << ',' << z.false_recovery << ',' << mixed_pairs
                  << ',' << blocked_cap << ',' << prime_hi << ',' << recovery_hi << ','
                  << gain_floor << ',' << credit_lo << ',' << credit_hi << ','
                  << prime_lo << ',' << recovery_lo << ',' << blocked_lo << ','
                  << unmatched_lo << ',' << restored << '\n';
    }
};

void orientation(const Member& m,const Member& t,I X,int side,
                 std::vector<Table>& tabs,Totals& z) {
    I recover_at[4]{};
    I short_orders=0, direct=0, recovery=0, extra=0;
    for (int l=0;l<m.i;++l) {
        I a=m.p[l];
        for (int j=0;j<t.i;++j) for (int i=0;i<j;++i) {
            I c=t.p[i], d=t.p[j];
            if (a*c*d>X) { direct+=2; continue; }
            short_orders+=2;
            I e=t.n/(c*d);
            if (d<e && e*e<=t.n)
                recover_at[i]+=std::max(0,2*(c*X<a*t.n)+2*(d*X<a*t.n)
                                      -3*(d*X<a*t.n && a*d*d>X));
        }
    }
    for (I v:recover_at) recovery+=v;
    I switched=0, needed=0, unnecessary=0, unmatched=0;
    // A smaller proper divisor has either one or two prime factors.
    auto record = [&](I b,bool prime,I recovered) {
        if (b*b>t.n) return;
        I k=t.n/b, a_count=0, w=0;
        for (int l=0;l<m.i;++l) {
            I a=m.p[l];
            assert(a*b<=X);
            if (b*X<a*t.n) {
                ++a_count;
                if (prime && a*b*b>X) ++w;
            }
        }
        // This histogram uses only two trial primes on t and no test on a.
        bool g=false, top=false;
        for (int j=0;j<t.i;++j) for (int i=0;i<j;++i) {
            I p=t.p[i], q=t.p[j];
            if (t.n/(p*q)==b) {
                assert(!g);
                g=true;
                top=prime && p<b;
            }
        }
        assert(w<=2);
        ShortCounts s(m,b,X);
        for (auto& h:tabs)
            h.push(side,b,k,a_count,g,w,top,t.r==2?w:0,prime,s,t,recovered);
        if (!prime) extra+=2*a_count;
        z.marks+=3*w;
        z.old+=3*w;
        if (t.r==2) z.semi+=3*w;
        // The row joins below are for verification only.
        switched+=2*a_count*g;
        needed+=3*w*top;
        unnecessary+=3*w*(!top);
        if (!prime && !g) unmatched+=2*a_count;
    };
    for (int j=0;j<t.i;++j) record(t.p[j],true,recover_at[j]);
    for (int j=0;j<t.r;++j) for (int i=0;i<j;++i) record(t.p[i]*t.p[j],false,0);
    assert(switched==direct && direct<=recovery+extra+needed);
    I false_cost=t.i==4?recovery:0;
    assert(needed+extra+recovery==direct+unmatched+false_cost);
    assert(!unmatched || (t.i==2 && unmatched<=2));
    z.unnecessary+=unnecessary;
    z.unmatched+=unmatched;
    z.false_recovery+=false_cost;
    z.composite+=extra;
    z.base-=short_orders;
    z.actual+=direct;
    z.old+=recovery+extra;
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
    Totals z;
    I width=I(std::ceil(std::pow(std::log(double(X)),1.5)));
    std::vector<Table> tabs;
    I logWidth=I(std::ceil(std::log(double(X))));
    for (I span:{logWidth,width,8*width,64*width})
        tabs.emplace_back(span,I(std::sqrt(double(X)))+1);
    bool half=false;
    for (I n=3; n<=x; n+=2) {
        if (!half && n>x/2) {
            for (auto tab:tabs) tab.print(x,x/2,z);
            half=true;
        }
        if ((least[n/2] && least[n/2]<=u) || (least[n/2+1] && least[n/2+1]<=u))
            continue;
        Member m=factor(n), t=factor(n+2);
        if (!m.r || !t.r) continue;
        I i=m.i, j=t.i, A=m.binary(), B=t.binary();
        z.base+=3-2*(i+j)+i*(i-1)+j*(j-1)-A-B-A*B+2*(A*j+B*i);
        z.pairs+=m.r==1 && t.r==1;
        orientation(m,t,X,0,tabs,z);
        orientation(t,m,X,1,tabs,z);
    }
    for (auto& tab:tabs) tab.print(x,x,z);
}

int main(int argc, char **argv) {
    std::cout << "x,end,width,N,base,U,H,semi,exposed,kept,filtered,lower,upper,score,"
                 "collisions,active,mixed,empty,unnecessary,unmatched,false_recovery,"
                 "mixed_pairs,blocked_cap,prime_hi,recovery_hi,gain_floor,credit_lo,"
                 "credit_hi,prime_lo,recovery_lo,blocked_lo,unmatched_lo,restored\n";
    if (argc==2) {
        I x=std::stoll(argv[1]);
        if (x<100 || x>1000000000) return 1;
        scan(x);
    } else {
        for (I x : {10000,100000,1000000,10000000,100000000,
                    200000000,500000000,1000000000}) scan(x);
    }
}
