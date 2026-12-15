// Compare separate short divisor sums on fixed intervals of the cofactor.
// Usage and column definitions are in COMPANION_COUNTS.md.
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

struct Totals {
    I base=0, old=0, marks=0, semi=0, actual=0, pairs=0;
};

struct Cell {
    I block=-1, n=0, a=0, g=0, w=0, top=0, semi=0;
    I exact=0, essential=0;  // audit only
};

struct Table {
    I width, lo=0, hi=0, kept=0, exposed=0, collisions=0, active=0, mixed=0;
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
        if (c.top) exposed+=3*c.semi;
        collisions+=c.n*(c.n-1)/2;
        if (c.g) ++active;
        if (c.g && c.g<c.n) ++mixed;
    }

    void push(int side,I b,I k,I a,bool g,I w,bool top,I semi) {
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
        c.exact+=a*g;
        c.essential+=w*top;
    }

    void print(I x,I end,const Totals& z) {
        // Work on a copy at the halfway point so no open group is cut in two.
        for (const auto& bin:cells) for (const auto& c:bin) finish(c);
        I improved=z.old-z.marks+kept;
        assert(lo<=z.actual && z.actual<=hi && hi-lo<=8*collisions);
        assert(z.actual<=improved && improved<=z.old);
        std::cout << x << ',' << end << ',' << width << ',' << z.pairs << ','
                  << z.base << ',' << z.actual << ',' << z.old << ',' << z.semi << ','
                  << exposed << ',' << kept << ',' << improved << ',' << lo << ',' << hi
                  << ',' << z.base-std::min(improved,hi) << ',' << collisions << ','
                  << active << ',' << mixed << '\n';
    }
};

void orientation(const Member& m,const Member& t,I X,int side,
                 std::vector<Table>& tabs,Totals& z) {
    I short_orders=0, direct=0, recovery=0, extra=0;
    for (int l=0;l<m.i;++l) {
        I a=m.p[l];
        for (int j=0;j<t.i;++j) for (int i=0;i<j;++i) {
            I c=t.p[i], d=t.p[j];
            if (a*c*d>X) { direct+=2; continue; }
            short_orders+=2;
            I e=t.n/(c*d);
            if (d<e && e*e<=t.n)
                recovery+=std::max(0,2*(c*X<a*t.n)+2*(d*X<a*t.n)
                                      -3*(d*X<a*t.n && a*d*d>X));
        }
    }
    I switched=0, needed=0;
    // A smaller proper divisor has either one or two prime factors.
    auto record = [&](I b,bool prime) {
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
        for (auto& h:tabs) h.push(side,b,k,a_count,g,w,top,t.r==2?w:0);
        if (!prime) extra+=2*a_count;
        z.marks+=3*w;
        z.old+=3*w;
        if (t.r==2) z.semi+=3*w;
        // The row joins below are for verification only.
        switched+=2*a_count*g;
        needed+=3*w*top;
    };
    for (int j=0;j<t.i;++j) record(t.p[j],true);
    for (int j=0;j<t.r;++j) for (int i=0;i<j;++i) record(t.p[i]*t.p[j],false);
    assert(switched==direct && direct<=recovery+extra+needed);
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
    std::cout << "x,end,width,N,base,U,H,semi,exposed,kept,filtered,lower,upper,score,collisions,active,mixed\n";
    if (argc==2) {
        I x=std::stoll(argv[1]);
        if (x<100 || x>1000000000) return 1;
        scan(x);
    } else {
        for (I x : {10000,100000,1000000,10000000,100000000,
                    200000000,500000000,1000000000}) scan(x);
    }
}
