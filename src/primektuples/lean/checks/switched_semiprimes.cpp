// g++ -O3 -std=c++17 -Wall -Wextra switched_semiprimes.cpp -o switched
// x is the last start. The size bound on both members is X = x+2.
// Enumerate from the ternary member. The Python check uses the opposite switch.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
struct Factors {
    // All odd composites <= 10^8+2 have a prime factor fitting in 16 bits.
    std::vector<std::uint16_t> spf;
    explicit Factors(int max) : spf(max/2+1) {
        for (int p=3; I(p)*p<=max; p+=2)
            if (!spf[p/2])
                for (int i=p*p; i<=max; i+=2*p)
                    if (!spf[i/2]) spf[i/2]=p;
    }
    int least(int n) const { return spf[n/2] ? spf[n/2] : n; } // odd n>1
    bool eligible(int n, int u, std::vector<int>& ps) const {
        ps.clear();
        while (n>1) {
            int p=least(n);
            if (p<=u || (!ps.empty() && p==ps.back())) return false;
            ps.push_back(p);
            n/=p;
        }
        return true;
    }
    // All squarefree divisors composed of primes > u, including 1.
    void divisors(int n, int u, std::vector<int>& out) const {
        out.assign(1,1);
        while (n>1) {
            int p=least(n);
            if (p>u) {
                int len=int(out.size());
                for (int j=0;j<len;++j) out.push_back(out[j]*p);
            }
            do { n/=p; } while (n%p==0);
        }
    }
};
void scan(const Factors& f, int x) {
    const int X=x+2;
    int u=0;
    while (I(u+1)*(u+1)*(u+1)*(u+1)*(u+1)<=X) ++u;
    std::vector<int> ps,as,qs;
    std::vector<double> prefix(1,0);
    for (int a=1; a*a<=X; ++a) {
        double w=0;
        if (a>1 && a%2 && f.eligible(a,u,ps)) {
            w=1;
            for (int p:ps) w/=p-1;
        }
        prefix.push_back(prefix.back()+w);
    }
    I mixed=0,unfiltered=0,level=0,full=0,plus=0,edge=0,near=0,balanced=0,corner=0;
    double comparison=0;
    for (int t=3;t<=X;t+=2) {
        if (!f.eligible(t,u,ps) || ps.size()<3) continue;
        for (int gap:{2,-2}) {
            int m=t-gap;
            if (m<2 || m>X) continue;
            bool good=f.eligible(m,u,qs);
            f.divisors(m,u,as);
            for (int c:ps) for (int d:ps) if (c<d) {
                int k=c*d, e=t/k;
                if (d>=e) continue;
                if (good) mixed+=(I(1)<<(qs.size()-1))-1;
                // This comparison omits (a,t)=1, as in the averaged main term.
                int low=X/k, high=int(std::sqrt(m-1));
                if (low>=high) continue;
                comparison+=prefix[high]-prefix[low];
                for (int a:as) if (low<a && a<=high) {
                    int b=m/a;
                    ++unfiltered;
                    bool sifted=I(a)*f.least(b)>int(std::sqrt(X));
                    level+=sifted;
                    if (!good) continue;
                    if (!sifted || b<=a || I(b)*e>=X || e>=a || f.least(k)!=c)
                        throw std::logic_error("switch failure");
                    ++full;
                    plus+=gap==2;
                    edge+=2*I(b)*e>=X;
                    near+=I(a)*k<=2*X;
                    balanced+=4*I(a)*a>=X;
                    corner+=I(a)*a*a<=8*X;
                }
            }
        }
    }
    std::cout<<x<<','<<u<<','<<mixed<<','<<unfiltered<<','<<std::fixed<<std::setprecision(4)
             <<comparison<<','<<level<<','<<full<<','<<plus<<','<<edge<<','<<near
             <<','<<balanced<<','<<corner<<'\n';
}
int main() {
    Factors f(100000002);
    std::cout<<"x,u,mixed,unfiltered,comparison,level,full,plus,edge,near,balanced,corner\n";
    for (int x=10000; x<=100000000; x*=10)
        for (int i:{1,2,5}) if (i*x<=100000000) scan(f,i*x);
}
