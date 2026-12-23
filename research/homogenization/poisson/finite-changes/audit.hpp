// Alternate construction, included instead of Curve when REPLAY is defined.
// Keep all nonempty bins. Neither threshold optimality nor the upper hull
// of the rounded distributions is used for the upper support.
struct Curve {
    Dot a[K+2];
    int n;
    void init(int i, int id, int j, I root) {
        I cdf[2][K+1];
        for (int side : {0,1}) {
            I diff = (W(id)*(root+1)+T)/(2*T);
            I mean = j*(i*(V/X)+(side ? diff : -diff));
            assert(0 < mean && mean <= 135*V);
            int mode = mean/V;
            I p[K+1];
            p[mode] = H;
            for (int k = mode; k > 0; --k)
                p[k-1] = (W(k)*V*p[k]+mean/2)/mean;
            for (int k = mode+1; k <= K; ++k)
                p[k] = (W(p[k-1])*mean+k*V/2)/(k*V);
            I sum = accumulate(p,p+K+1,0LL);
            I tail = 0;
            for (int k = K; k >= 0; --k) {
                cdf[side][k] = R-(W(R)*tail+sum/2)/sum;
                tail += p[k];
            }
        }
        n = 1;
        a[0] = {0,0};
        for (int k = 0; k <= K; ++k) {
            I p = cdf[0][k], r = cdf[1][k];
            if (p+r > a[n-1].m) a[n++] = {p+r,p-r};
        }
        assert(a[n-1].m == 2*R);
    }
    void upper(Grid &g) const {
        int m = g.knots.size();
        assert(m < 150);
        // Start with all bins and drop each at its individual crossing.
        I mass[150] = {}, delta[150] = {};
        for (int i = 1; i < n; ++i) {
            I b = a[i].m-a[i-1].m;
            I c = a[i].d-a[i-1].d;
            int k = lower_bound(g.knots.begin(),g.knots.end(),2*M*c,
                               [b](int z,I h){return z*b < h;})-g.knots.begin();
            assert(k < m);
            mass[k] += b;
            delta[k] += c;
        }
        I u = 2*R, v = 0;
        for (int k = 0; k < m; ++k) {
            u -= mass[k];
            v -= delta[k];
            g.val[k] = max(g.val[k], 2*M*v+g.knots[k]*(R-u));
        }
    }
};
