// Independent, stronger vertex test. Use every extended chord, even far
// outside its interval. Each affine function has an affine perspective.
// Usage: audit_vertices <table> <correction> <number of slabs>.
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
using namespace std;
using W = __int128_t;
using I = long long;
constexpr I scale = 1LL << 22;
constexpr I unit = 1LL << 36;
constexpr int L = 64;
int main(int argc, char** argv) {
    assert(argc == 4);
    ifstream table(argv[1]), witness(argv[2]);
    int slabs = atoi(argv[3]);
    assert(slabs == 131 || slabs == 558);
    int next = slabs == 131 ? 6553 : 9000;
    for (int row = 0; row < slabs; ++row) {
        int lo, hi;
        assert(table >> lo >> hi);
        assert(lo == next && hi > lo);
        next = hi;
        I z[L+1], A[L+1], B[L+1], phi[L+1];
        for (auto p : {z,A,B})
            for (int i = 0; i <= L; ++i) assert(table >> p[i]);
        for (I &x : phi) assert(witness >> x);
        assert(phi[0] == 0 && z[0] == 0 && z[L] == 2*scale);
        for (int k = 0; k < L; ++k) {
            W width = z[k+1]-z[k];
            assert(width > 0);
            W intercept = W(z[k+1])*B[k]-W(z[k])*B[k+1];
            W slope = B[k+1]-B[k];
            // Keep one argument positive, run through all signed partners.
            for (int i = 0; i <= L; ++i) {
                W x = z[i];
                W constant = 2*scale*scale*(width*A[i]-2*intercept);
                W linear = 4*scale*width*phi[i]-intercept*x;
                for (int j = -L; j <= L; ++j) {
                    int h = abs(j);
                    W y = j < 0 ? -z[h] : z[h];
                    W psi = j < 0 ? -phi[h] : phi[h];
                    W sum = x+y;
                    if (sum < 0) sum = -sum;
                    W value = constant+linear*y-4*scale*scale*slope*sum;
                    value += width*(W(2)*scale*scale*A[h]+4*scale*x*psi+
                                    227*unit*x*z[h]);
                    assert(value > 0);
                }
            }
        }
    }
    assert(next == (slabs == 131 ? 9000 : 288359));
    string extra;
    assert(!(table >> extra) && !(witness >> extra));
    cout << 1LL*slabs*65*129*64 << " extended chord tests passed\n";
}
