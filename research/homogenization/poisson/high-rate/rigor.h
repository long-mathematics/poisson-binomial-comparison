// Ball-arithmetic layer (FLINT 3 / Arb) for the rigorous replay. Every quantity that enters an
// acceptance test is computed here; doubles from the search are used only as exact inputs.
#include <flint/arb.h>
#include <flint/arb_hypgeom.h>
static const slong PREC=96;
struct B{arb_t v;B(){arb_init(v);}B(double d){arb_init(v);arb_set_d(v,d);}B(const B&o){arb_init(v);arb_set(v,o.v);}
 ~B(){arb_clear(v);}B&operator=(const B&o){arb_set(v,o.v);return*this;}};
static B operator+(const B&a,const B&b){B r;arb_add(r.v,a.v,b.v,PREC);return r;}
static B operator-(const B&a,const B&b){B r;arb_sub(r.v,a.v,b.v,PREC);return r;}
static B operator*(const B&a,const B&b){B r;arb_mul(r.v,a.v,b.v,PREC);return r;}
static B operator/(const B&a,const B&b){B r;arb_div(r.v,a.v,b.v,PREC);return r;}
static B operator-(const B&a){B r;arb_neg(r.v,a.v);return r;}
static B Exp(const B&a){B r;arb_exp(r.v,a.v,PREC);return r;}
static B Expm1(const B&a){B r;arb_expm1(r.v,a.v,PREC);return r;}
static B Log1p(const B&a){B r;arb_log1p(r.v,a.v,PREC);return r;}
static B Sqrt(const B&a){B r;arb_sqrt(r.v,a.v,PREC);return r;}
static B Lgamma(const B&a){B r;arb_lgamma(r.v,a.v,PREC);return r;}
static B Erfc(const B&a){B r;arb_hypgeom_erfc(r.v,a.v,PREC);return r;}
static B Pi(){B r;arb_const_pi(r.v,PREC);return r;}
static B Max(const B&a,const B&b){B r;arb_max(r.v,a.v,b.v,PREC);return r;}
static B Min(const B&a,const B&b){B r;arb_min(r.v,a.v,b.v,PREC);return r;}
static bool lt(const B&a,const B&b){return arb_lt(a.v,b.v);}         // certainly a<b
static bool ge(const B&a,const B&b){return arb_ge(a.v,b.v);}         // certainly a>=b
static double up(const B&a){arf_t t;arf_init(t);arb_get_ubound_arf(t,a.v,PREC);double d=arf_get_d(t,ARF_RND_CEIL);arf_clear(t);return d;}
static double dn(const B&a){arf_t t;arf_init(t);arb_get_lbound_arf(t,a.v,PREC);double d=arf_get_d(t,ARF_RND_FLOOR);arf_clear(t);return d;}
static bool finite(const B&a){return arb_is_finite(a.v);}
