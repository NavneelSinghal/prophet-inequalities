"""Bound the error of the truncated binomial shift on the original window grid."""
from fractions import Fraction
from math import ceil
from window_work import change, instrument, run, source, work


def compensation(order=54, omit=5, step=1):
    """Integer upper bound for the omitted terms in C, at scale 10^9."""
    g = Fraction(723, 1000)
    dmax = Fraction(3 * step, 4000)
    # D(y) <= D(0)*(1-y/Y), so (k+1) int H (pD)^k <= 3*g^k.
    tail = 3 * g**(order + 1) / (1 - g)
    # Bound terms with at least 'omit' factors from one cell by
    # (k choose omit) * D^(k-omit) * sum_i d_i^omit, then sum over k.
    dropped = 3 * (omit + 1) * g * dmax**(omit - 1) / (1 - g)**(omit + 2)
    return ceil((tail + dropped) * 10**9)


SHIFT = r"""
 Mom normalized{};
 static constexpr Z V = SCALE_VALUE;
 static constexpr int cut = OMIT_VALUE;
 static Z down(X x,Z y) {assert(x>=0 && y>0 && x/y<=9000000000000000000LL);return x/y;}
 static Z upper(X x,Z y) {return down(x+y-1,y);}

 // P[i] = 2*M*S*integral_0^{i/M} L. Divide h-th moments by the
 // h-th power of this integral, so a shift becomes a convex combination.
 void moments(int i) {
  const auto &P=b.PR;
  const Z y=P[i], x=P[i-1], d=y-x;
  assert(0<d && d<=6*S && 0<=b.W[i-1] && b.L[i]<=b.L[i-1]);
  Mom out{};
  Z low[cut]={V},high[cut]={V};
  Z mid=V,left=V,powLo=V,powHi=V;
  auto &q=mom[i];
  for(int h=0;h<=Aord;h++){
   if(h) {
    // Update the two enclosures for binom(h,k)*(x/y)^(h-k)*(d/y)^k.
    for(int k=min(h,cut-1); k>0; --k) {
     low[k]=down(X(low[k])*x+X(low[k-1])*d,y);
     high[k]=upper(X(high[k])*x+X(high[k-1])*d,y);
    }
    low[0]=down(X(low[0])*x,y);
    high[0]=upper(X(high[0])*x,y);
    // The remaining integral at the cell midpoint is (L0+3L1)/(8M).
    mid=down(X(mid)*(b.L[i-1]+3*b.L[i]),4*y);
    left=upper(X(left)*d,y);
    powLo=down(X(powLo)*y,2*M*S);
    powHi=upper(X(powHi)*y,2*M*S);
   }
   X T=0,Q=0;
   for(int k=0;k<=min(h,cut-1);k++){
    T+=X(low[k])*normalized.T[h-k];
    Q+=X(high[k])*normalized.Q[h-k];
   }
   // Jensen for T and opposite monotonicity + trapezoid for Q.
   out.T[h]=down(T,V)+mid/M;
   out.Q[h]=upper(Q,V)+upper(X(left)*(b.D[i-1]+b.D[i]),(h?4:2)*S*M*M);
   q.T[h]=down(down(X(out.T[h])*powLo,V),V/S);
   q.Q[h]=upper(upper(X(out.Q[h])*powHi,V),V/S);
  }
  normalized=out;
 }
"""


def shift(old, order=22, omit=5, precision=14):
    """Replace only the moment computation. Caller must add truncation compensation to C."""
    assert 9 <= precision <= 17
    assert 2 <= omit <= order <= 54
    patch = SHIFT.replace('SCALE_VALUE', str(10**precision)+'LL').replace('OMIT_VALUE', str(omit))
    lo, hi = old.index(' void moments('), old.index(' void row(')
    return old[:lo]+patch+old[hi:]


def bounded_shift(old, order=22, omit=5, precision=12):
    """The residual transition coefficients are charged to the previous Q[0].
    Only the usual polynomial tail is needed. No extra scalar C offset.
    """
    new = shift(old, order, omit, precision)
    new = change(new,'Z low[cut]={V},high[cut]={V};','Z low[cut]={V};')
    new = change(new,'// Update the two enclosures for','// Update a lower bound for')
    new = change(new,'high[k]=upper(X(high[k])*x+X(high[k-1])*d,y);','')
    new = change(new,'high[0]=upper(X(high[0])*x,y);','')
    new = change(new,'X T=0,Q=0;', 'X T=0,Q=0; Z rest=V;')
    return change(new, """Q+=X(high[k])*normalized.Q[h-k];
   }""","""Q+=X(low[k])*normalized.Q[h-k];
    rest-=low[k];
   }
   assert(rest>=0);
   Q+=X(rest)*normalized.Q[0];""")


def code(order=54, omit=5, precision=14):
    old = change(source('verify.cpp'), 'Aord=54', 'Aord='+str(order))
    tail = compensation(order, omit)
    assert old.count('16000') == 2
    return shift(old, order, omit, precision).replace('16000',str(tail))
