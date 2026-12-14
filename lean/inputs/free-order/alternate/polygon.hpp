#ifndef FREE_ORDER_POLYGON_HPP
#define FREE_ORDER_POLYGON_HPP

#include <algorithm>
#include <cassert>
#include <climits>
#include <cstddef>
#include <cstdlib>
#include <vector>

namespace poly {
using I = long long;
constexpr I S = 100000000000000LL;

namespace detail {
using W = __int128;
constexpr I M = 1000000000000000000LL;
static_assert(LLONG_MAX == 9223372036854775807LL, "64-bit long long required");
static_assert(M % S == 0, "internal grid must refine the input grid");

inline void check(bool ok) {
    assert(ok);
    if (!ok) std::abort();
}

// All divisions below have nonnegative numerator and positive denominator.
// A product of two signed 64-bit values fits in a signed 128-bit value.
// Sums inside the tangent formulas are bounded by 4*M*S.
inline I divide(W u, I v, bool up) {
    check(u >= 0 && v > 0);
    const W t = (u + (up ? v - 1 : 0)) / v;
    check(t <= LLONG_MAX);
    return static_cast<I>(t);
}
inline I product(I u, I v, bool up) {
    check(0 <= u && u <= M && 0 <= v && v <= M);
    return divide(W(u) * v, M, up);
}

inline I root_floor(W q, I d) {
    check(0 <= q && q < W(d) * d);
    I lo = 0, hi = d;
    while (hi - lo > 1) {
        const I m = (lo + hi) / 2;
        if (W(m) * m <= q) lo = m;
        else hi = m;
    }
    return lo;
}

// Enclose M*exp(-v/z) using terms of exp(-v/(64z)) and six squarings.
// v/(64z) <= 40/64. Odd and even partial sums bracket the exact value.
inline I exp_neg(I v, I z, bool up) {
    check(0 <= v && v <= S && S / 40 <= z && z <= 22 * S);
    I lo = M, hi = M, sum = M;
    const int degree = up ? 18 : 17;
    for (int i = 1; i <= degree; ++i) {
        const I denom = (64 * i) * z;
        lo = divide(W(lo) * v, denom, false);
        hi = divide(W(hi) * v, denom, true);
        if (i % 2) sum -= up ? lo : hi;
        else sum += up ? hi : lo;
    }
    check(sum > 0);
    sum = std::min(sum, M);
    for (int i = 0; i < 6; ++i) sum = product(sum, sum, up);
    return sum;
}

struct Line {
    I m, b; // (m*x+b)/M in real coordinates
};
struct Coeff {
    I B, b; // exp(-dust/z) times product, and tangent intercept
};
struct Envelope {
    I d, k, rlo, rhi, vlo, vhi;

    Envelope(I d1, I v1) : d(d1) {
        check(S / 40 <= d && d <= 802 * (S / 1000));
        check(0 <= v1 && v1 <= S / 4);
        check(d % (S / 1000000) == 0 && v1 % (S / 1000000) == 0);
        const I n = S / d;
        const I tail = S - n * d;
        const W square = W(d) * d;
        const W q = std::min(square + W(v1) * S, n * square + W(tail) * tail);
        k = static_cast<I>(q / square);
        check(1 <= k && k <= n);
        const W residual = q - k * square;
        rlo = root_floor(residual, d);
        rhi = rlo + (W(rlo) * rlo != residual);
        vlo = S - k * d - rhi;
        vhi = S - k * d - rlo;
        check(0 <= vlo && vlo <= vhi && vhi <= S);
        check(0 <= rlo && rlo <= rhi && rhi <= d);
    }

    Coeff coeff(I z, bool up) const {
        // In real units t = 1-d/z, u = 1-r/z, L = t^(k-1)*exp(-v/z).
        // B = L*t*u and b = v*B + k*d*L*u + r*L*t.
        // The occurrence of v in exp() uses the opposite endpoint.
        const I t = divide(W(M) * (z - d), z, up);
        const I u = divide(W(M) * (z - (up ? rlo : rhi)), z, up);
        I L = exp_neg(up ? vlo : vhi, z, up);
        for (I i = 1; i < k; ++i) L = product(L, t, up);
        const I Lt = product(L, t, up), Lu = product(L, u, up);
        const I B = product(Lt, u, up);
        const I b = divide(W(up ? vhi : vlo) * B + W(k * d) * Lu
                           + W(up ? rhi : rlo) * Lt, S, up);
        return {B, b};
    }
    Line tangent(I z) const {
        check(d < z && z <= 22 * S);
        const Coeff lo = coeff(z, false), hi = coeff(z, true);
        check(lo.B <= hi.B && lo.b <= hi.b);
        // m = 1-B-b/z. One extra unit of the output grid in b pays for
        // rounding the *last* intersection upward and then clipping at 1.
        const I sub = divide(W(lo.b) * S, z, false);
        check(0 <= sub && sub <= M - lo.B);
        const I m = M - lo.B - sub;
        check(0 < m && m < M && 0 < hi.b && hi.b < M - M / S);
        return {m, hi.b + M / S};
    }
};

inline W line_num(Line f, I x) {
    return W(f.m) * x + W(f.b) * S;
}
} // namespace detail

// d1, v1, each z, and both output vectors use the same scale S.
// On exit C.back() is exactly S. The implicit continuation is constant 1.
inline void polygon(I d1, I v1, const std::vector<I>& z, int p,
                    std::vector<I>& x, std::vector<I>& C) {
    using namespace detail;
    check(p > 0 && &x != &C);
    const Envelope ref(d1, v1);
    std::vector<Line> lines;
    lines.reserve(z.size() + 2);
    lines.push_back({M, 0});
    I previous = d1;
    for (I t : z) {
        check(t > previous);
        lines.push_back(ref.tangent(t));
        previous = t;
    }
    lines.push_back({0, M});

    x.clear();
    C.clear();
    x.reserve(lines.size() + static_cast<std::size_t>(p) - 1);
    C.reserve(lines.size() + static_cast<std::size_t>(p) - 1);
    auto append = [&](I a, I h) {
        if (!x.empty()) {
            const std::size_t j = x.size() - 1;
            check(a > x[j] && h > C[j] && h <= S && h - C[j] <= a - x[j]);
            if (j) {
                check(W(h - C[j]) * (x[j] - x[j-1])
                      <= W(C[j] - C[j-1]) * (a - x[j]));
            }
        }
        x.push_back(a);
        C.push_back(h);
    };
    append(0, 0);
    for (std::size_t j = 0; j + 1 < lines.size(); ++j) {
        const Line left = lines[j], right = lines[j+1];
        check(left.m > right.m && left.b < right.b);
        const bool last = j + 2 == lines.size();
        const I a = divide(W(right.b - left.b) * S, left.m - right.m,
                           j == 0 || last);
        I h;
        if (!j) h = a;
        else if (last) h = S;
        else h = divide(std::max(line_num(left, a), line_num(right, a)), M, true);
        // Check both unpadded upper lines at the shared endpoint.
        // Hence by affinity each cell dominates its true tangent throughout.
        const W budget = W(h) * M;
        check(budget >= line_num(left, a) - (j ? M : 0));
        check(budget >= line_num(right, a) - (last ? 0 : M));
        if (!j) {
            for (I i = 1; i <= p; ++i) {
                const I v = divide(W(a) * i + p / 2, p, false);
                append(v, v);
            }
        } else append(a, h);
    }
    check(x.size() == z.size() + static_cast<std::size_t>(p) + 1);
    check(C.back() == S);
}
} // namespace poly

#endif
